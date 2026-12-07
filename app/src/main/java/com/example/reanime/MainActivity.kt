package com.example.reanime

import android.app.AlertDialog
import android.content.Context
import android.content.pm.ActivityInfo
import android.content.res.Configuration
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.Message
import android.os.SystemClock
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.WindowManager
import android.webkit.JavascriptInterface
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.Button
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import kotlinx.coroutines.CoroutineExceptionHandler
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayInputStream
import java.io.InputStream
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.util.zip.ZipInputStream
import kotlin.math.abs
import kotlin.math.roundToInt

data class SubtitleCue(
    val startMs: Long,
    val endMs: Long,
    val text: String
)

private data class GeminiCallResult(
    val text: String?,
    val lastErrorSummary: String
)

private data class JimakuEntryItem(
    val id: Int,
    val name: String,
    val englishName: String,
    val japaneseName: String
)

private data class JimakuFileItem(
    val name: String,
    val url: String,
    val isWebRelease: Boolean
)

class MainActivity : AppCompatActivity() {

    private val baseUrl = "https://reanime.cz/"
    private val jimakuBaseUrl = "https://jimaku.cc"

    private lateinit var rootLayout: FrameLayout
    private lateinit var webView: WebView
    private lateinit var subtitleTextView: TextView
    private lateinit var toggleBtn: Button
    private lateinit var panelContainer: LinearLayout
    private lateinit var statusTextView: TextView
    private lateinit var progressBar: ProgressBar
    private lateinit var progressPercentText: TextView
    private lateinit var autoCloseLabel: TextView
    private lateinit var autoCloseToggleBtn: Button
    private lateinit var apiKeyInput: EditText
    private lateinit var jimakuApiKeyInput: EditText
    private lateinit var queryInput: EditText
    private lateinit var epInput: EditText

    private lateinit var page1Layout: LinearLayout
    private lateinit var page2Layout: LinearLayout
    private lateinit var page3Layout: LinearLayout
    private lateinit var tab1Btn: Button
    private lateinit var tab2Btn: Button
    private lateinit var tab3Btn: Button

    private var customView: View? = null
    private var customViewCallback: WebChromeClient.CustomViewCallback? = null
    private var isFullscreenMode: Boolean = false

    private var syncOffsetSec: Double = 0.0
    private var fontSizeSp: Float = 15f
    private var portraitMarginPx: Int = 825
    private var landscapeMarginPx: Int = 105
    private var autoCloseSeconds: Int = 3
    private var autoCloseEnabled: Boolean = true

    private var cues: List<SubtitleCue> = emptyList()
    private var currentTitle: String = ""
    private var lastTrackedTitleKey: String = ""
    private var currentEpisodeNum: Int = 1
    private var translateJob: Job? = null
    private var isBusyWork: Boolean = false

    private var fallbackWallStartMs: Long = -1L
    private var fallbackCueStartMs: Long = 0L

    @Volatile
    private var iframeVideoTimeMs: Long = -1L
    @Volatile
    private var lastVideoTimeUpdateElapsedMs: Long = 0L

    @Volatile
    private var isSearchConverting: Boolean = false
    private var lastConvertedKoreanInput: String = ""
    private var lastAppliedEnglishQuery: String = ""

    private val mainHandler = Handler(Looper.getMainLooper())
    private val safeExceptionHandler = CoroutineExceptionHandler { _, throwable ->
        mainHandler.post {
            isBusyWork = false
            resetAutoCloseTimer()
            toast("처리 중 오류: ${throwable.message ?: "알 수 없는 오류"}")
        }
    }
    private val ioScope = CoroutineScope(Dispatchers.IO + safeExceptionHandler)

    private val tickRunnable = object : Runnable {
        override fun run() {
            updateSubtitleAtCurrentTime()
            mainHandler.postDelayed(this, 100L)
        }
    }

    private val autoCloseRunnable = Runnable {
        if (autoCloseEnabled && !isBusyWork) {
            closePanel()
        }
    }

    private val prefs by lazy {
        getSharedPreferences("reanime_prefs", Context.MODE_PRIVATE)
    }

    private val koToEnKeywords = mapOf(
        "천사" to "Angel",
        "옆집 천사" to "The Angel Next Door Spoils Me Rotten",
        "천사님" to "Angel",
        "슬라임" to "Slime",
        "호텔" to "Hotel",
        "인휴먼즈" to "Inhumans",
        "호텔 인휴먼즈" to "Hotel Inhumans",
        "귀족" to "Aristocrat",
        "감정 스킬" to "Appraisal Skill",
        "진격" to "Attack on Titan",
        "거인" to "Titan",
        "나루토" to "Naruto",
        "원피스" to "One Piece",
        "블랙클로버" to "Black Clover",
        "클로버" to "Clover",
        "야생" to "Wild",
        "라스트 보스" to "Last Boss",
        "귀멸" to "Demon Slayer",
        "칼날" to "Slayer",
        "주술" to "Jujutsu Kaisen",
        "회전" to "Kaisen",
        "코난" to "Case Closed",
        "코노스바" to "KonoSuba",
        "무직전생" to "Mushoku Tensei",
        "소드 아트" to "Sword Art Online",
        "리제로" to "Re:ZERO",
        "오버로드" to "Overlord",
        "스파이" to "SPY x FAMILY",
        "체인소" to "Chainsaw Man",
        "블루 록" to "Blue Lock",
        "하이큐" to "Haikyu",
        "드래곤볼" to "Dragon Ball",
        "블리치" to "Bleach",
        "헌터" to "Hunter x Hunter",
        "프리렌" to "Frieren",
        "봇치" to "Bocchi",
        "던전밥" to "Dungeon",
        "단다단" to "DAN DA DAN",
        "괴수" to "Kaiju",
        "히어로" to "Hero Academia",
        "도쿄 리벤저스" to "Tokyo Revengers",
        "기생수" to "Parasyte",
        "일곱 개의 대죄" to "Seven Deadly Sins",
        "여신" to "Goddess"
    )

    private val geminiModelCandidates = listOf(
        "gemini-2.5-flash",
        "gemini-2.5-flash-lite",
        "gemini-3.0-flash",
        "gemini-3.1-flash"
    )

    private val adKeywords = listOf(
        "doubleclick", "googlesyndication", "adservice", "popads", "popcash",
        "propellerads", "juicyads", "exoclick", "hilltopads", "trafficjunky",
        "clickadu", "mgid", "taboola", "outbrain", "revcontent", "histats",
        "statcounter", "yandex", "adfox", "adserver", "syndication"
    )

    private val filePicker = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        resetAutoCloseTimer()
        uri?.let { handlePickedSubtitleFile(it) }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        try {
            supportActionBar?.hide()
        } catch (_: Exception) {
        }

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            try {
                window.attributes.layoutInDisplayCutoutMode =
                    WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES
            } catch (_: Exception) {
            }
        }

        try {
            loadSavedSettings()
            buildUi()
            setupWebView()
            webView.loadUrl(baseUrl)
            mainHandler.post(tickRunnable)
        } catch (e: Throwable) {
            val fallback = TextView(this).apply {
                text = "초기화 오류: ${e.javaClass.simpleName}: ${e.message}"
                setTextColor(Color.WHITE)
                setBackgroundColor(Color.BLACK)
                setPadding(32, 80, 32, 32)
                textSize = 14f
            }
            setContentView(fallback)
        }
    }

    override fun onConfigurationChanged(newConfig: Configuration) {
        super.onConfigurationChanged(newConfig)
        val landscape = newConfig.orientation == Configuration.ORIENTATION_LANDSCAPE || isFullscreenMode
        if (::subtitleTextView.isInitialized) {
            applySubtitleMarginForState(landscape)
        }
    }

    override fun onDestroy() {
        super.onDestroy()
        mainHandler.removeCallbacks(tickRunnable)
        mainHandler.removeCallbacks(autoCloseRunnable)
        translateJob?.cancel()
    }

    private fun dp(value: Int): Int {
        val density = resources.displayMetrics.density.coerceAtLeast(1f)
        return (value * density).roundToInt()
    }

    private fun currentVerticalMarginPx(landscapeOrFullscreen: Boolean): Int =
        if (landscapeOrFullscreen) landscapeMarginPx else portraitMarginPx

    private fun loadSavedSettings() {
        syncOffsetSec = prefs.getFloat("sync_sec", 0f).toDouble()
        fontSizeSp = prefs.getFloat("font_sp", 15f)
        portraitMarginPx = prefs.getInt("pos_portrait_px", dp(275))
        landscapeMarginPx = prefs.getInt("pos_landscape_px", dp(36))
        autoCloseSeconds = prefs.getInt("auto_close_sec", 3).coerceIn(3, 10)
        autoCloseEnabled = prefs.getBoolean("auto_close_enabled", true)
    }

    private fun saveSettings() {
        prefs.edit()
            .putFloat("sync_sec", syncOffsetSec.toFloat())
            .putFloat("font_sp", fontSizeSp)
            .putInt("pos_portrait_px", portraitMarginPx)
            .putInt("pos_landscape_px", landscapeMarginPx)
            .putInt("auto_close_sec", autoCloseSeconds)
            .putBoolean("auto_close_enabled", autoCloseEnabled)
            .apply()
    }

    private fun resetFallbackClock(startCueMs: Long) {
        fallbackCueStartMs = startCueMs.coerceAtLeast(0L)
        fallbackWallStartMs = SystemClock.elapsedRealtime()
    }

    private fun clearSubtitlesForNewAnime(newTitle: String) {
        cues = emptyList()
        iframeVideoTimeMs = -1L
        lastVideoTimeUpdateElapsedMs = 0L
        fallbackWallStartMs = -1L
        fallbackCueStartMs = 0L
        if (::subtitleTextView.isInitialized) {
            subtitleTextView.text = ""
            subtitleTextView.visibility = View.GONE
        }
        if (::progressBar.isInitialized) {
            setTranslationProgress(0)
        }
        if (::queryInput.isInitialized) {
            queryInput.setText(cleanEnglishAnimeTitle(newTitle))
        }
        refreshStatusLabel()
    }

    private fun syncSearchBoxWithCurrentAnime(forceReplace: Boolean) {
        val cleaned = cleanEnglishAnimeTitle(currentTitle)
        if (cleaned.isNotBlank() && (forceReplace || queryInput.text.isNullOrBlank())) {
            queryInput.setText(cleaned)
        }
        if (currentEpisodeNum > 0) {
            epInput.setText(currentEpisodeNum.toString())
        }
    }

    private fun openPanel() {
        extractAnimeMetaFromPage(webView) {
            syncSearchBoxWithCurrentAnime(forceReplace = false)
        }
        syncSearchBoxWithCurrentAnime(forceReplace = false)
        panelContainer.visibility = View.VISIBLE
        toggleBtn.visibility = View.GONE
        resetAutoCloseTimer()
    }

    private fun closePanel() {
        mainHandler.removeCallbacks(autoCloseRunnable)
        panelContainer.visibility = View.GONE
        toggleBtn.visibility = View.VISIBLE
    }

    private fun resetAutoCloseTimer() {
        mainHandler.removeCallbacks(autoCloseRunnable)
        if (::panelContainer.isInitialized && panelContainer.visibility == View.VISIBLE && autoCloseEnabled && !isBusyWork) {
            mainHandler.postDelayed(autoCloseRunnable, autoCloseSeconds * 1000L)
        }
    }

    private fun updateAutoCloseUi() {
        val stateText = if (autoCloseEnabled) "ON (${autoCloseSeconds}초)" else "OFF"
        autoCloseLabel.text = "자동 닫힘: $stateText (3~10초)"
        autoCloseToggleBtn.text = if (autoCloseEnabled) "자동닫힘: ON" else "자동닫힘: OFF"
        autoCloseToggleBtn.setBackgroundColor(
            if (autoCloseEnabled) Color.parseColor("#2563EB") else Color.parseColor("#374151")
        )
    }

    private fun setTranslationProgress(percent: Int) {
        val clamped = percent.coerceIn(0, 100)
        progressBar.progress = clamped
        progressPercentText.text = "$clamped%"
    }

    private fun sanitizeSubtitleText(raw: String): String =
        raw.replace(Regex("""<[^>]+>"""), "")
            .replace(Regex("""\{[^}]*\}"""), "")
            .replace(Regex("""[ \t]+"""), " ")
            .trim()

    private fun isValidSubtitleList(loadedCues: List<SubtitleCue>): Boolean {
        if (loadedCues.isEmpty()) return false
        val validTimed = loadedCues.filter { it.endMs > it.startMs && it.text.isNotBlank() }
        return validTimed.isNotEmpty()
    }

    private fun applySubtitleCuesKeepSync(
        loadedCues: List<SubtitleCue>,
        labelPrefix: String,
        explicitStartMs: Long? = null
    ) {
        val cleaned = loadedCues
            .map { it.copy(text = sanitizeSubtitleText(it.text)) }
            .filter { it.text.isNotEmpty() && it.endMs > it.startMs }
            .sortedBy { it.startMs }
        if (cleaned.isEmpty()) return

        cues = cleaned
        val startCandidate = explicitStartMs?.coerceAtLeast(0L) ?: getCurrentEffectiveVideoMs()
        if (fallbackWallStartMs < 0L) {
            resetFallbackClock(startCandidate)
        }
        applySubtitleMarginForState(isFullscreenMode)
        refreshStatusLabel()
        statusTextView.text = "$labelPrefix (${cues.size}줄) | 싱크 ${String.format("%+.1fs", syncOffsetSec)}"
        renderCueForTime(startCandidate)
    }

    /**
     * 현재 재생/경과 시각에 맞춰 가장 가까운 대사 큐 기준점으로 싱크 오프셋을 보정합니다.
     * 목표: 오프닝/릴리스 차이로 수 초 어긋난 싱크를 빠르게 +-2초 이내로 수렴.
     */
    private fun snapSyncToCurrentMoment() {
        if (cues.isEmpty()) {
            toast("먼저 자막을 불러온 뒤 대사가 들리는 시점에 눌러주세요.")
            return
        }
        val currentVideoMs = getCurrentEffectiveVideoMs()
        val nearestCue = cues.minByOrNull { abs(it.startMs - currentVideoMs) } ?: return
        val deltaSec = ((nearestCue.startMs - currentVideoMs) / 1000.0)
            .coerceIn(-120.0, 120.0)
        syncOffsetSec = (deltaSec * 10.0).roundToInt() / 10.0
        saveSettings()
        refreshStatusLabel()
        renderCueForTime(currentVideoMs)
        toast("기준점 스냅 완료: 싱크 ${String.format("%+.1fs", syncOffsetSec)} (±2초 이내 확인)")
    }

    private fun buildUi() {
        rootLayout = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
        }

        webView = WebView(this).apply {
            setOnTouchListener { _, event ->
                if (event.action == MotionEvent.ACTION_DOWN && cues.isNotEmpty()) {
                    val nowElapsed = SystemClock.elapsedRealtime()
                    val hasFresh = iframeVideoTimeMs >= 0L && (nowElapsed - lastVideoTimeUpdateElapsedMs) <= 2000L
                    if (!hasFresh && fallbackWallStartMs >= 0L) {
                        val currentSim = fallbackCueStartMs + (nowElapsed - fallbackWallStartMs).coerceAtLeast(0L)
                        resetFallbackClock(currentSim)
                    }
                }
                false
            }
        }
        rootLayout.addView(
            webView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )

        subtitleTextView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setShadowLayer(8f, 0f, 0f, Color.BLACK)
            background = GradientDrawable().apply {
                setColor(Color.parseColor("#C8000000"))
                cornerRadius = dp(6).toFloat()
            }
            setPadding(dp(10), dp(4), dp(10), dp(4))
            gravity = Gravity.CENTER
            textSize = fontSizeSp
            typeface = Typeface.DEFAULT_BOLD
            elevation = 999f
            visibility = View.GONE
        }
        val subParams = FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT,
            ViewGroup.LayoutParams.WRAP_CONTENT,
            Gravity.TOP or Gravity.CENTER_HORIZONTAL
        ).apply {
            topMargin = portraitMarginPx
            leftMargin = dp(12)
            rightMargin = dp(12)
        }
        rootLayout.addView(subtitleTextView, subParams)

        panelContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
            setBackgroundColor(Color.parseColor("#EE141414"))
            setPadding(dp(12), dp(10), dp(12), dp(14))
            elevation = 1000f
        }

        toggleBtn = Button(this).apply {
            text = "+"
            setPadding(0, 0, 0, 0)
            minimumWidth = 0
            minimumHeight = 0
            elevation = 998f
            setOnClickListener { openPanel() }
        }
        rootLayout.addView(toggleBtn)
        applyToggleButtonStyle(fullscreen = false)

        val topHeader = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        statusTextView = TextView(this).apply {
            text = "대기 중 (reanime.cz + Jimaku)"
            setTextColor(Color.LTGRAY)
            textSize = 11f
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }
        val closePanelBtn = Button(this).apply {
            text = "닫기"
            textSize = 11f
            minimumWidth = 0
            minimumHeight = 0
            setPadding(dp(10), dp(4), dp(10), dp(4))
            setOnClickListener { closePanel() }
        }
        topHeader.addView(statusTextView)
        topHeader.addView(closePanelBtn)
        panelContainer.addView(topHeader)

        val gaugeRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(4), 0, dp(4))
        }
        progressBar = ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal).apply {
            max = 100
            progress = 0
            layoutParams = LinearLayout.LayoutParams(0, dp(10), 1f).apply {
                marginEnd = dp(8)
            }
        }
        progressPercentText = TextView(this).apply {
            text = "0%"
            setTextColor(Color.WHITE)
            textSize = 11f
        }
        gaugeRow.addView(progressBar)
        gaugeRow.addView(progressPercentText)
        panelContainer.addView(gaugeRow)

        val tabBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(2), 0, dp(6))
        }
        tab1Btn = tabButton("1. 일어자막/번역") { selectPage(1) }
        tab2Btn = tabButton("2. 싱크/화면") { selectPage(2) }
        tab3Btn = tabButton("3. API/자동닫힘") { selectPage(3) }
        tabBar.addView(tab1Btn)
        tabBar.addView(tab2Btn)
        tabBar.addView(tab3Btn)
        panelContainer.addView(tabBar)

        page1Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        val row1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row1.addView(weightedBtn("자막(.ass/.srt/.zip)") {
            resetAutoCloseTimer()
            filePicker.launch(arrayOf("*/*"))
        })
        row1.addView(weightedBtn("일어자막(Jimaku)") {
            resetAutoCloseTimer()
            extractAnimeMetaFromPage(webView) {
                val ep = epInput.text.toString().trim().toIntOrNull() ?: currentEpisodeNum
                val q = queryInput.text.toString().trim().ifBlank { null }
                fetchJapaneseSubtitleFromJimaku(q, ep, forceSelectionDialog = true)
            }
        })
        page1Layout.addView(row1)

        val row2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row2.addView(weightedBtn("AI번역(원본싱크유지)") {
            resetAutoCloseTimer()
            startGeminiTranslationKeepingSync()
        })
        row2.addView(weightedBtn("자막 끄기") {
            resetAutoCloseTimer()
            translateJob?.cancel()
            isBusyWork = false
            cues = emptyList()
            fallbackWallStartMs = -1L
            subtitleTextView.text = ""
            subtitleTextView.visibility = View.GONE
            setTranslationProgress(0)
            refreshStatusLabel()
        })
        page1Layout.addView(row2)

        val manualSearchBox = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#221E293B"))
            setPadding(dp(8), dp(6), dp(8), dp(6))
        }
        val manualLabel = TextView(this).apply {
            text = "일어 자막 검색 (작품명 + 회차)"
            setTextColor(Color.parseColor("#93C5FD"))
            textSize = 10f
        }
        manualSearchBox.addView(manualLabel)

        val manualInputRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(2), 0, 0)
        }
        queryInput = EditText(this).apply {
            hint = "작품 제목 입력"
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 11f
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1.5f).apply {
                marginEnd = dp(4)
            }
        }
        epInput = EditText(this).apply {
            hint = "화"
            setText("1")
            inputType = android.text.InputType.TYPE_CLASS_NUMBER
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 11f
            gravity = Gravity.CENTER
            layoutParams = LinearLayout.LayoutParams(dp(44), ViewGroup.LayoutParams.WRAP_CONTENT).apply {
                marginEnd = dp(4)
            }
        }
        val searchBtn = Button(this).apply {
            text = "검색"
            textSize = 11f
            minimumWidth = 0
            minimumHeight = 0
            setPadding(dp(10), dp(6), dp(10), dp(6))
            setOnClickListener {
                resetAutoCloseTimer()
                val q = queryInput.text.toString().trim()
                val ep = epInput.text.toString().trim().toIntOrNull() ?: currentEpisodeNum
                if (q.isBlank()) {
                    toast("검색할 애니메이션 제목을 입력해 주세요.")
                } else {
                    fetchJapaneseSubtitleFromJimaku(q, ep, forceSelectionDialog = true)
                }
            }
        }
        manualInputRow.addView(queryInput)
        manualInputRow.addView(epInput)
        manualInputRow.addView(searchBtn)
        manualSearchBox.addView(manualInputRow)
        page1Layout.addView(manualSearchBox)

        page2Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
        }
        val syncHeaderRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }
        syncHeaderRow.addView(resettableWeightLabel("싱크(초기화)") {
            syncOffsetSec = 0.0
            saveSettings()
            refreshStatusLabel()
            toast("싱크가 0.0s로 초기화되었습니다.")
        })
        val snapSyncBtn = Button(this).apply {
            text = "기준점 스냅(±2초내)"
            textSize = 10f
            minimumWidth = 0
            minimumHeight = 0
            setPadding(dp(8), dp(4), dp(8), dp(4))
            setBackgroundColor(Color.parseColor("#1D4ED8"))
            setTextColor(Color.WHITE)
            setOnClickListener {
                resetAutoCloseTimer()
                snapSyncToCurrentMoment()
            }
        }
        syncHeaderRow.addView(snapSyncBtn)
        page2Layout.addView(syncHeaderRow)

        val syncRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        syncRow.addView(weightedMiniBtn("-1.0s") { adjustSync(-1.0) })
        syncRow.addView(weightedMiniBtn("-0.1s") { adjustSync(-0.1) })
        syncRow.addView(weightedMiniBtn("+0.1s") { adjustSync(0.1) })
        syncRow.addView(weightedMiniBtn("+1.0s") { adjustSync(1.0) })
        page2Layout.addView(syncRow)

        val fontLine = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(6), 0, 0)
        }
        fontLine.addView(resettableWeightLabel("폰트 크기(초기화)") {
            fontSizeSp = 15f
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
            toast("폰트 크기가 초기화되었습니다.")
        })
        fontLine.addView(weightedMiniBtn("폰트(-)") {
            fontSizeSp = (fontSizeSp - 1.5f).coerceAtLeast(10f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        fontLine.addView(weightedMiniBtn("폰트(+)") {
            fontSizeSp = (fontSizeSp + 1.5f).coerceAtMost(42f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        page2Layout.addView(fontLine)

        val posLine = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(4), 0, 0)
        }
        posLine.addView(resettableWeightLabel("자막 위치(초기화)") {
            if (isFullscreenMode) {
                landscapeMarginPx = dp(36)
            } else {
                portraitMarginPx = dp(275)
            }
            applySubtitleMarginForState(isFullscreenMode)
            saveSettings()
            refreshStatusLabel()
            toast("자막 위치가 초기화되었습니다.")
        })
        posLine.addView(weightedMiniBtn("위치(▲)") {
            if (isFullscreenMode) {
                landscapeMarginPx = (landscapeMarginPx + 24).coerceAtMost(600)
            } else {
                portraitMarginPx = (portraitMarginPx - 25).coerceAtLeast(60)
            }
            applySubtitleMarginForState(isFullscreenMode)
            saveSettings()
            refreshStatusLabel()
        })
        posLine.addView(weightedMiniBtn("위치(▼)") {
            if (isFullscreenMode) {
                landscapeMarginPx = (landscapeMarginPx - 24).coerceAtLeast(12)
            } else {
                portraitMarginPx = (portraitMarginPx + 25).coerceAtMost(1300)
            }
            applySubtitleMarginForState(isFullscreenMode)
            saveSettings()
            refreshStatusLabel()
        })
        page2Layout.addView(posLine)

        page3Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
        }
        apiKeyInput = EditText(this).apply {
            hint = "Gemini API Key (AIza...)"
            setText(prefs.getString("gemini_api_key", ""))
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 11f
        }
        jimakuApiKeyInput = EditText(this).apply {
            hint = "Jimaku API Key (jimaku.cc 프로필)"
            setText(prefs.getString("jimaku_api_key", ""))
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 11f
        }
        val saveApiBtn = Button(this).apply {
            text = "API 키 저장"
            setOnClickListener {
                resetAutoCloseTimer()
                val gemKey = apiKeyInput.text.toString().trim()
                val jimKey = jimakuApiKeyInput.text.toString().trim()
                apiKeyInput.setText(gemKey)
                jimakuApiKeyInput.setText(jimKey)
                prefs.edit()
                    .putString("gemini_api_key", gemKey)
                    .putString("jimaku_api_key", jimKey)
                    .apply()
                toast("Gemini / Jimaku API 키가 저장되었습니다.")
            }
        }
        page3Layout.addView(apiKeyInput)
        page3Layout.addView(jimakuApiKeyInput)
        page3Layout.addView(saveApiBtn)

        autoCloseLabel = TextView(this).apply {
            setTextColor(Color.WHITE)
            textSize = 11f
            setPadding(0, dp(6), 0, dp(2))
        }
        page3Layout.addView(autoCloseLabel)

        val timerRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        autoCloseToggleBtn = weightedMiniBtn("") {
            autoCloseEnabled = !autoCloseEnabled
            saveSettings()
            updateAutoCloseUi()
            resetAutoCloseTimer()
        }
        timerRow.addView(autoCloseToggleBtn)
        timerRow.addView(weightedMiniBtn("-1초") {
            autoCloseSeconds = (autoCloseSeconds - 1).coerceIn(3, 10)
            saveSettings()
            updateAutoCloseUi()
            resetAutoCloseTimer()
        })
        timerRow.addView(weightedMiniBtn("+1초") {
            autoCloseSeconds = (autoCloseSeconds + 1).coerceIn(3, 10)
            saveSettings()
            updateAutoCloseUi()
            resetAutoCloseTimer()
        })
        page3Layout.addView(timerRow)
        updateAutoCloseUi()

        panelContainer.addView(page1Layout)
        panelContainer.addView(page2Layout)
        panelContainer.addView(page3Layout)

        rootLayout.addView(
            panelContainer,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM
            )
        )

        selectPage(1)
        setContentView(rootLayout)
        applySubtitleMarginForState(false)
        refreshStatusLabel()
    }

    private fun applyToggleButtonStyle(fullscreen: Boolean) {
        isFullscreenMode = fullscreen
        applySubtitleMarginForState(fullscreen)
        if (fullscreen) {
            toggleBtn.textSize = 13f
            toggleBtn.setBackgroundColor(Color.parseColor("#44000000"))
            toggleBtn.setTextColor(Color.parseColor("#CCFFFFFF"))
            toggleBtn.elevation = 0f
            toggleBtn.stateListAnimator = null
            toggleBtn.layoutParams = FrameLayout.LayoutParams(
                dp(32),
                dp(32),
                Gravity.BOTTOM or Gravity.END
            ).apply {
                bottomMargin = dp(10)
                rightMargin = dp(10)
            }
        } else {
            toggleBtn.textSize = 16f
            toggleBtn.setBackgroundColor(Color.parseColor("#D9222222"))
            toggleBtn.setTextColor(Color.WHITE)
            toggleBtn.layoutParams = FrameLayout.LayoutParams(
                dp(46),
                dp(46),
                Gravity.BOTTOM or Gravity.END
            ).apply {
                bottomMargin = dp(74)
                rightMargin = dp(14)
            }
        }
        toggleBtn.visibility = if (panelContainer.visibility == View.VISIBLE) View.GONE else View.VISIBLE
        refreshStatusLabel()
    }

    private fun selectPage(page: Int) {
        resetAutoCloseTimer()
        page1Layout.visibility = if (page == 1) View.VISIBLE else View.GONE
        page2Layout.visibility = if (page == 2) View.VISIBLE else View.GONE
        page3Layout.visibility = if (page == 3) View.VISIBLE else View.GONE

        tab1Btn.setBackgroundColor(if (page == 1) Color.parseColor("#3B82F6") else Color.parseColor("#2A2A2A"))
        tab2Btn.setBackgroundColor(if (page == 2) Color.parseColor("#3B82F6") else Color.parseColor("#2A2A2A"))
        tab3Btn.setBackgroundColor(if (page == 3) Color.parseColor("#3B82F6") else Color.parseColor("#2A2A2A"))
    }

    private fun tabButton(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        textSize = 11f
        setTextColor(Color.WHITE)
        minimumHeight = 0
        setPadding(dp(6), dp(6), dp(6), dp(6))
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
            marginEnd = dp(4)
        }
        setOnClickListener { onClick() }
    }

    private fun weightedBtn(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        textSize = 11f
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
            marginEnd = dp(4)
        }
        setOnClickListener { onClick() }
    }

    private fun resettableWeightLabel(title: String, onReset: () -> Unit): TextView = TextView(this).apply {
        text = title
        setTextColor(Color.parseColor("#93C5FD"))
        textSize = 11f
        gravity = Gravity.CENTER_VERTICAL
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1.3f).apply {
            marginEnd = dp(4)
        }
        setOnClickListener {
            resetAutoCloseTimer()
            onReset()
        }
    }

    private fun weightedMiniBtn(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        textSize = 11f
        minimumWidth = 0
        minimumHeight = 0
        setPadding(dp(4), dp(6), dp(4), dp(6))
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
            marginEnd = dp(3)
        }
        setOnClickListener {
            resetAutoCloseTimer()
            onClick()
        }
    }

    private fun adjustSync(deltaSec: Double) {
        syncOffsetSec = ((syncOffsetSec + deltaSec) * 10.0).roundToInt() / 10.0
        saveSettings()
        refreshStatusLabel()
    }

    private fun applySubtitleMarginForState(landscapeOrFullscreen: Boolean) {
        if (!::subtitleTextView.isInitialized) return
        val params = subtitleTextView.layoutParams as FrameLayout.LayoutParams
        if (landscapeOrFullscreen) {
            params.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            params.topMargin = 0
            params.bottomMargin = landscapeMarginPx
        } else {
            params.gravity = Gravity.TOP or Gravity.CENTER_HORIZONTAL
            params.bottomMargin = 0
            params.topMargin = portraitMarginPx
        }
        subtitleTextView.layoutParams = params
    }

    private fun refreshStatusLabel() {
        if (!::statusTextView.isInitialized) return
        val activePx = currentVerticalMarginPx(isFullscreenMode)
        statusTextView.text =
            "싱크 ${String.format("%+.1fs", syncOffsetSec)} | ${fontSizeSp.toInt()}sp | ${activePx}px | 자막 ${cues.size}줄"
    }

    inner class PlayerBridge {
        @JavascriptInterface
        fun onVideoTime(ms: Long) {
            if (ms >= 0L) {
                val prev = iframeVideoTimeMs
                iframeVideoTimeMs = ms
                lastVideoTimeUpdateElapsedMs = SystemClock.elapsedRealtime()
                if (prev < 0L || abs(ms - prev) > 2000L) {
                    resetFallbackClock(ms)
                }
            }
        }

        @JavascriptInterface
        fun onKoreanSearchSubmitted(koreanText: String) {
            val trimmed = koreanText.trim()
            if (trimmed.isEmpty() || !containsKorean(trimmed)) return
            if (isSearchConverting || trimmed == lastConvertedKoreanInput) return

            mainHandler.post {
                val mapped = lookupKeywordEnglish(trimmed)
                if (!mapped.isNullOrBlank()) {
                    lastConvertedKoreanInput = trimmed
                    applyEnglishSearchToWeb(mapped)
                    toast("검색 변환: $mapped")
                    return@post
                }

                isSearchConverting = true
                lastConvertedKoreanInput = trimmed
                ioScope.launch {
                    try {
                        val converted = translateKoreanToEnglishFreeOrGemini(trimmed)
                            ?.replace(Regex("""(?i)\b(anime|series|show)\b"""), "")
                            ?.trim()
                        withContext(Dispatchers.Main) {
                            if (!converted.isNullOrBlank()) {
                                applyEnglishSearchToWeb(converted)
                                toast("검색 변환: $converted")
                            }
                        }
                    } finally {
                        isSearchConverting = false
                    }
                }
            }
        }
    }

    private suspend fun translateKoreanToEnglishFreeOrGemini(koreanText: String): String? {
        val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
        if (apiKey.isNotBlank()) {
            val res = callGeminiWithFallback(
                apiKey,
                geminiModelCandidates,
                "다음 한국어 검색어를 'anime' 같은 단어 없이 핵심 영문 검색어 1~2단어로만 출력하세요(설명/따옴표 금지): $koreanText"
            )
            val gemOut = res.text?.lines()?.firstOrNull()?.trim()
            if (isReasonableShortTranslation(gemOut)) return gemOut
        }
        val freeOut = freeTranslateText(koreanText, fromLang = "ko", toLang = "en")
        return if (isReasonableShortTranslation(freeOut)) freeOut else null
    }

    private fun isReasonableShortTranslation(candidate: String?): Boolean {
        if (candidate.isNullOrBlank()) return false
        return candidate.length <= 55 && candidate.split(Regex("""\s+""")).size <= 7
    }

    private fun freeTranslateText(text: String, fromLang: String, toLang: String): String? {
        return try {
            val q = URLEncoder.encode(text, "UTF-8")
            val url = URL("https://api.mymemory.translated.net/get?q=$q&langpair=$fromLang|$toLang")
            val conn = url.openConnection() as HttpURLConnection
            conn.setRequestProperty("User-Agent", "Mozilla/5.0")
            conn.connectTimeout = 4500
            conn.readTimeout = 5000
            val body = if (conn.responseCode == 200) conn.inputStream.bufferedReader().readText() else ""
            conn.disconnect()
            if (body.isBlank()) return null
            val translated = JSONObject(body)
                .optJSONObject("responseData")
                ?.optString("translatedText")
                ?.trim()
            if (translated.isNullOrBlank() || translated.equals(text, ignoreCase = true)) null else translated
        } catch (_: Exception) {
            null
        }
    }

    private fun lookupKeywordEnglish(koreanText: String): String? {
        koToEnKeywords[koreanText]?.let { return it }
        koToEnKeywords.entries.firstOrNull { koreanText.contains(it.key) }?.let { return it.value }
        return null
    }

    private fun containsKorean(text: String): Boolean =
        text.any { it.code in 0xAC00..0xD7A3 || it.code in 0x3131..0x318E }

    private fun applyEnglishSearchToWeb(englishTitle: String) {
        if (englishTitle == lastAppliedEnglishQuery) return
        lastAppliedEnglishQuery = englishTitle
        val safeTitle = JSONObject.quote(englishTitle)
        val js = """
            (function() {
                const target = $safeTitle;
                const inputs = Array.from(document.querySelectorAll('input[type="search"], input[type="text"], input:not([type])'));
                const searchInput = inputs.find(el => /search|anime|query|q/i.test((el.placeholder || '') + (el.name || '') + (el.id || ''))) || inputs[0];
                if (!searchInput) return;
                searchInput.dataset.koLocked = '1';
                const setter = Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value')?.set;
                if (setter) setter.call(searchInput, target);
                else searchInput.value = target;
                searchInput.dispatchEvent(new Event('input', { bubbles: true }));
                searchInput.dispatchEvent(new Event('change', { bubbles: true }));
                searchInput.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', code: 'Enter', keyCode: 13, which: 13, bubbles: true }));
                searchInput.dispatchEvent(new KeyboardEvent('keyup', { key: 'Enter', code: 'Enter', keyCode: 13, which: 13, bubbles: true }));
                const form = searchInput.closest('form');
                if (form) form.dispatchEvent(new Event('submit', { bubbles: true, cancelable: true }));
                setTimeout(() => { delete searchInput.dataset.koLocked; }, 1500);
            })();
        """.trimIndent()
        webView.evaluateJavascript(js, null)
    }

    private fun setupWebView() {
        webView.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            setSupportMultipleWindows(true)
            javaScriptCanOpenWindowsAutomatically = false
            mediaPlaybackRequiresUserGesture = false
            useWideViewPort = true
            loadWithOverviewMode = true
            mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            userAgentString = userAgentString.replace("; wv", "")
        }

        webView.addJavascriptInterface(PlayerBridge(), "ReAnimeBridge")

        webView.webViewClient = object : WebViewClient() {
            override fun onPageStarted(view: WebView?, url: String?, favicon: android.graphics.Bitmap?) {
                super.onPageStarted(view, url, favicon)
                iframeVideoTimeMs = -1L
                lastVideoTimeUpdateElapsedMs = 0L
                lastConvertedKoreanInput = ""
                lastAppliedEnglishQuery = ""
                guessTitleFromUrl(url)?.let { guessed ->
                    if (guessed.isNotBlank() && guessed != lastTrackedTitleKey) {
                        lastTrackedTitleKey = guessed
                        currentTitle = guessed
                        clearSubtitlesForNewAnime(guessed)
                    }
                }
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                injectAllFramesHook(view)
                extractAnimeMetaFromPage(view)
            }

            override fun shouldOverrideUrlLoading(
                view: WebView?,
                request: WebResourceRequest?
            ): Boolean {
                val url = request?.url?.toString() ?: return false
                if (isAdUrl(url)) return true
                val host = Uri.parse(url).host?.lowercase().orEmpty()
                if (request.isForMainFrame && host.isNotEmpty() &&
                    host != "reanime.cz" && !host.endsWith(".reanime.cz")
                ) {
                    return true
                }
                return false
            }

            override fun shouldInterceptRequest(
                view: WebView?,
                request: WebResourceRequest?
            ): WebResourceResponse? {
                val url = request?.url?.toString() ?: return super.shouldInterceptRequest(view, request)
                if (isAdUrl(url)) {
                    return WebResourceResponse(
                        "text/plain",
                        "utf-8",
                        ByteArrayInputStream(ByteArray(0))
                    )
                }
                return super.shouldInterceptRequest(view, request)
            }
        }

        webView.webChromeClient = object : WebChromeClient() {
            override fun onCreateWindow(
                view: WebView?,
                isDialog: Boolean,
                isUserGesture: Boolean,
                resultMsg: Message?
            ): Boolean = true

            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (customView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                customView = view
                customViewCallback = callback
                webView.visibility = View.GONE
                rootLayout.addView(
                    customView,
                    0,
                    FrameLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.MATCH_PARENT
                    )
                )
                requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE
                setSystemBarsVisible(false)
                applyToggleButtonStyle(fullscreen = true)
            }

            override fun onHideCustomView() {
                if (customView == null) return
                rootLayout.removeView(customView)
                customView = null
                customViewCallback?.onCustomViewHidden()
                customViewCallback = null
                webView.visibility = View.VISIBLE
                requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED
                setSystemBarsVisible(true)
                applyToggleButtonStyle(fullscreen = false)
                mainHandler.postDelayed({
                    applySubtitleMarginForState(false)
                    injectAllFramesHook(webView)
                }, 200L)
            }
        }
    }

    private fun guessTitleFromUrl(url: String?): String? {
        if (url.isNullOrBlank()) return null
        val path = Uri.parse(url).path.orEmpty()
        val slug = path.split("/")
            .lastOrNull { it.isNotBlank() && !it.startsWith("episode", ignoreCase = true) }
            ?: return null
        val cleaned = slug
            .replace(Regex("""(?i)-episode-\d+.*$"""), "")
            .replace(Regex("""[-_]+"""), " ")
            .trim()
        return if (cleaned.length >= 2 && !cleaned.equals("reanime", ignoreCase = true)) cleaned else null
    }

    private fun extractEpisodeFromUrl(url: String?): Int? {
        if (url.isNullOrBlank()) return null
        return Regex("""(?i)episode[-_\s]*(\d+)""").find(url)?.groupValues?.get(1)?.toIntOrNull()
    }

    private fun injectAllFramesHook(view: WebView?) {
        val js = """
            (function() {
                function triggerKoConversion(inp) {
                    if (!inp || inp.dataset.koLocked) return;
                    const val = (inp.value || '').trim();
                    if (/[ㄱ-ㅎㅏ-ㅣ가-힣]/.test(val) && window.ReAnimeBridge) {
                        window.ReAnimeBridge.onKoreanSearchSubmitted(val);
                    }
                }

                function bindSearchHooks(doc) {
                    if (!doc) return;
                    const inputs = Array.from(doc.querySelectorAll('input[type="search"], input[type="text"], input:not([type])'));
                    inputs.forEach(inp => {
                        if (inp.dataset.reanimeSearchBound) return;
                        inp.dataset.reanimeSearchBound = '1';
                        inp.addEventListener('keydown', function(e) {
                            if (e.key === 'Enter' || e.keyCode === 13) {
                                triggerKoConversion(inp);
                            }
                        }, true);
                        inp.addEventListener('change', function() {
                            triggerKoConversion(inp);
                        }, true);
                        const form = inp.closest('form');
                        if (form && !form.dataset.reanimeFormBound) {
                            form.dataset.reanimeFormBound = '1';
                            form.addEventListener('submit', function() {
                                triggerKoConversion(inp);
                            }, true);
                        }
                    });
                }

                function scanDoc(doc) {
                    if (!doc) return;
                    bindSearchHooks(doc);
                    const videos = Array.from(doc.querySelectorAll('video'));
                    const activeVideo = videos.find(v => !v.paused && v.currentTime > 0) || videos[0];
                    if (activeVideo && window.ReAnimeBridge) {
                        window.ReAnimeBridge.onVideoTime(Math.round((activeVideo.currentTime || 0) * 1000));
                    }
                    doc.querySelectorAll('iframe').forEach(f => {
                        try { scanDoc(f.contentDocument); } catch (e) {}
                    });
                }

                window.__reanimeScanDoc = () => scanDoc(document);
                if (!window.__reanimeHooked) {
                    window.__reanimeHooked = true;
                    setInterval(() => scanDoc(document), 250);
                }
                scanDoc(document);
            })();
        """.trimIndent()
        view?.evaluateJavascript(js, null)
    }

    private fun extractAnimeMetaFromPage(view: WebView?, onDone: (() -> Unit)? = null) {
        val urlEp = extractEpisodeFromUrl(view?.url)
        val urlTitle = guessTitleFromUrl(view?.url)
        val js = """
            (function() {
                const bodyText = document.body ? document.body.innerText : '';
                const epMatch = bodyText.match(/(?:Episode|Ep\.?|제)\s*(\d+)/i);
                const homeCrumb = Array.from(document.querySelectorAll('a, span, li, div'))
                    .map(el => (el.innerText || '').trim())
                    .find(t => /^home\s*>\s*.+/i.test(t) && t.length < 180);
                let pickedTitle = '';
                if (homeCrumb) {
                    const parts = homeCrumb.split('>').map(s => s.trim()).filter(Boolean);
                    pickedTitle = parts.find(p => !/^home$/i.test(p) && !/^(?:episode|ep\.?)\s*\d+/i.test(p)) || '';
                }
                if (!pickedTitle) {
                    const heading = document.querySelector('h1, h2');
                    const hText = heading ? (heading.innerText || '').trim() : '';
                    if (hText && !/weekly schedule|latest episodes|stream/i.test(hText)) {
                        pickedTitle = hText;
                    }
                }
                return JSON.stringify({
                    title: pickedTitle,
                    ep: epMatch ? parseInt(epMatch[1], 10) : 0
                });
            })();
        """.trimIndent()
        view?.evaluateJavascript(js) { raw ->
            try {
                val cleaned = raw?.trim('"')?.replace("\\\"", "\"")?.replace("\\\\", "\\")
                val obj = if (!cleaned.isNullOrBlank()) JSONObject(cleaned) else JSONObject()
                val rawTitle = obj.optString("title").trim().ifBlank { urlTitle.orEmpty() }
                if (rawTitle.isNotEmpty() && !rawTitle.equals("Stream", ignoreCase = true)) {
                    val cleanTitle = cleanEnglishAnimeTitle(rawTitle)
                    val normKey = cleanTitle.lowercase()
                    if (normKey.isNotEmpty() && normKey != lastTrackedTitleKey) {
                        lastTrackedTitleKey = normKey
                        currentTitle = cleanTitle
                        clearSubtitlesForNewAnime(cleanTitle)
                    } else if (cleanTitle.isNotEmpty()) {
                        currentTitle = cleanTitle
                    }
                }
                val parsedEp = obj.optInt("ep", 0)
                val resolvedEp = when {
                    parsedEp > 0 -> parsedEp
                    (urlEp ?: 0) > 0 -> urlEp!!
                    else -> currentEpisodeNum.coerceAtLeast(1)
                }
                currentEpisodeNum = resolvedEp
                if (::epInput.isInitialized) {
                    epInput.setText(currentEpisodeNum.toString())
                }
            } catch (_: Exception) {
            } finally {
                onDone?.invoke()
            }
        } ?: onDone?.invoke()
    }

    private fun isAdUrl(url: String?): Boolean {
        if (url.isNullOrBlank()) return false
        val lower = url.lowercase()
        val host = Uri.parse(url).host?.lowercase().orEmpty()
        if (adKeywords.any { lower.contains(it) || host.contains(it) }) return true
        val isMain = host == "reanime.cz" || host.endsWith(".reanime.cz")
        return !isMain && (
            lower.contains("popunder") ||
                lower.contains("popup") ||
                lower.contains("/ads") ||
                lower.contains("clickid")
            )
    }

    private fun setSystemBarsVisible(visible: Boolean) {
        WindowCompat.setDecorFitsSystemWindows(window, visible)
        val controller = WindowInsetsControllerCompat(window, rootLayout)
        if (visible) {
            controller.show(WindowInsetsCompat.Type.systemBars())
        } else {
            controller.hide(WindowInsetsCompat.Type.systemBars())
            controller.systemBarsBehavior =
                WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
        }
    }

    private fun handlePickedSubtitleFile(uri: Uri) {
        ioScope.launch {
            try {
                val inputStream = contentResolver.openInputStream(uri) ?: return@launch
                val name = uri.lastPathSegment?.lowercase().orEmpty()
                val parsed = parseAnySubtitleStream(name, inputStream)
                withContext(Dispatchers.Main) {
                    if (isValidSubtitleList(parsed)) {
                        applySubtitleCuesKeepSync(parsed, "로컬 자막")
                        toast("자막 ${cues.size}줄 불러옴")
                    } else {
                        toast("올바른 자막 내용을 찾을 수 없습니다.")
                    }
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    toast("자막 파일 파싱 실패: ${e.message}")
                }
            }
        }
    }

    private fun parseAnySubtitleStream(nameLower: String, rawStream: InputStream): List<SubtitleCue> {
        val bytes = rawStream.readBytes()
        if (bytes.isEmpty()) return emptyList()
        if (nameLower.endsWith(".zip") || (bytes.size >= 2 && bytes[0] == 0x50.toByte() && bytes[1] == 0x4B.toByte())) {
            val zipParsed = parseZipStream(ByteArrayInputStream(bytes))
            if (isValidSubtitleList(zipParsed)) return zipParsed
        }
        val text = decodeSubtitleBytes(bytes)
        val trimmedStart = text.trimStart()
        if (trimmedStart.startsWith("<!DOCTYPE", ignoreCase = true) ||
            trimmedStart.startsWith("<html", ignoreCase = true) ||
            trimmedStart.startsWith("<script", ignoreCase = true)
        ) {
            return emptyList()
        }
        val parsed = when {
            nameLower.endsWith(".ass") || text.contains("[Script Info]") || text.contains("Dialogue:") -> parseAss(text)
            nameLower.endsWith(".smi") || text.contains("<SAMI>", ignoreCase = true) || text.contains("<SYNC", ignoreCase = true) -> parseSmi(text)
            else -> parseSrtOrVtt(text)
        }
        return if (isValidSubtitleList(parsed)) parsed else emptyList()
    }

    private fun decodeSubtitleBytes(bytes: ByteArray): String {
        val utf8 = String(bytes, Charsets.UTF_8)
        if (!utf8.contains('\uFFFD')) return utf8
        return try {
            String(bytes, charset("EUC-KR"))
        } catch (_: Exception) {
            utf8
        }
    }

    private fun parseZipStream(rawStream: InputStream): List<SubtitleCue> {
        ZipInputStream(rawStream).use { zis ->
            var entry = zis.nextEntry
            while (entry != null) {
                if (!entry.isDirectory) {
                    val entryName = entry.name.lowercase()
                    if (entryName.endsWith(".srt") || entryName.endsWith(".ass") || entryName.endsWith(".vtt") || entryName.endsWith(".smi")) {
                        val entryBytes = zis.readBytes()
                        val content = decodeSubtitleBytes(entryBytes)
                        val parsed = when {
                            entryName.endsWith(".ass") -> parseAss(content)
                            entryName.endsWith(".smi") -> parseSmi(content)
                            else -> parseSrtOrVtt(content)
                        }
                        if (isValidSubtitleList(parsed)) return parsed
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return emptyList()
    }

    private fun parseSmi(raw: String): List<SubtitleCue> {
        val result = mutableListOf<SubtitleCue>()
        val syncRegex = Regex("""(?is)<sync\s+start\s*=\s*(\d+)[^>]*>(.*?)(?=(?:<sync\s+start\s*=|</body|$))""")
        val matches = syncRegex.findAll(raw).toList()
        for (i in matches.indices) {
            val m = matches[i]
            val start = m.groupValues[1].toLongOrNull() ?: continue
            val nextStart = matches.getOrNull(i + 1)?.groupValues?.get(1)?.toLongOrNull() ?: (start + 3500L)
            val clean = m.groupValues[2]
                .replace(Regex("""(?is)<p[^>]*>"""), "")
                .replace(Regex("""(?i)<br\s*/?>"""), "\n")
                .replace(Regex("""<[^>]+>"""), "")
                .replace("&nbsp;", " ")
                .trim()
            val end = nextStart.coerceAtMost(start + 15_000L)
            if (clean.isNotEmpty() && end > start) {
                result.add(SubtitleCue(start, end, clean))
            }
        }
        return result
    }

    private fun parseSrtOrVtt(raw: String): List<SubtitleCue> {
        val result = mutableListOf<SubtitleCue>()
        val blocks = raw.replace("\r\n", "\n").split("\n\n")
        val timeRegex = Regex("""(?:(\d{1,2}):)?(\d{2}):(\d{2})[,.](\d{3})\s*-->\s*(?:(\d{1,2}):)?(\d{2}):(\d{2})[,.](\d{3})""")
        for (block in blocks) {
            val lines = block.lines().filter { it.isNotBlank() }
            val match = lines.firstNotNullOfOrNull { timeRegex.find(it) } ?: continue
            val start = toMs(
                match.groupValues[1].toLongOrNull() ?: 0L,
                match.groupValues[2].toLong(),
                match.groupValues[3].toLong(),
                match.groupValues[4].toLong()
            )
            val end = toMs(
                match.groupValues[5].toLongOrNull() ?: 0L,
                match.groupValues[6].toLong(),
                match.groupValues[7].toLong(),
                match.groupValues[8].toLong()
            )
            val timeLineIdx = lines.indexOfFirst { timeRegex.containsMatchIn(it) }
            val text = lines.drop(timeLineIdx + 1)
                .joinToString("\n")
                .replace(Regex("""<[^>]+>"""), "")
                .trim()
            if (text.isNotEmpty() && end > start) {
                result.add(SubtitleCue(start, end, text))
            }
        }
        return result
    }

    private fun parseAss(raw: String): List<SubtitleCue> {
        val result = mutableListOf<SubtitleCue>()
        val assRegex = Regex("""^Dialogue:\s*\d+,(\d+):(\d{2}):(\d{2})\.(\d{2}),(\d+):(\d{2}):(\d{2})\.(\d{2}),[^,]*,[^,]*,\d+,\d+,\d+,[^,]*,(.*)$""")
        for (line in raw.replace("\r\n", "\n").lines()) {
            val m = assRegex.find(line) ?: continue
            val start = toMs(
                m.groupValues[1].toLong(),
                m.groupValues[2].toLong(),
                m.groupValues[3].toLong(),
                m.groupValues[4].toLong() * 10
            )
            val end = toMs(
                m.groupValues[5].toLong(),
                m.groupValues[6].toLong(),
                m.groupValues[7].toLong(),
                m.groupValues[8].toLong() * 10
            )
            val cleanText = m.groupValues[9]
                .replace(Regex("""\{[^}]*\}"""), "")
                .replace("\\N", "\n")
                .replace("\\n", "\n")
                .trim()
            if (cleanText.isNotEmpty() && end > start) {
                result.add(SubtitleCue(start, end, cleanText))
            }
        }
        return result
    }

    private fun toMs(h: Long, m: Long, s: Long, ms: Long): Long =
        ((h * 3600) + (m * 60) + s) * 1000 + ms

    private fun cleanEnglishAnimeTitle(rawTitle: String): String {
        return rawTitle
            .replace(
                Regex("""(?i)\b(watch|free|anime|online|sub|dub|stream|streaming|episode\s*\d+|ep\s*\d+|season\s*\d+|part\s*\d+|uncensored|re:anime)\b"""),
                " "
            )
            .replace(Regex("""[|•·/\\]+"""), " ")
            .replace(Regex("""\s+"""), " ")
            .trim()
    }

    private fun searchJimakuEntries(query: String, jimakuKey: String): List<JimakuEntryItem> {
        if (query.isBlank()) return emptyList()
        return try {
            val encoded = URLEncoder.encode(query, "UTF-8")
            val url = URL("$jimakuBaseUrl/api/entries/search?query=$encoded")
            val conn = url.openConnection() as HttpURLConnection
            conn.setRequestProperty("User-Agent", "ReAnimeAndroid/1.0")
            if (jimakuKey.isNotBlank()) {
                conn.setRequestProperty("Authorization", jimakuKey)
            }
            conn.connectTimeout = 6000
            conn.readTimeout = 7000
            val body = if (conn.responseCode == 200) conn.inputStream.bufferedReader().readText() else ""
            conn.disconnect()
            if (body.isBlank()) return emptyList()

            val arr = if (body.trimStart().startsWith("[")) {
                JSONArray(body)
            } else {
                JSONObject(body).optJSONArray("data") ?: JSONArray()
            }
            val out = mutableListOf<JimakuEntryItem>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val id = obj.optInt("id", -1)
                val name = obj.optString("name").trim()
                val enName = obj.optString("english_name").trim()
                val jpName = obj.optString("japanese_name").trim()
                val display = name.ifBlank { enName.ifBlank { jpName } }
                if (id > 0 && display.isNotEmpty()) {
                    out.add(JimakuEntryItem(id, display, enName, jpName))
                }
            }
            val tokens = query.split(Regex("""\s+""")).filter { it.length >= 2 }
            out.sortedByDescending { item ->
                var score = 0
                val hay = "${item.name} ${item.englishName} ${item.japaneseName}"
                if (hay.contains(query, ignoreCase = true)) score += 100
                for (tk in tokens) {
                    if (hay.contains(tk, ignoreCase = true)) score += 20
                }
                score
            }
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun fetchJimakuFilesForEntry(
        entryId: Int,
        targetEpisode: Int,
        jimakuKey: String
    ): List<JimakuFileItem> {
        return try {
            val epParam = if (targetEpisode > 0) "?episode=$targetEpisode" else ""
            val url = URL("$jimakuBaseUrl/api/entries/$entryId/files$epParam")
            val conn = url.openConnection() as HttpURLConnection
            conn.setRequestProperty("User-Agent", "ReAnimeAndroid/1.0")
            if (jimakuKey.isNotBlank()) {
                conn.setRequestProperty("Authorization", jimakuKey)
            }
            conn.connectTimeout = 6000
            conn.readTimeout = 7000
            val body = if (conn.responseCode == 200) conn.inputStream.bufferedReader().readText() else ""
            conn.disconnect()
            if (body.isBlank()) return emptyList()

            val arr = if (body.trimStart().startsWith("[")) {
                JSONArray(body)
            } else {
                JSONObject(body).optJSONArray("files") ?: JSONObject(body).optJSONArray("data") ?: JSONArray()
            }
            val out = mutableListOf<JimakuFileItem>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val fname = obj.optString("name").trim()
                val rawUrl = obj.optString("url").trim()
                val fullUrl = when {
                    rawUrl.startsWith("http") -> rawUrl
                    rawUrl.startsWith("/") -> "$jimakuBaseUrl$rawUrl"
                    else -> ""
                }
                if (fname.isNotEmpty() && fullUrl.isNotEmpty()) {
                    val isWeb = fname.contains("web", ignoreCase = true) || fname.contains("crunchy", ignoreCase = true)
                    out.add(JimakuFileItem(fname, fullUrl, isWeb))
                }
            }
            // 스트리밍 영상과 싱크가 맞을 확률이 높은 WEB 자막 우선 정렬
            out.sortedByDescending { if (it.isWebRelease) 1 else 0 }
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun fetchJapaneseSubtitleFromJimaku(
        manualQuery: String?,
        targetEpisode: Int,
        forceSelectionDialog: Boolean = false
    ) {
        val jimakuKey = prefs.getString("jimaku_api_key", "").orEmpty().trim()
        val searchTitle = if (!manualQuery.isNullOrBlank()) {
            manualQuery.trim()
        } else {
            cleanEnglishAnimeTitle(currentTitle).ifBlank {
                guessTitleFromUrl(webView.url).orEmpty()
            }
        }

        if (searchTitle.isBlank()) {
            toast("작품 제목이 없습니다. 검색란에 제목을 입력해 주세요.")
            return
        }

        if (jimakuKey.isBlank()) {
            openJimakuWebPopup("$jimakuBaseUrl/?q=${URLEncoder.encode(searchTitle, "UTF-8")}", "$searchTitle ${targetEpisode}화")
            return
        }

        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        ioScope.launch {
            try {
                withContext(Dispatchers.Main) {
                    queryInput.setText(searchTitle)
                    epInput.setText(targetEpisode.toString())
                    statusTextView.text = "Jimaku 일어자막 검색($searchTitle / ${targetEpisode}화)..."
                }

                val entries = searchJimakuEntries(searchTitle, jimakuKey)
                if (entries.isEmpty()) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        resetAutoCloseTimer()
                        openJimakuWebPopup("$jimakuBaseUrl/?q=${URLEncoder.encode(searchTitle, "UTF-8")}", "$searchTitle ${targetEpisode}화")
                    }
                    return@launch
                }

                val chosenEntry = if (forceSelectionDialog && entries.size > 1) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        val labels = entries.take(10).map {
                            val sub = it.japaneseName.ifBlank { it.englishName }
                            if (sub.isNotBlank()) "${it.name} ($sub)" else it.name
                        }.toTypedArray()
                        AlertDialog.Builder(this@MainActivity)
                            .setTitle("Jimaku 작품 선택 (${targetEpisode}화)")
                            .setItems(labels) { _, which ->
                                downloadAndApplyJimakuFile(entries[which], targetEpisode, jimakuKey)
                            }
                            .setOnCancelListener { resetAutoCloseTimer() }
                            .setNegativeButton("취소") { _, _ -> resetAutoCloseTimer() }
                            .show()
                    }
                    return@launch
                } else {
                    entries.first()
                }

                downloadAndApplyJimakuFile(chosenEntry, targetEpisode, jimakuKey)
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                    toast("Jimaku 조회 오류: ${e.message}")
                }
            }
        }
    }

    private fun downloadAndApplyJimakuFile(
        entry: JimakuEntryItem,
        targetEpisode: Int,
        jimakuKey: String
    ) {
        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        ioScope.launch {
            try {
                val files = fetchJimakuFilesForEntry(entry.id, targetEpisode, jimakuKey)
                if (files.isEmpty()) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        resetAutoCloseTimer()
                        openJimakuWebPopup("$jimakuBaseUrl/entry/${entry.id}", "${entry.name} ${targetEpisode}화")
                    }
                    return@launch
                }

                val applyFile: (JimakuFileItem) -> Unit = { fileItem ->
                    ioScope.launch {
                        val parsed = downloadSubtitleBytesFromUrl(fileItem.url, jimakuKey)
                        withContext(Dispatchers.Main) {
                            isBusyWork = false
                            if (isValidSubtitleList(parsed)) {
                                applySubtitleCuesKeepSync(parsed, "일어자막(${fileItem.name})")
                                toast("일어자막 적용 완료 (${cues.size}줄)")
                            } else {
                                toast("선택한 자막 파일을 파싱할 수 없습니다.")
                            }
                            resetAutoCloseTimer()
                        }
                    }
                }

                if (files.size == 1) {
                    applyFile(files.first())
                } else {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        val labels = files.take(12).map {
                            val tag = if (it.isWebRelease) "[WEB추천] " else ""
                            "$tag${it.name}"
                        }.toTypedArray()
                        AlertDialog.Builder(this@MainActivity)
                            .setTitle("자막 파일 선택 (${targetEpisode}화)")
                            .setItems(labels) { _, which -> applyFile(files[which]) }
                            .setOnCancelListener { resetAutoCloseTimer() }
                            .setNegativeButton("취소") { _, _ -> resetAutoCloseTimer() }
                            .show()
                    }
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                    toast("Jimaku 자막 다운로드 오류: ${e.message}")
                }
            }
        }
    }

    private fun downloadSubtitleBytesFromUrl(targetUrl: String, jimakuKey: String = ""): List<SubtitleCue> {
        if (targetUrl.isBlank() || (!targetUrl.startsWith("http://") && !targetUrl.startsWith("https://"))) {
            return emptyList()
        }
        return try {
            val conn = URL(targetUrl).openConnection() as HttpURLConnection
            conn.instanceFollowRedirects = true
            conn.setRequestProperty("User-Agent", "ReAnimeAndroid/1.0")
            if (jimakuKey.isNotBlank() && targetUrl.contains("jimaku.cc", ignoreCase = true)) {
                conn.setRequestProperty("Authorization", jimakuKey)
            }
            conn.connectTimeout = 7000
            conn.readTimeout = 8000
            val bytes = conn.inputStream.use { it.readBytes() }
            conn.disconnect()
            parseAnySubtitleStream(targetUrl.lowercase(), ByteArrayInputStream(bytes))
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun openJimakuWebPopup(url: String, titleLabel: String) {
        val popupWebView = WebView(this).apply {
            settings.javaScriptEnabled = true
            settings.domStorageEnabled = true
            setDownloadListener { downloadUrl, _, _, _, _ ->
                ioScope.launch {
                    val parsed = downloadSubtitleBytesFromUrl(downloadUrl)
                    if (isValidSubtitleList(parsed)) {
                        withContext(Dispatchers.Main) {
                            applySubtitleCuesKeepSync(parsed, "Jimaku자막")
                            toast("일어자막 적용 완료 (${cues.size}줄)")
                        }
                    }
                }
            }
            loadUrl(url)
        }

        AlertDialog.Builder(this)
            .setTitle("Jimaku 자막 ($titleLabel)")
            .setView(popupWebView)
            .setOnDismissListener { resetAutoCloseTimer() }
            .setPositiveButton("닫기") { _, _ -> resetAutoCloseTimer() }
            .show()
    }

    /**
     * 현재 불러온 자막 큐(일어/원문)의 startMs와 endMs 타임코드를 그대로 유지하면서
     * 대사(text)만 Gemini로 한국어 번역합니다.
     */
    private fun startGeminiTranslationKeepingSync() {
        val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
        if (apiKey.isBlank()) {
            toast("3. API/자동닫힘 탭에서 먼저 Gemini API 키를 저장해 주세요.")
            return
        }
        if (cues.isEmpty()) {
            toast("먼저 일어자막이나 로컬 자막 파일을 불러와 주세요.")
            return
        }

        translateJob?.cancel()
        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        setTranslationProgress(5)

        val sourceSnapshot = cues.toList()
        translateJob = ioScope.launch {
            try {
                val translatedAll = mutableListOf<SubtitleCue>()
                val chunkSize = 35
                val total = sourceSnapshot.size
                var idxCursor = 0

                while (idxCursor < total) {
                    val chunk = sourceSnapshot.subList(idxCursor, (idxCursor + chunkSize).coerceAtMost(total))
                    val payload = chunk.mapIndexed { i, cue ->
                        "${i + 1}|${cue.text.replace("\n", " / ")}"
                    }.joinToString("\n")

                    val prompt = """
                        다음 애니메이션 자막 줄들을 자연스러운 한국어로 번역해 주세요.
                        - 일본어 인명은 반드시 '성 + 이름' 순서로 표기하세요.
                        - 각 줄의 번호(1|...)와 줄 개수를 정확히 유지하고 한국어 대사만 출력하세요.
                        - 설명이나 부가 문장은 쓰지 마세요.

                        $payload
                    """.trimIndent()

                    val callRes = callGeminiWithFallback(apiKey, geminiModelCandidates, prompt)
                    val outText = callRes.text
                    if (!outText.isNullOrBlank()) {
                        val parsedLines = outText.lines()
                            .map { it.trim().removePrefix("```").removeSuffix("```").trim() }
                            .filter { it.isNotEmpty() }

                        chunk.forEachIndexed { localIdx, origCue ->
                            val rawLine = parsedLines.getOrNull(localIdx)
                                ?.replace(Regex("""^\s*\d+\s*\|\s*"""), "")
                                ?.trim()
                                .orEmpty()
                            val cleanKo = sanitizeSubtitleText(rawLine)
                            // 원본 startMs와 endMs 타임코드는 그대로 보존
                            translatedAll.add(
                                origCue.copy(text = if (cleanKo.isNotEmpty()) cleanKo else origCue.text)
                            )
                        }
                    } else {
                        for (origCue in chunk) {
                            val fallbackKo = freeTranslateText(origCue.text, fromLang = "ja", toLang = "ko")
                                ?: freeTranslateText(origCue.text, fromLang = "en", toLang = "ko")
                            translatedAll.add(
                                origCue.copy(text = sanitizeSubtitleText(fallbackKo ?: origCue.text))
                            )
                        }
                    }

                    idxCursor += chunk.size
                    val pct = ((idxCursor.toFloat() / total) * 100f).toInt().coerceIn(5, 100)
                    withContext(Dispatchers.Main) {
                        setTranslationProgress(pct)
                        statusTextView.text = "AI번역(원본싱크유지) $pct% (${translatedAll.size}/$total)"
                    }
                }

                withContext(Dispatchers.Main) {
                    setTranslationProgress(100)
                    applySubtitleCuesKeepSync(translatedAll, "AI번역(원본싱크)")
                    toast("AI번역 완료: 원본 타임코드 유지 (${cues.size}줄)")
                }
            } finally {
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                }
            }
        }
    }

    private fun callGeminiWithFallback(apiKey: String, models: List<String>, prompt: String): GeminiCallResult {
        var primaryError = "응답 없음"
        val useHeaderAuth = apiKey.startsWith("AQ.")
        for ((index, model) in models.withIndex()) {
            try {
                val endpoint = if (useHeaderAuth) {
                    "https://generativelanguage.googleapis.com/v1beta/models/$model:generateContent"
                } else {
                    "https://generativelanguage.googleapis.com/v1beta/models/$model:generateContent?key=$apiKey"
                }
                val url = URL(endpoint)
                val conn = url.openConnection() as HttpURLConnection
                conn.requestMethod = "POST"
                conn.setRequestProperty("Content-Type", "application/json; charset=UTF-8")
                if (useHeaderAuth) {
                    conn.setRequestProperty("x-goog-api-key", apiKey)
                }
                conn.doOutput = true
                conn.connectTimeout = 8000
                conn.readTimeout = 18000

                val body = JSONObject().apply {
                    put("contents", JSONArray().apply {
                        put(JSONObject().apply {
                            put("parts", JSONArray().apply {
                                put(JSONObject().apply { put("text", prompt) })
                            })
                        })
                    })
                }
                conn.outputStream.use { it.write(body.toString().toByteArray(Charsets.UTF_8)) }

                val code = conn.responseCode
                if (code == 200) {
                    val resJson = JSONObject(conn.inputStream.bufferedReader().readText())
                    val text = resJson.optJSONArray("candidates")
                        ?.optJSONObject(0)
                        ?.optJSONObject("content")
                        ?.optJSONArray("parts")
                        ?.optJSONObject(0)
                        ?.optString("text")
                    conn.disconnect()
                    if (!text.isNullOrBlank()) {
                        return GeminiCallResult(text = text, lastErrorSummary = "OK ($model)")
                    }
                    if (index == 0) primaryError = "$model 빈 응답"
                } else {
                    val errRaw = try {
                        conn.errorStream?.bufferedReader()?.readText().orEmpty()
                    } catch (_: Exception) {
                        ""
                    }
                    conn.disconnect()
                    val apiMsg = try {
                        JSONObject(errRaw).optJSONObject("error")?.optString("message").orEmpty()
                    } catch (_: Exception) {
                        ""
                    }
                    val formattedErr = "HTTP $code ($model)${if (apiMsg.isNotBlank()) ": ${apiMsg.take(40)}" else ""}"
                    if (index == 0 || (code != 404 && primaryError.contains("404"))) {
                        primaryError = formattedErr
                    } else if (primaryError == "응답 없음") {
                        primaryError = formattedErr
                    }
                }
            } catch (e: Exception) {
                val exErr = "$model: ${e.message?.take(35)}"
                if (index == 0 || primaryError == "응답 없음") {
                    primaryError = exErr
                }
            }
        }
        return GeminiCallResult(text = null, lastErrorSummary = primaryError)
    }

    private fun getCurrentEffectiveVideoMs(): Long {
        val nowElapsed = SystemClock.elapsedRealtime()
        val hasFreshVideoTime = iframeVideoTimeMs >= 0L && (nowElapsed - lastVideoTimeUpdateElapsedMs) <= 2000L
        if (hasFreshVideoTime) {
            return iframeVideoTimeMs
        }
        if (fallbackWallStartMs < 0L) {
            return 0L
        }
        return (fallbackCueStartMs + (nowElapsed - fallbackWallStartMs).coerceAtLeast(0L)).coerceAtLeast(0L)
    }

    private fun updateSubtitleAtCurrentTime() {
        if (!::subtitleTextView.isInitialized) return

        if (cues.isEmpty()) {
            if (subtitleTextView.visibility != View.GONE) {
                subtitleTextView.text = ""
                subtitleTextView.visibility = View.GONE
            }
            return
        }

        val nowElapsed = SystemClock.elapsedRealtime()
        val hasFreshVideoTime = iframeVideoTimeMs >= 0L && (nowElapsed - lastVideoTimeUpdateElapsedMs) <= 2000L
        if (hasFreshVideoTime) {
            renderCueForTime(iframeVideoTimeMs)
            return
        }

        if (fallbackWallStartMs < 0L) {
            resetFallbackClock(cues.first().startMs)
        }
        val elapsedSinceFallback = (nowElapsed - fallbackWallStartMs).coerceAtLeast(0L)
        var simulatedMs = fallbackCueStartMs + elapsedSinceFallback
        val maxEndMs = cues.last().endMs
        if (maxEndMs > 0L && simulatedMs > maxEndMs + 2000L) {
            resetFallbackClock(cues.first().startMs)
            simulatedMs = cues.first().startMs
        }
        renderCueForTime(simulatedMs)
    }

    private fun renderCueForTime(videoMs: Long) {
        val adjustedMs = (videoMs + (syncOffsetSec * 1000.0).toLong()).coerceAtLeast(0L)
        val active = cues.firstOrNull { adjustedMs in it.startMs..it.endMs }
            ?: cues.minByOrNull { abs(it.startMs - adjustedMs) }?.takeIf { abs(it.startMs - adjustedMs) <= 1200L }

        if (active != null && active.text.isNotBlank()) {
            subtitleTextView.text = active.text
            subtitleTextView.visibility = View.VISIBLE
            subtitleTextView.bringToFront()
        } else {
            subtitleTextView.text = ""
            subtitleTextView.visibility = View.GONE
        }
    }

    private fun toast(msg: String) {
        Toast.makeText(this, msg, Toast.LENGTH_SHORT).show()
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (::panelContainer.isInitialized && panelContainer.visibility == View.VISIBLE) {
            closePanel()
        } else if (customView != null) {
            webView.webChromeClient?.onHideCustomView()
        } else if (::webView.isInitialized && webView.canGoBack()) {
            webView.goBack()
        } else {
            super.onBackPressed()
        }
    }
}
