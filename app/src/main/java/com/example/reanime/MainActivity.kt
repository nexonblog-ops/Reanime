package com.example.reanime

import android.app.AlertDialog
import android.content.Context
import android.content.pm.ActivityInfo
import android.content.res.Configuration
import android.graphics.Color
import android.graphics.Typeface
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
import kotlinx.coroutines.async
import kotlinx.coroutines.awaitAll
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import kotlinx.coroutines.suspendCancellableCoroutine
import kotlinx.coroutines.sync.Semaphore
import kotlinx.coroutines.sync.withPermit
import kotlinx.coroutines.withContext
import kotlinx.coroutines.withTimeoutOrNull
import org.json.JSONArray
import org.json.JSONObject
import java.io.ByteArrayInputStream
import java.io.InputStream
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.CopyOnWriteArrayList
import java.util.zip.ZipInputStream
import kotlin.coroutines.resume
import kotlin.math.abs
import kotlin.math.roundToInt

data class SubtitleCue(
    val startMs: Long,
    val endMs: Long,
    val text: String,
    val originalText: String = ""
)

private data class GeminiCallResult(
    val text: String?,
    val lastErrorSummary: String,
    val isQuotaExceeded: Boolean = false
)

private data class AnissiaAnimeItem(
    val animeNo: Int,
    val subject: String
)

private data class CapturedTrackInfo(
    val url: String,
    val langHint: String,
    val referer: String,
    val capturedAt: Long,
    val inlineContent: String? = null
)

private data class SavedSubtitleEntry(
    val id: String,
    val title: String,
    val episode: Int,
    val label: String,
    val savedAtMs: Long,
    val cues: List<SubtitleCue>,
    val syncSec: Double = 0.0,
    val pageKey: String = ""
)

class MainActivity : AppCompatActivity() {

    private val baseUrl = "https://reanime.cz/"
    private val maxSavedSubtitles = 10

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
    private lateinit var anissiaQueryInput: EditText
    private lateinit var anissiaEpInput: EditText
    private lateinit var savedSubtitlesBtn: Button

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
    private var fontSizeSp: Float = 16f
    private var portraitMarginPx: Int = 18
    private var landscapeMarginPx: Int = 36
    private var autoCloseSeconds: Int = 3
    private var autoCloseEnabled: Boolean = true

    @Volatile
    private var videoRectTopPx: Float = -1f

    @Volatile
    private var videoRectBottomPx: Float = -1f

    @Volatile
    private var videoRectLeftPx: Float = -1f

    @Volatile
    private var videoRectRightPx: Float = -1f

    @Volatile
    private var videoRectVisible: Boolean = true

    @Volatile
    private var lastVideoRectUpdateMs: Long = 0L

    private var cues: List<SubtitleCue> = emptyList()
    private val originalToKoreanMap = ConcurrentHashMap<String, String>()
    private val observedDomCaptions = CopyOnWriteArrayList<SubtitleCue>()
    private var currentTitle: String = ""
    private var lastTrackedTitleKey: String = ""
    private var currentPageKey: String = ""
    private var currentEpisodeNum: Int = 1
    private var translateJob: Job? = null
    private var isBusyWork: Boolean = false
    private var webTrackFetchCallback: ((String) -> Unit)? = null
    private var hideEmbeddedSubsEnabled: Boolean = false
    private var lastSuppressElapsedMs: Long = 0L

    @Volatile
    private var liveOriginalCueText: String = ""

    @Volatile
    private var lastLiveCueEventElapsedMs: Long = 0L

    private var fallbackWallStartMs: Long = -1L
    private var fallbackCueStartMs: Long = 0L

    private val capturedTracks = ConcurrentHashMap<String, CapturedTrackInfo>()

    @Volatile
    private var capturedVideoStreamUrl: String = ""

    @Volatile
    private var capturedVideoReferer: String = ""

    @Volatile
    private var iframeVideoTimeMs: Long = -1L

    @Volatile
    private var iframeVideoDurationMs: Long = -1L

    @Volatile
    private var iframeVideoPaused: Boolean = false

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
            mainHandler.postDelayed(this, 60L)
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

    private val enToKoTitles = mapOf(
        "reincarnated as a aristocrat" to "전생 귀족, 감정 스킬로 성공하다",
        "reincarnated aristocrat" to "전생 귀족, 감정 스킬로 성공하다",
        "appraisal skill" to "전생 귀족, 감정 스킬로 성공하다",
        "the angel next door spoils me rotten" to "옆집 천사",
        "hotel inhumans" to "호텔 인휴먼즈",
        "that time i got reincarnated as a slime" to "전생했더니 슬라임이었던 건에 대하여",
        "attack on titan" to "진격의 거인",
        "naruto" to "나루토",
        "one piece" to "원피스",
        "black clover" to "블랙클로버",
        "demon slayer" to "귀멸의 칼날",
        "jujutsu kaisen" to "주술회전",
        "frieren" to "장송의 프리렌",
        "chainsaw man" to "체인소 맨",
        "spy x family" to "스파이 패밀리",
        "solo leveling" to "나 혼자만 레벨업"
    )

    private val geminiModelCandidates = listOf(
        "gemini-3-flash-preview",
        "gemini-3.1-flash-lite-preview",
        "gemini-2.5-flash",
        "gemini-2.5-flash-lite"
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
            applySubtitlePositionInVideo(landscape)
        }
    }

    override fun onDestroy() {
        super.onDestroy()
        mainHandler.removeCallbacks(tickRunnable)
        mainHandler.removeCallbacks(autoCloseRunnable)
        translateJob?.cancel()
        if (::webView.isInitialized) {
            try {
                webView.destroy()
            } catch (_: Exception) {
            }
        }
    }

    private fun dp(value: Int): Int {
        val density = resources.displayMetrics.density.coerceAtLeast(1f)
        return (value * density).roundToInt()
    }

    private fun defaultPortraitSubtitleOffsetPx(): Int = dp(18)

    private fun currentVerticalMarginPx(landscapeOrFullscreen: Boolean): Int =
        if (landscapeOrFullscreen) landscapeMarginPx else portraitMarginPx

    private fun normalizePageKey(url: String?): String {
        if (url.isNullOrBlank()) return ""
        return try {
            val uri = Uri.parse(url)
            val host = uri.host?.lowercase().orEmpty()
            val path = uri.path.orEmpty().trimEnd('/').lowercase()
            val query = uri.query?.lowercase().orEmpty()
            if (host.isEmpty() && path.isEmpty()) "" else "$host$path${if (query.isNotEmpty()) "?$query" else ""}"
        } catch (_: Exception) {
            url.trim().lowercase()
        }
    }

    private fun loadSavedSettings() {
        syncOffsetSec = prefs.getFloat("sync_sec", 0f).toDouble()
        fontSizeSp = prefs.getFloat("font_sp", 16f)
        portraitMarginPx = prefs.getInt("pos_portrait_px_v4", defaultPortraitSubtitleOffsetPx())
        landscapeMarginPx = prefs.getInt("pos_landscape_px_v4", dp(36))
        autoCloseSeconds = prefs.getInt("auto_close_sec", 3).coerceIn(3, 10)
        autoCloseEnabled = prefs.getBoolean("auto_close_enabled", true)
    }

    private fun saveSettings() {
        prefs.edit()
            .putFloat("sync_sec", syncOffsetSec.toFloat())
            .putFloat("font_sp", fontSizeSp)
            .putInt("pos_portrait_px_v4", portraitMarginPx)
            .putInt("pos_landscape_px_v4", landscapeMarginPx)
            .putInt("auto_close_sec", autoCloseSeconds)
            .putBoolean("auto_close_enabled", autoCloseEnabled)
            .apply()
    }

    private fun loadSavedSubtitleEntries(): MutableList<SavedSubtitleEntry> {
        val raw = prefs.getString("saved_subtitles_v1", null).orEmpty()
        if (raw.isBlank()) return mutableListOf()
        return try {
            val arr = JSONArray(raw)
            val list = mutableListOf<SavedSubtitleEntry>()
            for (i in 0 until arr.length()) {
                val obj = arr.getJSONObject(i)
                val cuesArr = obj.optJSONArray("cues") ?: JSONArray()
                val parsedCues = mutableListOf<SubtitleCue>()
                for (j in 0 until cuesArr.length()) {
                    val cObj = cuesArr.getJSONObject(j)
                    val sMs = cObj.optLong("s", 0L)
                    val eMs = cObj.optLong("e", 0L)
                    val txt = cObj.optString("t", "")
                    val orig = cObj.optString("o", "")
                    if (eMs > sMs && txt.isNotBlank()) {
                        parsedCues.add(SubtitleCue(sMs, eMs, txt, orig))
                    }
                }
                if (parsedCues.isNotEmpty()) {
                    list.add(
                        SavedSubtitleEntry(
                            id = obj.optString("id", ""),
                            title = obj.optString("title", "제목 미상"),
                            episode = obj.optInt("ep", 1),
                            label = obj.optString("label", "저장자막"),
                            savedAtMs = obj.optLong("ts", 0L),
                            cues = parsedCues,
                            syncSec = obj.optDouble("sync", 0.0),
                            pageKey = obj.optString("pageKey", "")
                        )
                    )
                }
            }
            list
        } catch (_: Exception) {
            mutableListOf()
        }
    }

    private fun persistSavedSubtitleEntries(entries: List<SavedSubtitleEntry>) {
        val trimmed = if (entries.size > maxSavedSubtitles) {
            entries.takeLast(maxSavedSubtitles)
        } else {
            entries
        }
        val arr = JSONArray()
        for (entry in trimmed) {
            val cuesArr = JSONArray()
            for (cue in entry.cues) {
                if (cue.endMs > cue.startMs && cue.text.isNotBlank()) {
                    cuesArr.put(
                        JSONObject().apply {
                            put("s", cue.startMs)
                            put("e", cue.endMs)
                            put("t", cue.text)
                            put("o", cue.originalText)
                        }
                    )
                }
            }
            if (cuesArr.length() > 0) {
                arr.put(
                    JSONObject().apply {
                        put("id", entry.id)
                        put("title", entry.title)
                        put("ep", entry.episode)
                        put("label", entry.label)
                        put("ts", entry.savedAtMs)
                        put("cues", cuesArr)
                        put("sync", entry.syncSec)
                        put("pageKey", entry.pageKey)
                    }
                )
            }
        }
        prefs.edit().putString("saved_subtitles_v1", arr.toString()).apply()
        updateSavedSubtitlesButtonText()
    }

    private fun saveSubtitleToHistory(subtitleCues: List<SubtitleCue>, label: String) {
        val valid = subtitleCues.filter { it.endMs > it.startMs && it.text.isNotBlank() }
        if (valid.isEmpty()) return

        val titleForSave = currentTitle.ifBlank {
            anissiaQueryInput.text?.toString()?.trim().orEmpty().ifBlank { "작품 미상" }
        }
        val epForSave = currentEpisodeNum.coerceAtLeast(1)
        val pageKeyForSave = currentPageKey.ifBlank { normalizePageKey(webView.url) }
        val entryKey = "${titleForSave.lowercase()}__ep$epForSave"

        val currentList = loadSavedSubtitleEntries()
        currentList.removeAll { it.id == entryKey }
        currentList.add(
            SavedSubtitleEntry(
                id = entryKey,
                title = titleForSave,
                episode = epForSave,
                label = label,
                savedAtMs = System.currentTimeMillis(),
                cues = valid,
                syncSec = syncOffsetSec,
                pageKey = pageKeyForSave
            )
        )
        while (currentList.size > maxSavedSubtitles) {
            currentList.removeAt(0)
        }
        persistSavedSubtitleEntries(currentList)
    }

    private fun updateSavedSubtitlesButtonText() {
        if (!::savedSubtitlesBtn.isInitialized) return
        val count = loadSavedSubtitleEntries().size
        savedSubtitlesBtn.text = "저장자막($count/$maxSavedSubtitles)"
    }

    private fun showSavedSubtitlesDialog() {
        val entries = loadSavedSubtitleEntries()
        if (entries.isEmpty()) {
            toast("저장된 자막이 없습니다. (최대 ${maxSavedSubtitles}개 자동 저장)")
            return
        }
        val displayList = entries.asReversed()
        val labels = displayList.map { item ->
            "${item.title} ${item.episode}화 (${item.cues.size}줄 · ${item.label})"
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("저장된 자막 (${entries.size}/${maxSavedSubtitles}개 · 11번째부터 첫 자막 삭제)")
            .setItems(labels) { _, which ->
                val chosen = displayList[which]
                currentTitle = chosen.title
                currentEpisodeNum = chosen.episode
                syncOffsetSec = chosen.syncSec
                saveSettings()
                activateKoreanSubtitleOverlay(
                    loadedCues = chosen.cues,
                    labelPrefix = "저장자막: ${chosen.title} ${chosen.episode}화",
                    hideEmbeddedAfterApply = true,
                    recordInHistory = false
                )
                toast("저장된 자막 불러옴 (${chosen.cues.size}줄, 싱크 ${String.format("%+.1fs", syncOffsetSec)})")
                resetAutoCloseTimer()
            }
            .setNeutralButton("전체 삭제") { _, _ ->
                prefs.edit().remove("saved_subtitles_v1").apply()
                updateSavedSubtitlesButtonText()
                toast("저장된 자막을 모두 지웠습니다.")
                resetAutoCloseTimer()
            }
            .setNegativeButton("닫기") { _, _ -> resetAutoCloseTimer() }
            .setOnCancelListener { resetAutoCloseTimer() }
            .show()
    }

    private fun containsArabicScript(text: String): Boolean {
        return text.any { ch ->
            ch.code in 0x0600..0x06FF ||
                ch.code in 0x0750..0x077F ||
                ch.code in 0x08A0..0x08FF ||
                ch.code in 0xFB50..0xFDFF ||
                ch.code in 0xFE70..0xFEFF
        }
    }

    private fun stripArabicScript(text: String): String {
        return text.replace(
            Regex("""[\u0600-\u06FF\u0750-\u077F\u08A0-\u08FF\uFB50-\uFDFF\uFE70-\uFEFF]+"""),
            " "
        ).replace(Regex("""[ \t]+"""), " ").trim()
    }

    private fun isNoiseCaptionLine(text: String): Boolean {
        val lower = text.lowercase().trim()
        if (lower.length < 2 || lower.length > 220) return true
        val blocked = listOf(
            "preparing subtitles",
            "parsing...",
            "hd-1",
            "hd-2",
            "episode ",
            "cdromance",
            "undine it was",
            "watch free",
            "subtitles",
            "captions"
        )
        return blocked.any { lower.contains(it) }
    }

    private fun normalizeHonorificsInKorean(text: String): String {
        if (text.isBlank()) return text
        var out = text
        out = out.replace(Regex("""\b([A-Za-z]+)-(san)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]}상"
        }
        out = out.replace(Regex("""\b([A-Za-z]+)-(kun)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]}군"
        }
        out = out.replace(Regex("""\b([A-Za-z]+)-(chan)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]}짱"
        }
        out = out.replace(Regex("""\b([A-Za-z]+)-(sama)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]}님"
        }
        out = out.replace(Regex("""\b([A-Za-z]+)-(sensei)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]} 선생"
        }
        out = out.replace(Regex("""\b([A-Za-z]+)-(senpai)\b""", RegexOption.IGNORE_CASE)) { m ->
            "${m.groupValues[1]} 선배"
        }
        out = out.replace(Regex("""([가-힣]+)-(상|군|짱|님)\b""")) { m ->
            "${m.groupValues[1]}${m.groupValues[2]}"
        }
        return out
    }

    private fun resetFallbackClock(startCueMs: Long) {
        fallbackCueStartMs = startCueMs.coerceAtLeast(0L)
        fallbackWallStartMs = SystemClock.elapsedRealtime()
    }

    private fun clearSubtitlesForNewAnime(newTitle: String) {
        translateJob?.cancel()
        isBusyWork = false
        cues = emptyList()
        originalToKoreanMap.clear()
        observedDomCaptions.clear()
        liveOriginalCueText = ""
        lastLiveCueEventElapsedMs = 0L
        hideEmbeddedSubsEnabled = false
        capturedVideoStreamUrl = ""
        capturedVideoReferer = ""
        iframeVideoTimeMs = -1L
        iframeVideoDurationMs = -1L
        iframeVideoPaused = false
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
        if (::anissiaQueryInput.isInitialized && newTitle.isNotBlank()) {
            anissiaQueryInput.setText(cleanEnglishAnimeTitle(newTitle))
        }
        refreshStatusLabel()
    }

    private fun onWebNavigationChanged(url: String?) {
        val nextKey = normalizePageKey(url)
        val urlEp = extractEpisodeFromUrl(url)
        if (urlEp != null && urlEp > 0) {
            currentEpisodeNum = urlEp
            if (::anissiaEpInput.isInitialized) {
                anissiaEpInput.setText(currentEpisodeNum.toString())
            }
        }
        val guessedTitle = guessTitleFromUrl(url)
        if (!guessedTitle.isNullOrBlank()) {
            currentTitle = guessedTitle
            lastTrackedTitleKey = guessedTitle.lowercase()
            if (::anissiaQueryInput.isInitialized) {
                anissiaQueryInput.setText(cleanEnglishAnimeTitle(guessedTitle))
            }
        }

        if (nextKey != currentPageKey) {
            currentPageKey = nextKey
            clearSubtitlesForNewAnime(guessedTitle.orEmpty())

            val matched = if (nextKey.isNotBlank()) {
                loadSavedSubtitleEntries().asReversed().firstOrNull { entry ->
                    entry.pageKey.isNotBlank() && entry.pageKey == nextKey
                }
            } else {
                null
            }
            if (matched != null) {
                currentTitle = matched.title
                currentEpisodeNum = matched.episode
                syncOffsetSec = matched.syncSec
                saveSettings()
                activateKoreanSubtitleOverlay(
                    loadedCues = matched.cues,
                    labelPrefix = "저장자막: ${matched.title} ${matched.episode}화",
                    hideEmbeddedAfterApply = true,
                    recordInHistory = false
                )
            }
        }
    }

    private fun syncSearchBoxWithCurrentAnime(forceReplace: Boolean) {
        val cleaned = cleanEnglishAnimeTitle(currentTitle)
        if (cleaned.isNotBlank() && (forceReplace || anissiaQueryInput.text.isNullOrBlank())) {
            anissiaQueryInput.setText(cleaned)
        }
        if (currentEpisodeNum > 0) {
            anissiaEpInput.setText(currentEpisodeNum.toString())
        }
    }

    private fun openPanel() {
        extractAnimeMetaFromPage(webView) {
            syncSearchBoxWithCurrentAnime(forceReplace = false)
        }
        syncSearchBoxWithCurrentAnime(forceReplace = false)
        updateSavedSubtitlesButtonText()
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

    private fun sanitizeSubtitleText(raw: String): String {
        val noArabic = stripArabicScript(raw)
        val honorificFixed = normalizeHonorificsInKorean(noArabic)
        val cleaned = honorificFixed
            .replace(Regex("""<[^>]+>"""), "")
            .replace(Regex("""\{[^}]*\}"""), "")
            .replace(Regex("""\*[^*\n]+\*"""), "")
            .replace(Regex("""https?://\S+|\b[a-z0-9.-]+\.(?:ai|com|net|org|tv|gg|to|cc|me)\b""", RegexOption.IGNORE_CASE), "")
            .replace(Regex("""[ \t]+"""), " ")
            .replace(Regex("""\n[ \t]+"""), "\n")
            .replace(Regex("""[ \t]+\n"""), "\n")
            .trim()

        if (cleaned.isEmpty()) return ""
        val hasHangul = cleaned.any { ch ->
            ch.code in 0xAC00..0xD7A3 || ch.code in 0x3131..0x318E
        }
        return if (hasHangul) cleaned else cleaned
    }

    private fun containsKoreanText(text: String): Boolean =
        text.any { it.code in 0xAC00..0xD7A3 || it.code in 0x3131..0x318E }

    private fun isUnrelatedOrPromoLine(text: String, currentAnimeTitle: String): Boolean {
        val titleLower = currentAnimeTitle.lowercase()
        if (titleLower.isBlank()) return false
        val promoMarkers = listOf("다음화 예고", "광고", "후원", "사이트 주소", "구독과 좋아요")
        return promoMarkers.any { text.contains(it) }
    }

    private fun isValidSubtitleList(loadedCues: List<SubtitleCue>): Boolean {
        if (loadedCues.isEmpty()) return false
        return loadedCues.any { it.endMs > it.startMs && it.text.isNotBlank() }
    }

    private fun applyTranslatedCuesImmediate(
        loadedCues: List<SubtitleCue>,
        labelPrefix: String,
        hideEmbeddedAfterApply: Boolean,
        isFinal: Boolean,
        recordInHistory: Boolean = isFinal
    ) {
        val cleaned = loadedCues
            .map { cue ->
                val text = sanitizeSubtitleText(cue.text)
                if (text.isNotEmpty() && isUnrelatedOrPromoLine(text, currentTitle)) {
                    cue.copy(text = "")
                } else {
                    cue.copy(text = text)
                }
            }
            .filter { it.endMs > it.startMs }
            .sortedBy { it.startMs }

        if (cleaned.none { it.text.isNotBlank() }) return

        liveOriginalCueText = ""
        lastLiveCueEventElapsedMs = 0L
        originalToKoreanMap.clear()

        cues = cleaned
        if (fallbackWallStartMs < 0L) {
            val startCandidate = if (iframeVideoTimeMs >= 0L) {
                iframeVideoTimeMs
            } else {
                cleaned.first { it.text.isNotBlank() }.startMs
            }
            resetFallbackClock(startCandidate)
        }

        hideEmbeddedSubsEnabled = hideEmbeddedAfterApply || cues.isNotEmpty()
        if (hideEmbeddedSubsEnabled) {
            suppressEmbeddedSubtitlesInWebView()
        }

        if (isFinal && recordInHistory) {
            saveSubtitleToHistory(cleaned, labelPrefix)
        }

        mainHandler.post {
            val landscapeNow = isFullscreenMode ||
                resources.configuration.orientation == Configuration.ORIENTATION_LANDSCAPE
            if (::subtitleTextView.isInitialized) {
                subtitleTextView.textSize = fontSizeSp
            }
            applySubtitlePositionInVideo(landscapeNow)
            if (isFinal) {
                refreshStatusLabel()
                val validCount = cues.count { it.text.isNotBlank() }
                statusTextView.text = "$labelPrefix (${validCount}줄) | 싱크 ${String.format("%+.1fs", syncOffsetSec)}"
            }
            updateSubtitleAtCurrentTime()
        }
    }

    private fun activateKoreanSubtitleOverlay(
        loadedCues: List<SubtitleCue>,
        labelPrefix: String,
        hideEmbeddedAfterApply: Boolean = true,
        recordInHistory: Boolean = true
    ) {
        applyTranslatedCuesImmediate(
            loadedCues = loadedCues,
            labelPrefix = labelPrefix,
            hideEmbeddedAfterApply = hideEmbeddedAfterApply,
            isFinal = true,
            recordInHistory = recordInHistory
        )
    }

    private fun switchToDirectSyncedPlayerIfAvailable() {
        val streamUrl = capturedVideoStreamUrl
        if (streamUrl.isBlank()) {
            toast("직접 스트림(.m3u8/.mp4)이 아직 감지되지 않았습니다. 영상을 먼저 재생해 주세요.")
            return
        }
        if (cues.isEmpty()) {
            toast("먼저 AI번역 또는 자막 파일을 적용해 주세요.")
            return
        }

        val vttBuilder = StringBuilder("WEBVTT\n\n")
        cues.forEachIndexed { idx, cue ->
            val adjStart = (cue.startMs + (syncOffsetSec * 1000.0).toLong()).coerceAtLeast(0L)
            val adjEnd = (cue.endMs + (syncOffsetSec * 1000.0).toLong()).coerceAtLeast(adjStart + 400L)
            vttBuilder.append("${idx + 1}\n")
            vttBuilder.append("${formatVttTimestamp(adjStart)} --> ${formatVttTimestamp(adjEnd)}\n")
            vttBuilder.append("${cue.text}\n\n")
        }

        val safeStream = JSONObject.quote(streamUrl)
        val safeVtt = JSONObject.quote(vttBuilder.toString())
        val startSec = if (iframeVideoTimeMs > 0L) iframeVideoTimeMs / 1000.0 else 0.0

        val html = """
            <!DOCTYPE html>
            <html>
            <head>
            <meta name="viewport" content="width=device-width, initial-scale=1.0, user-scalable=no">
            <style>
                html, body { margin:0; padding:0; width:100%; height:100%; background:#000; overflow:hidden; }
                video { width:100%; height:100%; object-fit:contain; background:#000; }
                video::cue {
                    background: transparent;
                    color: #ffffff;
                    font-weight: bold;
                    text-shadow: -2px -2px 4px #000, 2px -2px 4px #000, -2px 2px 4px #000, 2px 2px 4px #000;
                }
            </style>
            <script src="https://cdn.jsdelivr.net/npm/hls.js@latest"></script>
            </head>
            <body>
            <video id="directPlayer" controls autoplay playsinline></video>
            <script>
                const streamUrl = $safeStream;
                const vttText = $safeVtt;
                const video = document.getElementById('directPlayer');

                const vttBlob = new Blob([vttText], { type: 'text/vtt' });
                const vttUrl = URL.createObjectURL(vttBlob);
                const track = document.createElement('track');
                track.kind = 'subtitles';
                track.label = '한국어';
                track.srclang = 'ko';
                track.src = vttUrl;
                track.default = true;
                video.appendChild(track);

                function attachAndPlay() {
                    if (streamUrl.includes('.m3u8') && window.Hls && Hls.isSupported()) {
                        const hls = new Hls();
                        hls.loadSource(streamUrl);
                        hls.attachMedia(video);
                        hls.on(Hls.Events.MANIFEST_PARSED, function() {
                            if ($startSec > 0) video.currentTime = $startSec;
                            video.play().catch(()=>{});
                        });
                    } else {
                        video.src = streamUrl;
                        video.addEventListener('loadedmetadata', () => {
                            if ($startSec > 0) video.currentTime = $startSec;
                            video.play().catch(()=>{});
                        });
                    }
                }
                attachAndPlay();

                setInterval(() => {
                    if (window.ReAnimeBridge) {
                        window.ReAnimeBridge.onVideoTime(
                            Math.round((video.currentTime || 0) * 1000),
                            Math.round((video.duration || 0) * 1000),
                            !!video.paused
                        );
                    }
                }, 120);
            </script>
            </body>
            </html>
        """.trimIndent()

        subtitleTextView.visibility = View.GONE
        cues = emptyList()
        webView.loadDataWithBaseURL("https://reanime.cz/", html, "text/html", "UTF-8", null)
        toast("직접 플레이어 + 한국어 트랙 내장 싱크 고정 완료!")
    }

    private fun formatVttTimestamp(ms: Long): String {
        val h = ms / 3_600_000L
        val m = (ms % 3_600_000L) / 60_000L
        val s = (ms % 60_000L) / 1_000L
        val milli = ms % 1_000L
        return String.format("%02d:%02d:%02d.%03d", h, m, s, milli)
    }

    private fun suppressEmbeddedSubtitlesInWebView() {
        if (!::webView.isInitialized) return
        val js = """
            (function() {
                function hideInDoc(doc) {
                    if (!doc) return;
                    doc.querySelectorAll('video').forEach(v => {
                        if (v.textTracks) {
                            for (let i = 0; i < v.textTracks.length; i++) {
                                const tr = v.textTracks[i];
                                if (tr.label !== '한국어') {
                                    tr.mode = 'disabled';
                                }
                            }
                        }
                    });
                    if (!doc.getElementById('reanime-hide-sub-style')) {
                        const st = doc.createElement('style');
                        st.id = 'reanime-hide-sub-style';
                        st.textContent = `
                            ::cue, ::cue-region, video::cue {
                                display: none !important;
                                opacity: 0 !important;
                                color: transparent !important;
                                background: transparent !important;
                                text-shadow: none !important;
                                visibility: hidden !important;
                            }
                            .jw-captions, .jw-text-track-cue, .jw-text-track-container,
                            .vjs-text-track-display, .vjs-text-track-cue,
                            .plyr__captions, .plyr__caption,
                            .art-subtitle, .art-video-player .art-subtitle,
                            [class*="subtitle" i]:not([class*="reanime" i]),
                            [class*="caption" i]:not([class*="reanime" i]) {
                                display: none !important;
                                opacity: 0 !important;
                                visibility: hidden !important;
                                pointer-events: none !important;
                            }
                        `;
                        (doc.head || doc.documentElement)?.appendChild(st);
                    }
                    doc.querySelectorAll('iframe').forEach(f => {
                        try { hideInDoc(f.contentDocument); } catch (e) {}
                    });
                }
                hideInDoc(document);
            })();
        """.trimIndent()
        webView.evaluateJavascript(js, null)
    }

    private fun buildUi() {
        rootLayout = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
        }

        webView = WebView(this).apply {
            setOnTouchListener { _, event ->
                if (event.action == MotionEvent.ACTION_DOWN) {
                    evaluateJavascript("window.__reanimeScanDoc && window.__reanimeScanDoc();", null)
                    if (cues.isNotEmpty()) {
                        val nowElapsed = SystemClock.elapsedRealtime()
                        val hasFresh = iframeVideoTimeMs >= 0L && (nowElapsed - lastVideoTimeUpdateElapsedMs) <= 10000L
                        if (!hasFresh && fallbackWallStartMs >= 0L) {
                            val currentSim = fallbackCueStartMs + (nowElapsed - fallbackWallStartMs).coerceAtLeast(0L)
                            resetFallbackClock(currentSim)
                        }
                    }
                }
                false
            }
            setOnScrollChangeListener { _, _, _, _, _ ->
                evaluateJavascript("window.__reanimeScanDoc && window.__reanimeScanDoc();", null)
                val landscapeNow = isFullscreenMode ||
                    resources.configuration.orientation == Configuration.ORIENTATION_LANDSCAPE
                applySubtitlePositionInVideo(landscapeNow)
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
            setBackgroundColor(Color.TRANSPARENT)
            setShadowLayer(10f, 0f, 0f, Color.BLACK)
            setPadding(dp(8), 0, dp(8), 0)
            gravity = Gravity.CENTER
            textSize = fontSizeSp
            typeface = Typeface.DEFAULT_BOLD
            elevation = 999f
            visibility = View.GONE
        }
        val subParams = FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT,
            ViewGroup.LayoutParams.WRAP_CONTENT,
            Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
        ).apply {
            bottomMargin = dp(48)
            leftMargin = dp(10)
            rightMargin = dp(10)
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
            text = "대기 중 (reanime.cz)"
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
        tab1Btn = tabButton("1. 자막/검색") { selectPage(1) }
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
        row1.addView(weightedBtn("애니시아 자동자막") {
            resetAutoCloseTimer()
            extractAnimeMetaFromPage(webView) {
                val ep = anissiaEpInput.text.toString().trim().toIntOrNull() ?: currentEpisodeNum
                val q = anissiaQueryInput.text.toString().trim().ifBlank { null }
                fetchSubtitleFromAnissia(q, ep, forceSelectionDialog = true)
            }
        })
        savedSubtitlesBtn = weightedBtn("저장자막(0/$maxSavedSubtitles)") {
            resetAutoCloseTimer()
            showSavedSubtitlesDialog()
        }
        updateSavedSubtitlesButtonText()
        row1.addView(savedSubtitlesBtn)
        page1Layout.addView(row1)

        val row2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row2.addView(weightedBtn("AI번역") {
            resetAutoCloseTimer()
            startVideoTrackTranslation()
        })
        row2.addView(weightedBtn("싱크고정 플레이어") {
            resetAutoCloseTimer()
            switchToDirectSyncedPlayerIfAvailable()
        })
        row2.addView(weightedBtn("자막 끄기") {
            resetAutoCloseTimer()
            translateJob?.cancel()
            isBusyWork = false
            cues = emptyList()
            originalToKoreanMap.clear()
            liveOriginalCueText = ""
            hideEmbeddedSubsEnabled = false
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
            text = "애니시아 직접 검색 (사전/무료변환 우선, 미검색 시 AI보완)"
            setTextColor(Color.parseColor("#93C5FD"))
            textSize = 10f
        }
        manualSearchBox.addView(manualLabel)

        val manualInputRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(0, dp(2), 0, 0)
        }
        anissiaQueryInput = EditText(this).apply {
            hint = "작품 제목 입력"
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 11f
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1.5f).apply {
                marginEnd = dp(4)
            }
        }
        anissiaEpInput = EditText(this).apply {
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
        val anissiaSearchBtn = Button(this).apply {
            text = "검색"
            textSize = 11f
            minimumWidth = 0
            minimumHeight = 0
            setPadding(dp(10), dp(6), dp(10), dp(6))
            setOnClickListener {
                resetAutoCloseTimer()
                val q = anissiaQueryInput.text.toString().trim()
                val ep = anissiaEpInput.text.toString().trim().toIntOrNull() ?: currentEpisodeNum
                if (q.isBlank()) {
                    toast("검색할 애니메이션 제목을 입력해 주세요.")
                } else {
                    fetchSubtitleFromAnissia(q, ep, forceSelectionDialog = true)
                }
            }
        }
        manualInputRow.addView(anissiaQueryInput)
        manualInputRow.addView(anissiaEpInput)
        manualInputRow.addView(anissiaSearchBtn)
        manualSearchBox.addView(manualInputRow)
        page1Layout.addView(manualSearchBox)

        page2Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
        }
        page2Layout.addView(resettableLabel("미세 싱크 보정 (눌러서 0.0s 초기화)") {
            syncOffsetSec = 0.0
            saveSettings()
            refreshStatusLabel()
            toast("싱크가 0.0s로 초기화되었습니다.")
        })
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
            fontSizeSp = 16f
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
        posLine.addView(resettableWeightLabel("영상 내 자막 위치(초기화)") {
            if (isFullscreenMode) {
                landscapeMarginPx = dp(36)
            } else {
                portraitMarginPx = defaultPortraitSubtitleOffsetPx()
            }
            applySubtitlePositionInVideo(isFullscreenMode)
            saveSettings()
            refreshStatusLabel()
            toast("영상 내 자막 위치가 초기화되었습니다.")
        })
        posLine.addView(weightedMiniBtn("위치(▲)") {
            if (isFullscreenMode) {
                landscapeMarginPx = (landscapeMarginPx + 10).coerceAtMost(320)
            } else {
                portraitMarginPx = (portraitMarginPx + 10).coerceAtMost(260)
            }
            applySubtitlePositionInVideo(isFullscreenMode)
            saveSettings()
            refreshStatusLabel()
        })
        posLine.addView(weightedMiniBtn("위치(▼)") {
            if (isFullscreenMode) {
                landscapeMarginPx = (landscapeMarginPx - 10).coerceAtLeast(4)
            } else {
                portraitMarginPx = (portraitMarginPx - 10).coerceAtLeast(4)
            }
            applySubtitlePositionInVideo(isFullscreenMode)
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
            textSize = 12f
        }
        val saveApiBtn = Button(this).apply {
            text = "API 키 저장"
            setOnClickListener {
                resetAutoCloseTimer()
                val cleanedKey = apiKeyInput.text.toString().trim()
                apiKeyInput.setText(cleanedKey)
                prefs.edit().putString("gemini_api_key", cleanedKey).apply()
                toast("Gemini API 키가 저장되었습니다.")
            }
        }
        page3Layout.addView(apiKeyInput)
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
        applySubtitlePositionInVideo(false)
        refreshStatusLabel()
    }

    private fun applyToggleButtonStyle(fullscreen: Boolean) {
        isFullscreenMode = fullscreen
        applySubtitlePositionInVideo(fullscreen)
        if (fullscreen) {
            toggleBtn.textSize = 14f
            toggleBtn.setBackgroundColor(Color.parseColor("#66000000"))
            toggleBtn.setTextColor(Color.WHITE)
            toggleBtn.elevation = 0f
            toggleBtn.stateListAnimator = null
            toggleBtn.layoutParams = FrameLayout.LayoutParams(
                dp(36),
                dp(36),
                Gravity.BOTTOM or Gravity.END
            ).apply {
                bottomMargin = dp(64)
                rightMargin = dp(14)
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
        textSize = 10.5f
        minimumWidth = 0
        setPadding(dp(4), dp(6), dp(4), dp(6))
        layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f).apply {
            marginEnd = dp(3)
        }
        setOnClickListener { onClick() }
    }

    private fun resettableLabel(title: String, onReset: () -> Unit): TextView = TextView(this).apply {
        text = title
        setTextColor(Color.parseColor("#93C5FD"))
        textSize = 11f
        setPadding(0, dp(2), 0, dp(2))
        setOnClickListener {
            resetAutoCloseTimer()
            onReset()
        }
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

    private fun applySubtitlePositionInVideo(landscapeOrFullscreen: Boolean) {
        if (!::subtitleTextView.isInitialized || !::rootLayout.isInitialized) return
        val params = subtitleTextView.layoutParams as FrameLayout.LayoutParams
        val rootW = rootLayout.width.coerceAtLeast(resources.displayMetrics.widthPixels)
        val rootH = rootLayout.height.coerceAtLeast(resources.displayMetrics.heightPixels)

        val nowElapsed = SystemClock.elapsedRealtime()
        val hasValidVideoRect = !landscapeOrFullscreen &&
            customView == null &&
            videoRectBottomPx > videoRectTopPx + dp(80) &&
            videoRectBottomPx <= rootH + dp(24) &&
            (nowElapsed - lastVideoRectUpdateMs) <= 4000L

        val userOffset = currentVerticalMarginPx(landscapeOrFullscreen)
            .coerceIn(dp(4), dp(220))

        videoRectVisible = true
        params.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
        params.topMargin = 0

        if (landscapeOrFullscreen || customView != null) {
            params.bottomMargin = userOffset.coerceAtMost((rootH * 0.4f).roundToInt())
            params.leftMargin = dp(14)
            params.rightMargin = dp(14)
        } else if (hasValidVideoRect) {
            val clampedVideoBottom = videoRectBottomPx.coerceIn(dp(120).toFloat(), rootH.toFloat())
            val insideVideoBottomOffset = dp(10) + userOffset
            val targetBottomMargin = ((rootH - clampedVideoBottom) + insideVideoBottomOffset)
                .roundToInt()
                .coerceIn(dp(12), (rootH - dp(80)).coerceAtLeast(dp(24)))
            params.bottomMargin = targetBottomMargin
            params.leftMargin = dp(12)
            params.rightMargin = dp(12)
        } else {
            val estimatedVideoBottom = (rootW * 9f / 16f).coerceIn(dp(190).toFloat(), (rootH * 0.36f))
            val fallbackBottomMargin = ((rootH - estimatedVideoBottom) + dp(10) + userOffset)
                .roundToInt()
                .coerceIn(dp(16), (rootH - dp(80)).coerceAtLeast(dp(24)))
            params.bottomMargin = fallbackBottomMargin
            params.leftMargin = dp(12)
            params.rightMargin = dp(12)
        }
        subtitleTextView.layoutParams = params
    }

    private fun refreshStatusLabel() {
        if (!::statusTextView.isInitialized) return
        val activePx = currentVerticalMarginPx(isFullscreenMode)
        statusTextView.text =
            "싱크 ${String.format("%+.1fs", syncOffsetSec)} | ${fontSizeSp.toInt()}sp | 하단+${activePx}px | 자막 ${cues.size}줄"
    }

    private fun detectTrackLanguageHint(urlOrLabel: String): String {
        val lower = urlOrLabel.lowercase()
        return when {
            Regex("""(?:^|[^a-z])(en|eng|english)(?:[^a-z]|$)""").containsMatchIn(lower) -> "en"
            Regex("""(?:^|[^a-z])(ja|jp|jpn|japanese)(?:[^a-z]|$)""").containsMatchIn(lower) -> "ja"
            Regex("""(?:^|[^a-z])(zh|chi|zho|chs|cht|chinese)(?:[^a-z]|$)""").containsMatchIn(lower) -> "zh"
            else -> "unknown"
        }
    }

    private fun isAllowedTargetTrackLang(langHint: String): Boolean =
        langHint == "en" || langHint == "ja" || langHint == "zh" || langHint == "unknown"

    private fun trackLangPriority(langHint: String): Int = when (langHint) {
        "en" -> 100
        "ja" -> 70
        "zh" -> 60
        "unknown" -> 30
        else -> -1
    }

    private fun trackUrlScore(track: CapturedTrackInfo): Int {
        if (!track.inlineContent.isNullOrBlank()) return 120
        val lower = track.url.lowercase()
        return when {
            lower.startsWith("blob:") -> 95
            lower.contains(".vtt") || lower.contains(".srt") || lower.contains(".ass") || lower.contains(".smi") -> 75
            lower.contains("subtitle") || lower.contains("caption") -> 40
            else -> 0
        }
    }

    private fun recordLiveDomCaptionIfNeeded(rawText: String, timeMs: Long) {
        val strippedArabic = stripArabicScript(rawText)
        val cleaned = strippedArabic
            .replace(Regex("""<[^>]+>"""), "")
            .replace(Regex("""\s+"""), " ")
            .trim()
        if (isNoiseCaptionLine(cleaned)) return

        val effectiveStart = if (timeMs >= 0L) {
            timeMs
        } else {
            observedDomCaptions.lastOrNull()?.endMs ?: 0L
        }
        val last = observedDomCaptions.lastOrNull()
        if (last != null && last.text.equals(cleaned, ignoreCase = true)) {
            val updatedEnd = (effectiveStart + 2200L).coerceAtLeast(last.endMs)
            observedDomCaptions[observedDomCaptions.lastIndex] = last.copy(endMs = updatedEnd)
            return
        }
        val safeStart = if (last != null && effectiveStart < last.endMs) last.endMs else effectiveStart
        val safeEnd = safeStart + 2600L
        observedDomCaptions.add(SubtitleCue(safeStart, safeEnd, cleaned, cleaned))
        if (observedDomCaptions.size > 1500) {
            observedDomCaptions.removeAt(0)
        }
    }

    inner class PlayerBridge {
        @JavascriptInterface
        fun onVideoRect(leftPx: Float, topPx: Float, rightPx: Float, bottomPx: Float) {
            if (rightPx > leftPx + 40f && bottomPx > topPx + 40f) {
                videoRectLeftPx = leftPx
                videoRectTopPx = topPx
                videoRectRightPx = rightPx
                videoRectBottomPx = bottomPx
                lastVideoRectUpdateMs = SystemClock.elapsedRealtime()
            }
        }

        @JavascriptInterface
        fun onVideoTime(ms: Long, durationMs: Long, paused: Boolean) {
            iframeVideoPaused = paused
            if (durationMs > 10_000L) {
                iframeVideoDurationMs = durationMs
            }
            if (ms >= 0L) {
                val prev = iframeVideoTimeMs
                iframeVideoTimeMs = ms
                lastVideoTimeUpdateElapsedMs = SystemClock.elapsedRealtime()
                if (prev < 0L || abs(ms - prev) > 800L) {
                    resetFallbackClock(ms)
                }
            }
        }

        @JavascriptInterface
        fun onLiveOriginalSubtitle(rawText: String) {
            val trimmed = stripArabicScript(rawText).trim()
            if (!isNoiseCaptionLine(trimmed)) {
                liveOriginalCueText = trimmed
                lastLiveCueEventElapsedMs = SystemClock.elapsedRealtime()
                recordLiveDomCaptionIfNeeded(trimmed, iframeVideoTimeMs)
            }
        }

        @JavascriptInterface
        fun onSubtitleTrackFound(url: String, langLabel: String) {
            if (url.startsWith("http") || url.startsWith("blob:")) {
                val hint = detectTrackLanguageHint("$langLabel $url")
                if (isAllowedTargetTrackLang(hint)) {
                    capturedTracks[url] = CapturedTrackInfo(
                        url = url,
                        langHint = hint,
                        referer = "",
                        capturedAt = System.currentTimeMillis()
                    )
                }
            }
        }

        @JavascriptInterface
        fun onBlobSubtitleCaptured(blobUrl: String, content: String, langLabel: String) {
            val trimmed = content.trim()
            if (trimmed.length < 15) return
            val key = if (blobUrl.isNotBlank()) blobUrl else "blob://inline_${System.currentTimeMillis()}"
            val hint = detectTrackLanguageHint("$langLabel $blobUrl ${trimmed.take(200)}")
            if (isAllowedTargetTrackLang(hint)) {
                capturedTracks[key] = CapturedTrackInfo(
                    url = key,
                    langHint = hint,
                    referer = "",
                    capturedAt = System.currentTimeMillis(),
                    inlineContent = trimmed
                )
            }
        }

        @JavascriptInterface
        fun onWebTrackContentLoaded(content: String) {
            val cb = webTrackFetchCallback
            webTrackFetchCallback = null
            cb?.invoke(content)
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
                        val freeOut = freeTranslateText(trimmed, fromLang = "ko", toLang = "en")
                            ?.replace(Regex("""(?i)\b(anime|series|show)\b"""), "")
                            ?.trim()
                        val converted = if (isReasonableShortTranslation(freeOut)) freeOut else null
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
            conn.connectTimeout = 4000
            conn.readTimeout = 4500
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
                capturedTracks.clear()
                observedDomCaptions.clear()
                capturedVideoStreamUrl = ""
                capturedVideoReferer = ""
                lastConvertedKoreanInput = ""
                lastAppliedEnglishQuery = ""
                onWebNavigationChanged(url)
            }

            override fun doUpdateVisitedHistory(view: WebView?, url: String?, isReload: Boolean) {
                super.doUpdateVisitedHistory(view, url, isReload)
                if (!isReload) {
                    onWebNavigationChanged(url)
                }
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                onWebNavigationChanged(url)
                injectAllFramesHook(view)
                extractAnimeMetaFromPage(view)
                if (hideEmbeddedSubsEnabled) {
                    suppressEmbeddedSubtitlesInWebView()
                }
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
                val lower = url.lowercase()

                if ((lower.contains(".m3u8") || lower.contains(".mp4")) &&
                    !lower.contains("preview") && !lower.contains("thumb")
                ) {
                    if (capturedVideoStreamUrl.isBlank() || lower.contains("master") || lower.contains("index")) {
                        capturedVideoStreamUrl = url
                        capturedVideoReferer = request.requestHeaders?.get("Referer").orEmpty()
                    }
                }

                val looksLikeSub = lower.contains(".vtt") ||
                    lower.contains(".srt") ||
                    lower.contains(".ass") ||
                    lower.contains(".smi") ||
                    lower.contains("subtitle") ||
                    lower.contains("caption")
                if (looksLikeSub && !lower.endsWith(".ts") && !lower.endsWith(".mp4")) {
                    val hint = detectTrackLanguageHint(lower)
                    if (isAllowedTargetTrackLang(hint)) {
                        val ref = request.requestHeaders?.get("Referer").orEmpty()
                        capturedTracks[url] = CapturedTrackInfo(
                            url = url,
                            langHint = hint,
                            referer = ref,
                            capturedAt = System.currentTimeMillis()
                        )
                    }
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
                if (hideEmbeddedSubsEnabled) {
                    suppressEmbeddedSubtitlesInWebView()
                }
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
                    applySubtitlePositionInVideo(false)
                    injectAllFramesHook(webView)
                    if (hideEmbeddedSubsEnabled) {
                        suppressEmbeddedSubtitlesInWebView()
                    }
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

                function installBlobHook(win) {
                    if (!win || win.__reanimeBlobHooked) return;
                    win.__reanimeBlobHooked = true;
                    const origCreate = win.URL && win.URL.createObjectURL;
                    if (!origCreate) return;
                    win.URL.createObjectURL = function(obj) {
                        const blobUrl = origCreate.call(this, obj);
                        try {
                            if (obj && typeof obj.text === 'function' && obj.size > 20 && obj.size < 4000000) {
                                const mime = (obj.type || '').toLowerCase();
                                obj.text().then(txt => {
                                    if (!txt || !window.ReAnimeBridge) return;
                                    const sample = txt.slice(0, 1200);
                                    const looksSub = mime.includes('vtt') || mime.includes('srt') || mime.includes('ass') ||
                                        /WEBVTT|Dialogue:|-->|\d{2}:\d{2}:\d{2}[,.]\d{3}/i.test(sample);
                                    if (looksSub) {
                                        window.ReAnimeBridge.onBlobSubtitleCaptured(blobUrl, txt.slice(0, 150000), mime);
                                    }
                                }).catch(() => {});
                            }
                        } catch (e) {}
                        return blobUrl;
                    };
                }

                installBlobHook(window);

                if (!window.__reanimePostMsgHooked) {
                    window.__reanimePostMsgHooked = true;
                    window.addEventListener('message', function(ev) {
                        if (!window.ReAnimeBridge) return;
                        let data = ev.data;
                        if (typeof data === 'string') {
                            try { data = JSON.parse(data); } catch (e) { return; }
                        }
                        if (!data || typeof data !== 'object') return;
                        const cur = data.currentTime ?? data.position ?? data.time ?? data.seconds;
                        const dur = data.duration ?? data.totalTime ?? -1;
                        if (typeof cur === 'number' && isFinite(cur) && cur >= 0) {
                            const curMs = cur > 10000 ? Math.round(cur) : Math.round(cur * 1000);
                            const durMs = (typeof dur === 'number' && isFinite(dur) && dur > 0)
                                ? (dur > 10000 ? Math.round(dur) : Math.round(dur * 1000))
                                : -1;
                            const paused = !!(data.paused || data.event === 'pause' || data.state === 'paused');
                            window.ReAnimeBridge.onVideoTime(curMs, durMs, paused);
                        }
                    }, true);
                }

                function pickMainVideo(doc) {
                    const videos = Array.from(doc.querySelectorAll('video'));
                    if (videos.length === 0) return null;
                    return videos.find(v => !v.paused && v.currentTime > 0 && (v.duration || 0) > 60)
                        || videos.find(v => (v.duration || 0) > 60)
                        || videos.find(v => !v.paused && v.currentTime > 0)
                        || videos[0];
                }

                function reportPlayerRect(el, offsetX, offsetY) {
                    if (!el || !window.ReAnimeBridge) return;
                    const r = el.getBoundingClientRect();
                    if (r.width > 60 && r.height > 60) {
                        const dpr = window.devicePixelRatio || 1;
                        const left = (offsetX + r.left) * dpr;
                        const top = (offsetY + r.top) * dpr;
                        const right = (offsetX + r.right) * dpr;
                        const bottom = (offsetY + r.bottom) * dpr;
                        window.ReAnimeBridge.onVideoRect(left, top, right, bottom);
                    }
                }

                function parseClockFromDom(doc) {
                    if (!doc || !doc.body) return null;
                    const txt = doc.body.innerText || '';
                    const m = txt.match(/(\d{1,2}):(\d{2})(?::(\d{2}))?\s*\/\s*(\d{1,2}):(\d{2})(?::(\d{2}))?/);
                    if (!m) return null;
                    const toSec = (a, b, c) => c ? (parseInt(a,10)*3600 + parseInt(b,10)*60 + parseInt(c,10)) : (parseInt(a,10)*60 + parseInt(b,10));
                    const cur = toSec(m[1], m[2], m[3]);
                    const dur = toSec(m[4], m[5], m[6]);
                    if (dur > 30 && cur >= 0 && cur <= dur + 5) {
                        return { curMs: cur * 1000, durMs: dur * 1000 };
                    }
                    return null;
                }

                function readCurrentCaptionText(doc, activeVideo) {
                    let cueText = '';
                    if (activeVideo && activeVideo.textTracks) {
                        for (let i = 0; i < activeVideo.textTracks.length; i++) {
                            const tr = activeVideo.textTracks[i];
                            const lbl = ((tr.language || '') + ' ' + (tr.label || '')).toLowerCase();
                            if (/\b(ar|ara|arabic)\b/.test(lbl)) continue;
                            if (tr.mode === 'disabled') {
                                try { tr.mode = 'hidden'; } catch (e) {}
                            }
                            if (tr.activeCues && tr.activeCues.length > 0) {
                                const lines = [];
                                for (let j = 0; j < tr.activeCues.length; j++) {
                                    if (tr.activeCues[j].text) lines.push(tr.activeCues[j].text.trim());
                                }
                                if (lines.length > 0) {
                                    cueText = lines.join(' ');
                                    break;
                                }
                            }
                        }
                    }
                    if (!cueText && doc) {
                        const domCap = doc.querySelector('.jw-text-track-cue, .vjs-text-track-cue, .plyr__caption, .art-subtitle');
                        if (domCap && domCap.innerText) {
                            const cand = domCap.innerText.trim();
                            if (cand.length >= 2 && cand.length <= 220 && !/preparing subtitles|parsing\.\.\.|hd-[12]|episode\s+\d+/i.test(cand)) {
                                cueText = cand;
                            }
                        }
                    }
                    return cueText;
                }

                function scanDoc(doc, offsetX, offsetY) {
                    if (!doc) return;
                    if (doc.defaultView) installBlobHook(doc.defaultView);
                    bindSearchHooks(doc);
                    const activeVideo = pickMainVideo(doc);
                    if (activeVideo) {
                        const box = activeVideo.closest('.jwplayer, .video-js, .plyr, .art-video-player, [class*="player" i]') || activeVideo;
                        reportPlayerRect(box, offsetX, offsetY);
                    } else if (offsetX > 0 || offsetY > 0) {
                        const fr = doc.defaultView && doc.defaultView.frameElement;
                        if (fr) reportPlayerRect(fr, 0, 0);
                    }
                    const clockDom = parseClockFromDom(doc);
                    if (window.ReAnimeBridge) {
                        if (activeVideo) {
                            const curMs = Math.round((activeVideo.currentTime || 0) * 1000);
                            const durMs = (activeVideo.duration && isFinite(activeVideo.duration) && activeVideo.duration > 30)
                                ? Math.round(activeVideo.duration * 1000)
                                : (clockDom ? clockDom.durMs : -1);
                            window.ReAnimeBridge.onVideoTime(curMs, durMs, !!activeVideo.paused);
                        } else if (clockDom) {
                            window.ReAnimeBridge.onVideoTime(clockDom.curMs, clockDom.durMs, false);
                        }
                        const liveCap = readCurrentCaptionText(doc, activeVideo);
                        if (liveCap) {
                            window.ReAnimeBridge.onLiveOriginalSubtitle(liveCap);
                        }
                    }
                    doc.querySelectorAll('track').forEach(t => {
                        if (t.src && window.ReAnimeBridge) {
                            const lbl = (t.srclang || '') + ' ' + (t.label || '');
                            window.ReAnimeBridge.onSubtitleTrackFound(t.src, lbl);
                        }
                    });
                    doc.querySelectorAll('iframe').forEach(f => {
                        try {
                            const r = f.getBoundingClientRect();
                            if (f.contentWindow) installBlobHook(f.contentWindow);
                            scanDoc(f.contentDocument, offsetX + r.left, offsetY + r.top);
                        } catch (e) {}
                    });
                }

                window.__reanimeScanDoc = () => scanDoc(document, 0, 0);
                if (!window.__reanimeHooked) {
                    window.__reanimeHooked = true;
                    setInterval(() => scanDoc(document, 0, 0), 180);
                }
                scanDoc(document, 0, 0);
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
                        if (cues.isEmpty()) {
                            clearSubtitlesForNewAnime(cleanTitle)
                        } else if (::anissiaQueryInput.isInitialized) {
                            anissiaQueryInput.setText(cleanTitle)
                        }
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
                if (::anissiaEpInput.isInitialized) {
                    anissiaEpInput.setText(currentEpisodeNum.toString())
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
                        activateKoreanSubtitleOverlay(parsed, "로컬 자막", hideEmbeddedAfterApply = true)
                        toast("자막 ${cues.size}줄 불러옴")
                    } else {
                        toast("자막 내용을 읽을 수 없습니다.")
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
            val clean = stripArabicScript(m.groupValues[2])
                .replace(Regex("""(?is)<p[^>]*>"""), "")
                .replace(Regex("""(?i)<br\s*/?>"""), "\n")
                .replace(Regex("""<[^>]+>"""), "")
                .replace("&nbsp;", " ")
                .trim()
            val end = nextStart.coerceAtMost(start + 15_000L)
            if (clean.isNotEmpty() && !isNoiseCaptionLine(clean) && end > start) {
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
            val rawCueText = lines.drop(timeLineIdx + 1)
                .joinToString("\n")
                .replace(Regex("""<[^>]+>"""), "")
                .trim()
            val text = stripArabicScript(rawCueText)
            if (text.isNotEmpty() && !isNoiseCaptionLine(text) && end > start) {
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
            val cleanedAss = m.groupValues[9]
                .replace(Regex("""\{[^}]*\}"""), "")
                .replace("\\N", "\n")
                .replace("\\n", "\n")
                .trim()
            val cleanText = stripArabicScript(cleanedAss)
            if (cleanText.isNotEmpty() && !isNoiseCaptionLine(cleanText) && end > start) {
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

    private fun rankAnissiaCandidates(items: List<AnissiaAnimeItem>, keyword: String): List<AnissiaAnimeItem> {
        val tokens = keyword.split(Regex("""\s+""")).map { it.trim() }.filter { it.length >= 2 }
        return items.sortedByDescending { item ->
            var score = 0
            if (item.subject.contains(keyword, ignoreCase = true)) score += 100
            for (tk in tokens) {
                if (item.subject.contains(tk, ignoreCase = true)) score += 25
            }
            score
        }
    }

    private fun searchAnissiaCandidates(query: String): List<AnissiaAnimeItem> {
        if (query.isBlank()) return emptyList()
        return try {
            val encoded = URLEncoder.encode(query, "UTF-8")
            val listUrl = URL("https://api.anissia.net/anime/list/0?q=$encoded")
            val conn = listUrl.openConnection() as HttpURLConnection
            conn.setRequestProperty("User-Agent", "Mozilla/5.0")
            conn.connectTimeout = 5000
            conn.readTimeout = 5000
            val body = if (conn.responseCode == 200) conn.inputStream.bufferedReader().readText() else ""
            conn.disconnect()
            if (body.isBlank()) return emptyList()

            val arr = JSONObject(body).optJSONObject("data")?.optJSONArray("content") ?: return emptyList()
            val out = mutableListOf<AnissiaAnimeItem>()
            for (i in 0 until arr.length()) {
                val obj = arr.getJSONObject(i)
                val no = obj.optInt("animeNo", -1)
                val subj = obj.optString("subject").trim()
                if (no > 0 && subj.isNotEmpty()) {
                    out.add(AnissiaAnimeItem(no, subj))
                }
            }
            rankAnissiaCandidates(out, query)
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun fetchSubtitleFromAnissia(
        manualQuery: String?,
        targetEpisode: Int,
        forceSelectionDialog: Boolean = false
    ) {
        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        ioScope.launch {
            try {
                val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
                val sourceTitle = if (!manualQuery.isNullOrBlank()) {
                    manualQuery.trim()
                } else {
                    cleanEnglishAnimeTitle(currentTitle).ifBlank {
                        guessTitleFromUrl(webView.url).orEmpty()
                    }
                }

                if (sourceTitle.isBlank()) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        resetAutoCloseTimer()
                        toast("현재 페이지에 작품 제목이 없습니다. 직접 검색란에 제목을 입력해 주세요.")
                    }
                    return@launch
                }

                var korKeyword = if (containsKorean(sourceTitle)) {
                    sourceTitle
                } else {
                    convertEnglishTitleToKoreanFreeFirst(sourceTitle)
                }

                withContext(Dispatchers.Main) {
                    anissiaQueryInput.setText(korKeyword)
                    anissiaEpInput.setText(targetEpisode.toString())
                    statusTextView.text = "애니시아 검색($korKeyword / ${targetEpisode}화)..."
                }

                var candidates = searchAnissiaCandidates(korKeyword)

                if (candidates.isEmpty() && !containsKorean(sourceTitle) && apiKey.isNotBlank()) {
                    val geminiTitle = refineEnglishTitleWithGeminiOnce(apiKey, sourceTitle)
                    if (!geminiTitle.isNullOrBlank() && geminiTitle != korKeyword) {
                        korKeyword = geminiTitle
                        withContext(Dispatchers.Main) {
                            anissiaQueryInput.setText(korKeyword)
                            statusTextView.text = "애니시아 AI제목 보완 검색($korKeyword)..."
                        }
                        candidates = searchAnissiaCandidates(korKeyword)
                    }
                }

                if (candidates.isEmpty()) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        resetAutoCloseTimer()
                        openPopupSubtitleExtractor(
                            "https://anissia.net/",
                            "$korKeyword (${targetEpisode}화)"
                        )
                    }
                    return@launch
                }

                if (forceSelectionDialog) {
                    withContext(Dispatchers.Main) {
                        isBusyWork = false
                        val labels = candidates.take(10).map { "${it.subject} (#${it.animeNo})" }.toTypedArray()
                        AlertDialog.Builder(this@MainActivity)
                            .setTitle("애니시아 작품 선택 (${targetEpisode}화)")
                            .setItems(labels) { _, which ->
                                val chosen = candidates[which]
                                downloadAnissiaCaptionByAnimeNo(chosen.animeNo, chosen.subject, targetEpisode)
                            }
                            .setOnCancelListener { resetAutoCloseTimer() }
                            .setNegativeButton("취소") { _, _ -> resetAutoCloseTimer() }
                            .show()
                    }
                    return@launch
                }

                val picked = candidates.first()
                downloadAnissiaCaptionByAnimeNo(picked.animeNo, picked.subject, targetEpisode)
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                    toast("애니시아 조회 오류: ${e.message}")
                }
            }
        }
    }

    private fun downloadAnissiaCaptionByAnimeNo(animeNo: Int, matchedSubject: String, targetEpisode: Int) {
        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        ioScope.launch {
            try {
                val capUrl = URL("https://api.anissia.net/anime/caption/animeNo/$animeNo")
                val capConn = capUrl.openConnection() as HttpURLConnection
                capConn.setRequestProperty("User-Agent", "Mozilla/5.0")
                capConn.connectTimeout = 5000
                capConn.readTimeout = 5000
                val capJson = JSONObject(capConn.inputStream.bufferedReader().readText())
                capConn.disconnect()

                val captions = capJson.optJSONArray("data") ?: JSONArray()
                val candidateUrls = mutableListOf<String>()
                for (i in 0 until captions.length()) {
                    val item = captions.getJSONObject(i)
                    val epRaw = item.optString("episode", "")
                    val epNum = Regex("""\d+""").find(epRaw)?.value?.toIntOrNull()
                    val website = item.optString("website", "").trim()
                    if (website.startsWith("http") && epNum == targetEpisode) {
                        candidateUrls.add(website)
                    }
                }
                if (candidateUrls.isEmpty()) {
                    for (i in 0 until captions.length()) {
                        val website = captions.getJSONObject(i).optString("website", "").trim()
                        if (website.startsWith("http")) candidateUrls.add(website)
                    }
                }

                for (urlCandidate in candidateUrls) {
                    val parsed = fetchAndExtractSubtitleFromUrl(urlCandidate)
                    if (isValidSubtitleList(parsed)) {
                        withContext(Dispatchers.Main) {
                            isBusyWork = false
                            activateKoreanSubtitleOverlay(parsed, "애니시아: $matchedSubject ${targetEpisode}화", hideEmbeddedAfterApply = true)
                            toast("애니시아 자막 적용 완료: $matchedSubject ${targetEpisode}화 (${cues.size}줄)")
                            resetAutoCloseTimer()
                        }
                        return@launch
                    }
                }

                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    val popupTarget = candidateUrls.firstOrNull() ?: "https://anissia.net/"
                    openPopupSubtitleExtractor(popupTarget, "$matchedSubject (${targetEpisode}화)")
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                    toast("애니시아 자막 다운로드 오류: ${e.message}")
                }
            }
        }
    }

    private fun fetchAndExtractSubtitleFromUrl(targetUrl: String, refererUrl: String? = null): List<SubtitleCue> {
        if (targetUrl.isBlank() || (!targetUrl.startsWith("http://") && !targetUrl.startsWith("https://"))) {
            return emptyList()
        }
        return try {
            val conn = URL(targetUrl).openConnection() as HttpURLConnection
            conn.instanceFollowRedirects = true
            conn.setRequestProperty("User-Agent", "Mozilla/5.0")
            if (!refererUrl.isNullOrBlank() && (refererUrl.startsWith("http://") || refererUrl.startsWith("https://"))) {
                conn.setRequestProperty("Referer", refererUrl)
            }
            conn.connectTimeout = 7000
            conn.readTimeout = 8000
            val bytes = conn.inputStream.use { it.readBytes() }
            conn.disconnect()

            val directParsed = parseAnySubtitleStream(targetUrl.lowercase(), ByteArrayInputStream(bytes))
            if (isValidSubtitleList(directParsed)) return directParsed

            val rawText = decodeSubtitleBytes(bytes)
            val linkRegex = Regex("""https?://[^\s"'<>]+\.(?:ass|srt|smi|zip)(?:\?[^\s"'<>]*)?""", RegexOption.IGNORE_CASE)
            val allLinks = linkRegex.findAll(rawText).map { it.value }.distinct().toList()
            for (subLink in allLinks) {
                val subConn = URL(subLink).openConnection() as HttpURLConnection
                subConn.instanceFollowRedirects = true
                subConn.setRequestProperty("User-Agent", "Mozilla/5.0")
                subConn.setRequestProperty("Referer", targetUrl)
                subConn.connectTimeout = 7000
                subConn.readTimeout = 8000
                val subBytes = subConn.inputStream.use { it.readBytes() }
                subConn.disconnect()
                val parsed = parseAnySubtitleStream(subLink.lowercase(), ByteArrayInputStream(subBytes))
                if (isValidSubtitleList(parsed)) return parsed
            }
            emptyList()
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun openPopupSubtitleExtractor(url: String, subject: String) {
        var appliedInPopup = false
        var popupDialog: AlertDialog? = null

        val onSubtitleApplied: (List<SubtitleCue>) -> Unit = { parsed ->
            if (isValidSubtitleList(parsed) && !appliedInPopup) {
                appliedInPopup = true
                activateKoreanSubtitleOverlay(parsed, "송출자막: $subject", hideEmbeddedAfterApply = true)
                toast("송출자막 즉시 적용 (${parsed.size}줄)")
                popupDialog?.dismiss()
                resetAutoCloseTimer()
            }
        }

        val popupWebView = WebView(this).apply {
            settings.javaScriptEnabled = true
            settings.domStorageEnabled = true
            settings.allowFileAccess = false

            setDownloadListener { downloadUrl, _, _, _, _ ->
                if (appliedInPopup) return@setDownloadListener
                val currentReferer = this@apply.url
                ioScope.launch {
                    try {
                        val parsed = fetchAndExtractSubtitleFromUrl(downloadUrl, currentReferer)
                        if (isValidSubtitleList(parsed)) {
                            withContext(Dispatchers.Main) { onSubtitleApplied(parsed) }
                        }
                    } catch (_: Exception) {
                    }
                }
            }

            webViewClient = object : WebViewClient() {
                override fun shouldOverrideUrlLoading(view: WebView?, request: WebResourceRequest?): Boolean {
                    val reqUrl = request?.url?.toString().orEmpty()
                    val lower = reqUrl.lowercase()
                    if (lower.endsWith(".zip") || lower.endsWith(".ass") || lower.endsWith(".srt") || lower.endsWith(".smi")) {
                        val ref = view?.url
                        ioScope.launch {
                            try {
                                val parsed = fetchAndExtractSubtitleFromUrl(reqUrl, ref)
                                if (isValidSubtitleList(parsed)) {
                                    withContext(Dispatchers.Main) { onSubtitleApplied(parsed) }
                                }
                            } catch (_: Exception) {
                            }
                        }
                        return true
                    }
                    return false
                }

                override fun onPageFinished(view: WebView?, loadedUrl: String?) {
                    super.onPageFinished(view, loadedUrl)
                    if (appliedInPopup) return
                    view?.evaluateJavascript(
                        """
                        (function() {
                            const links = Array.from(document.querySelectorAll('a[href], button[data-href], [data-url]')).map(el => el.href || el.getAttribute('data-href') || el.getAttribute('data-url') || '');
                            const subLink = links.find(h => /\.(ass|srt|smi|zip)(\?|$)/i.test(h));
                            return JSON.stringify({ subLink: subLink || '' });
                        })();
                        """.trimIndent()
                    ) { jsonStr ->
                        try {
                            val cleaned = jsonStr?.trim('"')?.replace("\\\"", "\"")?.replace("\\\\", "\\") ?: return@evaluateJavascript
                            val obj = JSONObject(cleaned)
                            val foundSub = obj.optString("subLink")
                            if (foundSub.startsWith("http") && !appliedInPopup) {
                                ioScope.launch {
                                    try {
                                        val parsed = fetchAndExtractSubtitleFromUrl(foundSub, loadedUrl)
                                        if (isValidSubtitleList(parsed)) {
                                            withContext(Dispatchers.Main) { onSubtitleApplied(parsed) }
                                        }
                                    } catch (_: Exception) {
                                    }
                                }
                            }
                        } catch (_: Exception) {
                        }
                    }
                }
            }
            loadUrl(url)
        }

        popupDialog = AlertDialog.Builder(this)
            .setTitle("자막 제작자 사이트 ($subject)")
            .setView(popupWebView)
            .setOnDismissListener { resetAutoCloseTimer() }
            .setPositiveButton("닫기") { _, _ -> resetAutoCloseTimer() }
            .show()
    }

    private fun convertEnglishTitleToKoreanFreeFirst(engTitle: String): String {
        val cleanedEng = cleanEnglishAnimeTitle(engTitle).ifBlank { engTitle.trim() }
        val lower = cleanedEng.lowercase()

        enToKoTitles.entries.firstOrNull { lower.contains(it.key) }?.let { return it.value }
        koToEnKeywords.entries.firstOrNull { lower.contains(it.value.lowercase()) }?.let { return it.key }

        val freeKo = freeTranslateText(cleanedEng, fromLang = "en", toLang = "ko")
            ?.replace(Regex("""["'()\[\]]"""), "")
            ?.trim()
        if (isReasonableShortTranslation(freeKo)) return freeKo!!

        return cleanedEng.split(" ").filter { it.length > 2 }.take(2).joinToString(" ")
    }

    private fun refineEnglishTitleWithGeminiOnce(apiKey: String, engTitle: String): String? {
        val cleanedEng = cleanEnglishAnimeTitle(engTitle).ifBlank { engTitle.trim() }
        val res = callGeminiWithFallback(
            apiKey,
            geminiModelCandidates,
            "다음 애니메이션 영문 제목의 한국어 정식 제목(또는 핵심 검색어 1~3단어)만 출력하세요(설명/따옴표/아랍어 금지): $cleanedEng"
        )
        val gemTitle = res.text?.lines()?.firstOrNull()?.replace(Regex("""["'()\[\]]"""), "")?.trim()
        return if (isReasonableShortTranslation(gemTitle)) gemTitle else null
    }

    private fun startVideoTrackTranslation() {
        val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
        if (apiKey.isBlank()) {
            toast("3. API/자동닫힘 탭에서 먼저 Gemini API 키를 입력하고 저장해 주세요.")
            return
        }

        translateJob?.cancel()
        isBusyWork = true
        mainHandler.removeCallbacks(autoCloseRunnable)
        setTranslationProgress(10)

        translateJob = ioScope.launch {
            try {
                withContext(Dispatchers.Main) {
                    statusTextView.text = "본편 자막 트랙/블롭/화면 탐색 중..."
                    injectAllFramesHook(webView)
                }

                var extractedCues: List<SubtitleCue> = emptyList()
                var detectedLangLabel = "영어"

                repeat(2) { attempt ->
                    if (attempt > 0) {
                        delay(150L)
                    }

                    val domTrackRaw = withTimeoutOrNull(750L) {
                        extractCuesFromVideoTextTracks()
                    }.orEmpty()

                    if (domTrackRaw.isNotBlank()) {
                        val parsed = parseSrtOrVtt(domTrackRaw)
                        if (isValidSubtitleList(parsed)) {
                            extractedCues = parsed
                            return@repeat
                        }
                    }

                    val sortedTracks = capturedTracks.values
                        .filter { isAllowedTargetTrackLang(it.langHint) }
                        .sortedWith(
                            compareByDescending<CapturedTrackInfo> { trackUrlScore(it) }
                                .thenByDescending { it.capturedAt / 3000L }
                                .thenByDescending { trackLangPriority(it.langHint) }
                                .thenByDescending { it.capturedAt }
                        )
                        .take(8)

                    for (track in sortedTracks) {
                        val rawSubText = if (!track.inlineContent.isNullOrBlank()) {
                            track.inlineContent
                        } else {
                            val webText = withTimeoutOrNull(1100L) {
                                fetchTrackViaWebView(track.url)
                            }.orEmpty()
                            if (webText.isNotBlank()) {
                                webText
                            } else if (track.url.startsWith("http")) {
                                withTimeoutOrNull(2200L) {
                                    withContext(Dispatchers.IO) {
                                        fetchTrackViaHttp(track.url, track.referer)
                                    }
                                }.orEmpty()
                            } else {
                                ""
                            }
                        }
                        if (rawSubText.isNotBlank()) {
                            val parsed = when {
                                track.url.lowercase().endsWith(".ass") || rawSubText.contains("Dialogue:") -> parseAss(rawSubText)
                                rawSubText.contains("<SYNC", ignoreCase = true) -> parseSmi(rawSubText)
                                else -> parseSrtOrVtt(rawSubText)
                            }
                            if (isValidSubtitleList(parsed)) {
                                extractedCues = parsed
                                detectedLangLabel = when (track.langHint) {
                                    "en" -> "영어"
                                    "ja" -> "일어"
                                    "zh" -> "중국어"
                                    else -> "영어"
                                }
                                break
                            }
                        }
                    }
                    if (extractedCues.isNotEmpty()) return@repeat
                }

                val domFallbackCues = withTimeoutOrNull(750L) {
                    extractCuesFromDomCaptions()
                }.orEmpty().filter { !isNoiseCaptionLine(it.text) }

                if (extractedCues.size <= 1 && domFallbackCues.size > extractedCues.size) {
                    extractedCues = domFallbackCues
                    detectedLangLabel = "영어"
                }

                if (extractedCues.size <= 1) {
                    withContext(Dispatchers.Main) {
                        setTranslationProgress(0)
                        statusTextView.text = "번역할 자막 트랙 없음 (영상 내장/블롭 트랙 미검출)"
                        toast("이 영상은 별도 자막 트랙이 없거나 영상에 자막이 직접 합쳐진 형태입니다. 자막 파일을 불러오거나 애니시아 자막을 사용해 주세요.")
                    }
                    return@launch
                }

                translateCuesWithGeminiFast(apiKey, extractedCues, detectedLangLabel)
            } finally {
                webTrackFetchCallback = null
                withContext(Dispatchers.Main) {
                    isBusyWork = false
                    resetAutoCloseTimer()
                }
            }
        }
    }

    private suspend fun fetchTrackViaWebView(targetUrl: String): String =
        suspendCancellableCoroutine { cont ->
            cont.invokeOnCancellation {
                webTrackFetchCallback = null
            }
            mainHandler.post {
                webTrackFetchCallback = { result ->
                    if (cont.isActive) cont.resume(result)
                }
                val safeUrl = JSONObject.quote(targetUrl)
                val js = """
                    (async function() {
                        const u = $safeUrl;
                        const controller = new AbortController();
                        const timer = setTimeout(() => controller.abort(), 900);
                        async function tryFetch(url) {
                            try {
                                const r = await fetch(url, { credentials: 'include', signal: controller.signal });
                                if (r.ok) return await r.text();
                            } catch (e) {}
                            return '';
                        }
                        let txt = await tryFetch(u);
                        if (!txt) {
                            const iframes = Array.from(document.querySelectorAll('iframe'));
                            for (const f of iframes) {
                                try {
                                    if (f.contentWindow && f.contentWindow.fetch) {
                                        const r = await f.contentWindow.fetch(u, { signal: controller.signal });
                                        if (r.ok) { txt = await r.text(); break; }
                                    }
                                } catch (e) {}
                            }
                        }
                        clearTimeout(timer);
                        if (window.ReAnimeBridge) {
                            window.ReAnimeBridge.onWebTrackContentLoaded(txt || '');
                        }
                    })();
                """.trimIndent()
                webView.evaluateJavascript(js, null)
            }
        }

    private fun fetchTrackViaHttp(targetUrl: String, refererHeader: String): String {
        return try {
            val conn = URL(targetUrl).openConnection() as HttpURLConnection
            conn.instanceFollowRedirects = true
            conn.setRequestProperty("User-Agent", "Mozilla/5.0")
            if (refererHeader.startsWith("http")) {
                conn.setRequestProperty("Referer", refererHeader)
            }
            conn.connectTimeout = 1800
            conn.readTimeout = 2200
            val text = if (conn.responseCode == 200) {
                conn.inputStream.bufferedReader().readText()
            } else {
                ""
            }
            conn.disconnect()
            text
        } catch (_: Exception) {
            ""
        }
    }

    private suspend fun extractCuesFromVideoTextTracks(): String =
        suspendCancellableCoroutine { cont ->
            mainHandler.post {
                val js = """
                    (function() {
                        const out = [];
                        function isArabicTrack(tr) {
                            const s = ((tr.language || '') + ' ' + (tr.label || '')).toLowerCase();
                            return /\b(ar|ara|arabic)\b/.test(s);
                        }
                        function langScore(tr) {
                            if (isArabicTrack(tr)) return -500;
                            const s = ((tr.language || '') + ' ' + (tr.label || '')).toLowerCase();
                            if (/\b(en|eng|english)\b/.test(s)) return 200;
                            if (tr.mode === 'showing') return 120;
                            if (/\b(ja|jp|jpn|japanese)\b/.test(s)) return 70;
                            if (/\b(zh|chi|zho|chs|cht|chinese)\b/.test(s)) return 60;
                            return 20;
                        }
                        function collectFromDoc(doc) {
                            if (!doc) return;
                            const videos = Array.from(doc.querySelectorAll('video'))
                                .sort((a, b) => (b.duration || 0) - (a.duration || 0));
                            for (const v of videos) {
                                if (!v.textTracks || v.textTracks.length === 0) continue;
                                const tracks = Array.from(v.textTracks)
                                    .filter(tr => !isArabicTrack(tr))
                                    .sort((a, b) => langScore(b) - langScore(a));
                                for (const tr of tracks) {
                                    if (tr.mode === 'disabled') tr.mode = 'hidden';
                                    if (tr.cues && tr.cues.length > 0) {
                                        for (let j = 0; j < tr.cues.length; j++) {
                                            const c = tr.cues[j];
                                            const s = Math.max(0, Math.round((c.startTime || 0) * 1000));
                                            const e = Math.max(s + 400, Math.round((c.endTime || 0) * 1000));
                                            const fmt = ms => {
                                                const h = String(Math.floor(ms / 3600000)).padStart(2, '0');
                                                const m = String(Math.floor((ms % 3600000) / 60000)).padStart(2, '0');
                                                const sec = String(Math.floor((ms % 60000) / 1000)).padStart(2, '0');
                                                const milli = String(ms % 1000).padStart(3, '0');
                                                return h + ':' + m + ':' + sec + ',' + milli;
                                            };
                                            out.push(fmt(s) + ' --> ' + fmt(e) + '\n' + (c.text || '').trim());
                                        }
                                        return;
                                    }
                                }
                            }
                            doc.querySelectorAll('iframe').forEach(f => {
                                try { collectFromDoc(f.contentDocument); } catch (e) {}
                            });
                        }
                        collectFromDoc(document);
                        return out.join('\n\n');
                    })();
                """.trimIndent()
                webView.evaluateJavascript(js) { raw ->
                    val cleaned = raw?.trim('"')
                        ?.replace("\\n", "\n")
                        ?.replace("\\\"", "\"")
                        ?.replace("\\\\", "\\")
                        .orEmpty()
                    if (cont.isActive) cont.resume(cleaned)
                }
            }
        }

    private suspend fun extractCuesFromDomCaptions(): List<SubtitleCue> =
        suspendCancellableCoroutine { cont ->
            mainHandler.post {
                val js = """
                    (function() {
                        const found = [];
                        function harvest(doc) {
                            if (!doc) return;
                            const nodes = Array.from(doc.querySelectorAll(
                                '.jw-text-track-cue, .vjs-text-track-cue, .plyr__caption, .art-subtitle'
                            ));
                            for (const el of nodes) {
                                const txt = (el.innerText || el.textContent || '').replace(/\s+/g, ' ').trim();
                                if (txt.length >= 2 && txt.length <= 220 && !/preparing subtitles|parsing\.\.\.|hd-[12]|episode\s+\d+/i.test(txt)) {
                                    if (!found.includes(txt)) found.push(txt);
                                }
                            }
                            doc.querySelectorAll('iframe').forEach(f => {
                                try { harvest(f.contentDocument); } catch (e) {}
                            });
                        }
                        harvest(document);
                        return JSON.stringify(found);
                    })();
                """.trimIndent()
                webView.evaluateJavascript(js) { raw ->
                    val merged = mutableListOf<SubtitleCue>()
                    merged.addAll(observedDomCaptions.filter { !isNoiseCaptionLine(it.text) })
                    try {
                        val cleaned = raw?.trim('"')?.replace("\\\"", "\"")?.replace("\\\\", "\\")
                        if (!cleaned.isNullOrBlank()) {
                            val arr = JSONArray(cleaned)
                            var cursorMs = (merged.lastOrNull()?.endMs ?: iframeVideoTimeMs.coerceAtLeast(0L))
                            for (i in 0 until arr.length()) {
                                val line = stripArabicScript(arr.optString(i)).trim()
                                if (line.isNotEmpty() && !isNoiseCaptionLine(line) && merged.none { it.text.equals(line, ignoreCase = true) }) {
                                    merged.add(SubtitleCue(cursorMs, cursorMs + 2800L, line, line))
                                    cursorMs += 2800L
                                }
                            }
                        }
                    } catch (_: Exception) {
                    }
                    if (cont.isActive) cont.resume(merged)
                }
            }
        }

    private fun parseIndexedTranslations(rawResponse: String, expectedCount: Int): Map<Int, String> {
        val map = mutableMapOf<Int, String>()
        val cleanedJson = rawResponse
            .replace(Regex("""^```(?:json)?\s*""", RegexOption.IGNORE_CASE), "")
            .replace(Regex("""\s*```$"""), "")
            .trim()

        val startArr = cleanedJson.indexOf('[')
        val endArr = cleanedJson.lastIndexOf(']')
        if (startArr >= 0 && endArr > startArr) {
            try {
                val arr = JSONArray(cleanedJson.substring(startArr, endArr + 1))
                for (i in 0 until arr.length()) {
                    val item = arr.optJSONObject(i)
                    if (item != null) {
                        val rawId = item.opt("id")
                        val idx = when (rawId) {
                            is Number -> rawId.toInt()
                            is String -> rawId.trim().toIntOrNull() ?: i
                            else -> i
                        }
                        val text = item.optString("ko", item.optString("text", "")).trim()
                        if (idx in 0 until expectedCount && text.isNotEmpty()) {
                            map[idx] = text
                        }
                    } else {
                        val strItem = arr.optString(i, "").trim()
                        if (i in 0 until expectedCount && strItem.isNotEmpty()) {
                            map[i] = strItem
                        }
                    }
                }
                if (map.isNotEmpty()) return map
            } catch (_: Exception) {
            }
        }

        val lineRegex = Regex("""^\s*\[(\d+)\]\s*(.+)$""")
        for (line in cleanedJson.lines()) {
            val m = lineRegex.find(line.trim()) ?: continue
            val idx = m.groupValues[1].toIntOrNull() ?: continue
            val text = m.groupValues[2].trim()
            if (idx in 0 until expectedCount && text.isNotEmpty()) {
                map[idx] = text
            }
        }
        return map
    }

    private fun translateSingleLineWithGemini(
        apiKey: String,
        sourceLangLabel: String,
        originalLine: String
    ): String {
        val cleanSrc = stripArabicScript(originalLine).replace("\n", " ").trim()
        if (cleanSrc.isEmpty()) return ""
        val prompt = """
            다음 애니메이션 대사($sourceLangLabel)를 자연스러운 한국어 구어체 한 줄로만 번역하세요(설명/따옴표/아랍어 금지):
            $cleanSrc
        """.trimIndent()
        val res = callGeminiWithFallback(apiKey, geminiModelCandidates, prompt)
        val candidate = res.text?.lines()?.firstOrNull()?.trim().orEmpty()
        val sanitized = sanitizeSubtitleText(candidate)
        return if (sanitized.isNotEmpty() && containsKoreanText(sanitized)) {
            sanitized
        } else {
            sanitizeSubtitleText(cleanSrc)
        }
    }

    private suspend fun translateCuesWithGeminiFast(
        apiKey: String,
        sourceCues: List<SubtitleCue>,
        sourceLangLabel: String
    ) {
        val total = sourceCues.size
        val chunkSize = 35
        val chunks = mutableListOf<Pair<Int, List<SubtitleCue>>>()
        var startIdx = 0
        while (startIdx < total) {
            val endIdx = (startIdx + chunkSize).coerceAtMost(total)
            chunks.add(startIdx to sourceCues.subList(startIdx, endIdx))
            startIdx = endIdx
        }

        val translatedByIndex = Array<SubtitleCue?>(total) { null }
        val semaphore = Semaphore(5)
        var completedChunks = 0
        var quotaExhaustedInSession = false

        val jobs = chunks.map { (baseIdx, chunk) ->
            ioScope.async {
                semaphore.withPermit {
                    val payloadArray = JSONArray()
                    chunk.forEachIndexed { localIdx, cue ->
                        payloadArray.put(
                            JSONObject().apply {
                                put("id", localIdx)
                                put("src", stripArabicScript(cue.text).replace("\n", " "))
                            }
                        )
                    }

                    val prompt = """
                        당신은 애니메이션 자막 전문 한국어 번역가입니다($sourceLangLabel -> 한국어).
                        입력 JSON 배열의 각 항목("id", "src")을 자연스러운 한국어 구어체 대화로 번역해 JSON 배열로만 출력하세요.
                        출력 형식: [{"id":0,"ko":"..."},{"id":1,"ko":"..."}]

                        [번역 규칙]
                        1. 번역투나 어색한 직역을 피하고, 실제 애니메이션 대사처럼 자연스러운 한국어 말투(반말·대화 호흡·감정선)로 번역하세요.
                        2. 일본어 인명은 '성 이름' 순서를 유지하고, 인명 뒤 호칭(-san/-kun/-chan/-sama)은 '이름+상/군/짱/님'으로 자연스럽게 연결하세요.
                        3. 마크다운 코드블록, 설명, 아랍어, 외국어 원문 병기를 금지하고 모든 "id"(${0}..${chunk.size - 1})를 빠짐없이 포함하세요.

                        입력:
                        $payloadArray
                    """.trimIndent()

                    var parsedMap: Map<Int, String> = emptyMap()
                    if (!quotaExhaustedInSession) {
                        val callRes = callGeminiWithFallback(apiKey, geminiModelCandidates, prompt)
                        if (callRes.isQuotaExceeded) {
                            quotaExhaustedInSession = true
                        }
                        if (!callRes.text.isNullOrBlank()) {
                            parsedMap = parseIndexedTranslations(callRes.text, chunk.size)
                            if (parsedMap.size < chunk.size && !quotaExhaustedInSession) {
                                val retryRes = callGeminiWithFallback(apiKey, geminiModelCandidates, prompt)
                                if (retryRes.isQuotaExceeded) quotaExhaustedInSession = true
                                if (!retryRes.text.isNullOrBlank()) {
                                    val retryMap = parseIndexedTranslations(retryRes.text, chunk.size)
                                    val merged = parsedMap.toMutableMap()
                                    retryMap.forEach { (k, v) -> if (merged[k].isNullOrBlank()) merged[k] = v }
                                    parsedMap = merged
                                }
                            }
                        }
                    }

                    chunk.forEachIndexed { localIdx, orig ->
                        val cleanSrc = stripArabicScript(orig.text).trim()
                        val rawKo = parsedMap[localIdx]
                        var cleanKo = if (!rawKo.isNullOrBlank()) {
                            sanitizeSubtitleText(rawKo)
                        } else {
                            ""
                        }

                        if ((cleanKo.isEmpty() || !containsKoreanText(cleanKo)) && cleanSrc.isNotEmpty() && !quotaExhaustedInSession) {
                            val singleKo = translateSingleLineWithGemini(apiKey, sourceLangLabel, cleanSrc)
                            if (singleKo.isNotEmpty()) {
                                cleanKo = singleKo
                            }
                        }

                        val finalText = when {
                            cleanKo.isNotEmpty() && !isUnrelatedOrPromoLine(cleanKo, currentTitle) -> cleanKo
                            quotaExhaustedInSession -> {
                                val freeKo = freeTranslateText(cleanSrc, fromLang = "en", toLang = "ko")
                                    ?.replace(Regex("""(?i)\bmy\s*memory\b.*$"""), "")
                                    ?.trim()
                                sanitizeSubtitleText(freeKo.orEmpty()).ifBlank { sanitizeSubtitleText(cleanSrc) }
                            }
                            else -> sanitizeSubtitleText(cleanSrc)
                        }

                        translatedByIndex[baseIdx + localIdx] = orig.copy(
                            text = finalText,
                            originalText = orig.text
                        )
                    }

                    val doneChunks = synchronized(translatedByIndex) {
                        completedChunks++
                        completedChunks
                    }
                    val pct = (15 + ((doneChunks.toFloat() / chunks.size) * 85f)).toInt().coerceIn(15, 100)
                    val partialList = translatedByIndex.filterNotNull().sortedBy { it.startMs }
                    val modeTag = if (quotaExhaustedInSession) "무료폴백" else "AI번역"

                    withContext(Dispatchers.Main) {
                        setTranslationProgress(pct)
                        statusTextView.text = "$modeTag $pct% (청크 $doneChunks/${chunks.size})"
                        if (partialList.isNotEmpty()) {
                            applyTranslatedCuesImmediate(
                                loadedCues = partialList,
                                labelPrefix = modeTag,
                                hideEmbeddedAfterApply = true,
                                isFinal = false,
                                recordInHistory = false
                            )
                        }
                    }
                }
            }
        }

        jobs.awaitAll()
        val finalCues = translatedByIndex.filterNotNull().sortedBy { it.startMs }

        withContext(Dispatchers.Main) {
            setTranslationProgress(100)
            val finalPrefix = if (quotaExhaustedInSession) "번역(무료폴백)" else "AI번역"
            activateKoreanSubtitleOverlay(
                loadedCues = finalCues,
                labelPrefix = finalPrefix,
                hideEmbeddedAfterApply = true,
                recordInHistory = true
            )
            toast(
                if (quotaExhaustedInSession) "Gemini 한도 도달로 무료 번역 폴백 완료 (${cues.count { it.text.isNotBlank() }}줄)"
                else "AI번역 완료 (${cues.count { it.text.isNotBlank() }}줄)"
            )
        }
    }

    private fun callGeminiWithFallback(apiKey: String, models: List<String>, prompt: String): GeminiCallResult {
        var primaryError = "응답 없음"
        var allQuotaExceeded = true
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
                conn.connectTimeout = 5000
                conn.readTimeout = 14000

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
                        return GeminiCallResult(text = text, lastErrorSummary = "OK ($model)", isQuotaExceeded = false)
                    }
                    allQuotaExceeded = false
                    if (index == 0) primaryError = "$model 빈 응답"
                } else {
                    if (code != 429) allQuotaExceeded = false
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
                allQuotaExceeded = false
                val exErr = "$model: ${e.message?.take(35)}"
                if (index == 0 || primaryError == "응답 없음") {
                    primaryError = exErr
                }
            }
        }
        return GeminiCallResult(
            text = null,
            lastErrorSummary = primaryError,
            isQuotaExceeded = allQuotaExceeded
        )
    }

    private fun updateSubtitleAtCurrentTime() {
        if (!::subtitleTextView.isInitialized) return

        val nowElapsed = SystemClock.elapsedRealtime()
        if ((hideEmbeddedSubsEnabled || cues.isNotEmpty()) && (nowElapsed - lastSuppressElapsedMs) >= 700L) {
            lastSuppressElapsedMs = nowElapsed
            suppressEmbeddedSubtitlesInWebView()
        }

        val landscapeNow = isFullscreenMode ||
            resources.configuration.orientation == Configuration.ORIENTATION_LANDSCAPE
        applySubtitlePositionInVideo(landscapeNow)

        if (cues.isEmpty()) {
            if (subtitleTextView.visibility != View.GONE) {
                subtitleTextView.text = ""
                subtitleTextView.visibility = View.GONE
            }
            return
        }

        val hasFreshVideoTime = iframeVideoTimeMs >= 0L && (nowElapsed - lastVideoTimeUpdateElapsedMs) <= 10000L
        if (hasFreshVideoTime) {
            renderCueForTime(iframeVideoTimeMs)
            return
        }

        if (iframeVideoPaused && iframeVideoTimeMs >= 0L) {
            renderCueForTime(iframeVideoTimeMs)
            return
        }

        if (fallbackWallStartMs < 0L) {
            val firstCueMs = cues.firstOrNull { it.text.isNotBlank() }?.startMs ?: 0L
            resetFallbackClock(firstCueMs)
        }
        val elapsedSinceFallback = (nowElapsed - fallbackWallStartMs).coerceAtLeast(0L)
        var simulatedMs = fallbackCueStartMs + elapsedSinceFallback
        val maxEndMs = cues.lastOrNull()?.endMs ?: 0L
        if (maxEndMs > 0L && simulatedMs > maxEndMs + 2000L) {
            val firstCueMs = cues.firstOrNull { it.text.isNotBlank() }?.startMs ?: 0L
            resetFallbackClock(firstCueMs)
            simulatedMs = firstCueMs
        }
        renderCueForTime(simulatedMs)
    }

    private fun renderCueForTime(videoMs: Long) {
        if (!::subtitleTextView.isInitialized) return
        val offsetMs = (syncOffsetSec * 1000.0).toLong()
        val adjustedMs = (videoMs + offsetMs).coerceAtLeast(0L)

        val active = cues.firstOrNull { cue ->
            cue.text.isNotBlank() && adjustedMs >= cue.startMs && adjustedMs <= (cue.endMs + 250L)
        }

        if (active != null) {
            if (subtitleTextView.text.toString() != active.text) {
                subtitleTextView.text = active.text
            }
            if (subtitleTextView.visibility != View.VISIBLE) {
                subtitleTextView.visibility = View.VISIBLE
            }
            subtitleTextView.bringToFront()
        } else {
            val nowElapsed = SystemClock.elapsedRealtime()
            val hasRecentCue = (nowElapsed - lastLiveCueEventElapsedMs) <= 350L &&
                liveOriginalCueText.isNotBlank() &&
                !isNoiseCaptionLine(liveOriginalCueText)
            if (!hasRecentCue && subtitleTextView.visibility != View.GONE) {
                subtitleTextView.text = ""
                subtitleTextView.visibility = View.GONE
            }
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
