package com.example.reanime

import android.content.Context
import android.content.pm.ActivityInfo
import android.graphics.Color
import android.graphics.Typeface
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.Message
import android.view.Gravity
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
import android.widget.HorizontalScrollView
import android.widget.LinearLayout
import android.widget.TextView
import android.widget.Toast
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedReader
import java.io.ByteArrayInputStream
import java.io.InputStream
import java.io.InputStreamReader
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.util.concurrent.ConcurrentHashMap
import java.util.zip.ZipInputStream
import kotlin.math.roundToInt

data class SubtitleCue(
    val startMs: Long,
    val endMs: Long,
    val text: String
)

class MainActivity : AppCompatActivity() {

    private val baseUrl = "https://reanime.cz/"

    private lateinit var rootLayout: FrameLayout
    private lateinit var webView: WebView
    private lateinit var subtitleTextView: TextView
    private lateinit var toggleBtn: Button
    private lateinit var panelContainer: LinearLayout
    private lateinit var statusTextView: TextView
    private lateinit var apiKeyInput: EditText
    private lateinit var anissiaQueryInput: EditText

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
    private var fontSizeSp: Float = 18f
    private var verticalMarginPx: Int = 120

    private var cues: List<SubtitleCue> = emptyList()
    private var currentTitle: String = ""
    private var currentEpisodeNum: Int = 1
    private var translateJob: Job? = null

    // iframe 내부 플레이어가 네트워크로 불러오는 .vtt/.srt 자막 URL 및 본문 자동 수집 저장소
    private val capturedTrackUrls = ConcurrentHashMap<String, Long>()
    @Volatile
    private var iframeVideoTimeMs: Long = -1L

    private val mainHandler = Handler(Looper.getMainLooper())
    private val tickRunnable = object : Runnable {
        override fun run() {
            updateSubtitleAtCurrentTime()
            mainHandler.postDelayed(this, 100L)
        }
    }

    private val prefs by lazy {
        getSharedPreferences("reanime_prefs", Context.MODE_PRIVATE)
    }

    private val adKeywords = listOf(
        "doubleclick", "googlesyndication", "adservice", "popads", "popcash",
        "propellerads", "juicyads", "exoclick", "hilltopads", "trafficjunky",
        "clickadu", "mgid", "taboola", "outbrain", "revcontent", "histats",
        "statcounter", "yandex", "adfox", "adserver", "syndication"
    )

    private val filePicker = registerForActivityResult(
        ActivityResultContracts.OpenDocument()
    ) { uri: Uri? ->
        uri?.let { handlePickedSubtitleFile(it) }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            window.attributes.layoutInDisplayCutoutMode =
                WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES
        }

        loadSavedSettings()
        buildUi()
        setupWebView()

        webView.loadUrl(baseUrl)
        mainHandler.post(tickRunnable)
    }

    override fun onDestroy() {
        super.onDestroy()
        mainHandler.removeCallbacks(tickRunnable)
        translateJob?.cancel()
    }

    private fun dp(value: Int): Int =
        (value * resources.displayMetrics.density).roundToInt()

    private fun loadSavedSettings() {
        syncOffsetSec = prefs.getFloat("sync_sec", 0f).toDouble()
        fontSizeSp = prefs.getFloat("font_sp", 18f)
        verticalMarginPx = prefs.getInt("pos_y_px", 120)
    }

    private fun saveSettings() {
        prefs.edit()
            .putFloat("sync_sec", syncOffsetSec.toFloat())
            .putFloat("font_sp", fontSizeSp)
            .putInt("pos_y_px", verticalMarginPx)
            .apply()
    }

    private fun buildUi() {
        rootLayout = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
        }

        webView = WebView(this)
        rootLayout.addView(
            webView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )

        subtitleTextView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setShadowLayer(6f, 0f, 0f, Color.BLACK)
            setBackgroundColor(Color.parseColor("#88000000"))
            setPadding(24, 10, 24, 10)
            gravity = Gravity.CENTER
            textSize = fontSizeSp
            typeface = Typeface.DEFAULT_BOLD
            visibility = View.GONE
        }
        val subParams = FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.WRAP_CONTENT,
            ViewGroup.LayoutParams.WRAP_CONTENT,
            Gravity.TOP or Gravity.CENTER_HORIZONTAL
        ).apply {
            topMargin = verticalMarginPx
            leftMargin = 32
            rightMargin = 32
        }
        rootLayout.addView(subtitleTextView, subParams)

        // 둘째 & 셋째 요구사항: 축소/전체화면에 따라 위치와 크기가 바뀌는 + 버튼
        toggleBtn = Button(this).apply {
            text = "+"
            setPadding(0, 0, 0, 0)
            minimumWidth = 0
            minimumHeight = 0
            setOnClickListener {
                panelContainer.visibility =
                    if (panelContainer.visibility == View.VISIBLE) View.GONE else View.VISIBLE
            }
        }
        rootLayout.addView(toggleBtn)
        applyToggleButtonStyle(fullscreen = false)

        // 첫째 요구사항: 1. 자막 / 2. 싱크·화면 / 3. API 3페이지 분리 레이아웃
        panelContainer = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
            setBackgroundColor(Color.parseColor("#EE141414"))
            setPadding(dp(12), dp(10), dp(12), dp(14))
        }

        // 상단 상태바 + 닫기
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
            setOnClickListener { panelContainer.visibility = View.GONE }
        }
        topHeader.addView(statusTextView)
        topHeader.addView(closePanelBtn)
        panelContainer.addView(topHeader)

        // 1 · 2 · 3 페이지 전환 탭 바
        val tabBar = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            setPadding(0, dp(4), 0, dp(6))
        }
        tab1Btn = tabButton("1. 자막") { selectPage(1) }
        tab2Btn = tabButton("2. 싱크/화면") { selectPage(2) }
        tab3Btn = tabButton("3. API 설정") { selectPage(3) }
        tabBar.addView(tab1Btn)
        tabBar.addView(tab2Btn)
        tabBar.addView(tab3Btn)
        panelContainer.addView(tabBar)

        // [1페이지] 자막 파일 업로드 / 애니시아 자동 자막 / AI 번역 / 자막 끄기
        page1Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
        }
        anissiaQueryInput = EditText(this).apply {
            hint = "애니시아 검색어 (비워두면 자동 제목 변환 검색)"
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 12f
        }
        page1Layout.addView(anissiaQueryInput)

        val row1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row1.addView(weightedBtn("자막(.ass/.srt/.zip)") {
            filePicker.launch(arrayOf("*/*"))
        })
        row1.addView(weightedBtn("애니시아 자동자막") {
            fetchSubtitleFromAnissia()
        })
        page1Layout.addView(row1)

        val row2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        row2.addView(weightedBtn("AI 번역 (영/일 → 한)") {
            startGeminiFallbackTranslation()
        })
        row2.addView(weightedBtn("자막 끄기") {
            cues = emptyList()
            subtitleTextView.text = ""
            subtitleTextView.visibility = View.GONE
            refreshStatusLabel()
        })
        page1Layout.addView(row2)

        // [2페이지] 싱크(-1.0s, -0.1s, +0.1s, +1.0s, 초기화) / 폰트 크기 / 위치 / 초기화
        page2Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
        }
        page2Layout.addView(sectionLabel("싱크 조절"))
        val syncScroll = HorizontalScrollView(this)
        val syncRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        syncRow.addView(miniBtn("-1.0s") { adjustSync(-1.0) })
        syncRow.addView(miniBtn("-0.1s") { adjustSync(-0.1) })
        syncRow.addView(miniBtn("+0.1s") { adjustSync(0.1) })
        syncRow.addView(miniBtn("+1.0s") { adjustSync(1.0) })
        syncRow.addView(miniBtn("싱크 초기화") {
            syncOffsetSec = 0.0
            saveSettings()
            refreshStatusLabel()
        })
        syncScroll.addView(syncRow)
        page2Layout.addView(syncScroll)

        page2Layout.addView(sectionLabel("폰트 크기 & 위치"))
        val styleRow = HorizontalScrollView(this)
        val styleInner = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        styleInner.addView(miniBtn("폰트(-)") {
            fontSizeSp = (fontSizeSp - 2f).coerceAtLeast(10f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        styleInner.addView(miniBtn("폰트(+)") {
            fontSizeSp = (fontSizeSp + 2f).coerceAtMost(42f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        styleInner.addView(miniBtn("폰트 초기화") {
            fontSizeSp = 18f
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        styleInner.addView(miniBtn("위치(▲)") {
            verticalMarginPx = (verticalMarginPx - 24).coerceAtLeast(16)
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        styleInner.addView(miniBtn("위치(▼)") {
            verticalMarginPx = (verticalMarginPx + 24).coerceAtMost(900)
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        styleInner.addView(miniBtn("위치 초기화") {
            verticalMarginPx = 120
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        styleRow.addView(styleInner)
        page2Layout.addView(styleRow)

        // [3페이지] Gemini API 키 설정 및 저장
        page3Layout = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            visibility = View.GONE
        }
        apiKeyInput = EditText(this).apply {
            hint = "Gemini API Key 입력"
            setText(prefs.getString("gemini_api_key", ""))
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 12f
        }
        val saveApiBtn = Button(this).apply {
            text = "API 키 저장"
            setOnClickListener {
                prefs.edit().putString("gemini_api_key", apiKeyInput.text.toString().trim()).apply()
                toast("Gemini API 키가 저장되었습니다.")
            }
        }
        page3Layout.addView(apiKeyInput)
        page3Layout.addView(saveApiBtn)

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
        refreshStatusLabel()
    }

    private fun applyToggleButtonStyle(fullscreen: Boolean) {
        isFullscreenMode = fullscreen
        if (fullscreen) {
            // 셋째 요구사항: 전체화면일 때 시청 방해 안 되도록 테두리 없는 초소형(32dp) 반투명 버튼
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
            // 둘째 요구사항: 축소화면일 때 하단 SETTINGS 탭 바로 앞을 피해서 한 칸 위로(bottomMargin 74dp) 배치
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
    }

    private fun selectPage(page: Int) {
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

    private fun sectionLabel(title: String): TextView = TextView(this).apply {
        text = title
        setTextColor(Color.WHITE)
        textSize = 11f
        setPadding(0, dp(6), 0, dp(2))
    }

    private fun miniBtn(label: String, onClick: () -> Unit): Button = Button(this).apply {
        text = label
        textSize = 11f
        setOnClickListener { onClick() }
    }

    private fun adjustSync(deltaSec: Double) {
        syncOffsetSec = ((syncOffsetSec + deltaSec) * 10.0).roundToInt() / 10.0
        saveSettings()
        refreshStatusLabel()
    }

    private fun applySubtitleMargin() {
        val params = subtitleTextView.layoutParams as FrameLayout.LayoutParams
        params.topMargin = verticalMarginPx
        subtitleTextView.layoutParams = params
    }

    private fun refreshStatusLabel() {
        statusTextView.text =
            "싱크 ${String.format("%+.1fs", syncOffsetSec)} | ${fontSizeSp.toInt()}sp | ${verticalMarginPx}px | 자막 ${cues.size}줄"
    }

    inner class PlayerBridge {
        @JavascriptInterface
        fun onVideoTime(ms: Long) {
            if (ms >= 0L) {
                iframeVideoTimeMs = ms
            }
        }

        @JavascriptInterface
        fun onSubtitleTrackFound(url: String) {
            if (url.startsWith("http")) {
                capturedTrackUrls[url] = System.currentTimeMillis()
            }
        }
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
                capturedTrackUrls.clear()
                iframeVideoTimeMs = -1L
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
                // iframe 플레이어가 요청하는 .vtt / .srt / subtitle 네트워크 URL을 자동 포착
                val lower = url.lowercase()
                if (lower.contains(".vtt") || lower.contains(".srt") || lower.contains("subtitle") || lower.contains("caption")) {
                    capturedTrackUrls[url] = System.currentTimeMillis()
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
            }
        }
    }

    // 동일 출처 iframe까지 재귀 탐색하여 video 재생 시간 및 track URL 수집
    private fun injectAllFramesHook(view: WebView?) {
        val js = """
            (function() {
                function scanDoc(doc) {
                    if (!doc) return;
                    const v = doc.querySelector('video');
                    if (v && window.ReAnimeBridge) {
                        window.ReAnimeBridge.onVideoTime(Math.round((v.currentTime || 0) * 1000));
                    }
                    doc.querySelectorAll('track').forEach(t => {
                        if (t.src && window.ReAnimeBridge) {
                            window.ReAnimeBridge.onSubtitleTrackFound(t.src);
                        }
                    });
                    doc.querySelectorAll('iframe').forEach(f => {
                        try { scanDoc(f.contentDocument); } catch (e) {}
                    });
                }
                if (!window.__reanimeHooked) {
                    window.__reanimeHooked = true;
                    setInterval(() => scanDoc(document), 200);
                }
                scanDoc(document);
            })();
        """.trimIndent()
        view?.evaluateJavascript(js, null)
    }

    private fun extractAnimeMetaFromPage(view: WebView?) {
        val js = """
            (function() {
                const crumbs = Array.from(document.querySelectorAll('nav a, .breadcrumb a, h1, h2'))
                    .map(el => (el.innerText || '').trim())
                    .filter(Boolean);
                const epMatch = document.body.innerText.match(/Episode\s*(\d+)/i);
                return JSON.stringify({
                    title: document.title || '',
                    crumbs: crumbs,
                    ep: epMatch ? parseInt(epMatch[1], 10) : 1
                });
            })();
        """.trimIndent()
        view?.evaluateJavascript(js) { raw ->
            try {
                val cleaned = raw?.trim('"')?.replace("\\\"", "\"")?.replace("\\\\", "\\") ?: return@evaluateJavascript
                val obj = JSONObject(cleaned)
                currentTitle = obj.optString("title")
                currentEpisodeNum = obj.optInt("ep", 1)
            } catch (_: Exception) {
            }
        }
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

    // .ass / .srt / .zip(압축 해제 없이 스트림 파싱) 자막 파일 로드
    private fun handlePickedSubtitleFile(uri: Uri) {
        CoroutineScope(Dispatchers.IO).launch {
            try {
                val inputStream = contentResolver.openInputStream(uri) ?: return@launch
                val name = uri.lastPathSegment?.lowercase().orEmpty()
                val parsed = parseAnySubtitleStream(name, inputStream)
                withContext(Dispatchers.Main) {
                    cues = parsed
                    refreshStatusLabel()
                    toast("자막 ${cues.size}줄 불러옴")
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    toast("자막 파일 파싱 실패: ${e.message}")
                }
            }
        }
    }

    private fun parseAnySubtitleStream(nameLower: String, rawStream: InputStream): List<SubtitleCue> {
        return when {
            nameLower.endsWith(".zip") -> parseZipStream(rawStream)
            nameLower.endsWith(".ass") -> parseAss(rawStream.bufferedReader().readText())
            else -> parseSrtOrVtt(rawStream.bufferedReader().readText())
        }
    }

    private fun parseZipStream(rawStream: InputStream): List<SubtitleCue> {
        ZipInputStream(rawStream).use { zis ->
            var entry = zis.nextEntry
            while (entry != null) {
                if (!entry.isDirectory) {
                    val entryName = entry.name.lowercase()
                    if (entryName.endsWith(".srt") || entryName.endsWith(".ass") || entryName.endsWith(".vtt")) {
                        val content = BufferedReader(InputStreamReader(zis)).readText()
                        return if (entryName.endsWith(".ass")) parseAss(content) else parseSrtOrVtt(content)
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return emptyList()
    }

    // SRT 및 WebVTT(.vtt) 공통 파서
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
            if (text.isNotEmpty()) {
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
            if (cleanText.isNotEmpty()) {
                result.add(SubtitleCue(start, end, cleanText))
            }
        }
        return result
    }

    private fun toMs(h: Long, m: Long, s: Long, ms: Long): Long =
        ((h * 3600) + (m * 60) + s) * 1000 + ms

    // 넷째 요구사항(1): 애니시아 공개 API(api.anissia.net)로 한국어 작품 검색 및 자막 자동 다운로드·적용
    private fun fetchSubtitleFromAnissia() {
        val manualInput = anissiaQueryInput.text.toString().trim()
        val rawEngTitle = currentTitle
            .replace(Regex("""(?i)\b(watch|free|anime|online|sub|dub|episode\s*\d+|re:anime)\b"""), "")
            .replace("|", " ")
            .replace("-", " ")
            .trim()

        CoroutineScope(Dispatchers.IO).launch {
            try {
                // 1) 사용자가 한국어 검색어를 입력했으면 우선 사용, 비어있으면 영문 제목을 애니시아 검색어로 정제(또는 Gemini로 한국어 제목 변환)
                var searchKeyword = manualInput.ifBlank { simplifyTitleForAnissia(rawEngTitle) }
                val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
                if (manualInput.isBlank() && apiKey.isNotBlank() && rawEngTitle.isNotBlank()) {
                    val korTitle = translateTitleToKoreanForAnissia(apiKey, rawEngTitle)
                    if (!korTitle.isNullOrBlank()) {
                        searchKeyword = korTitle
                    }
                }

                if (searchKeyword.isBlank()) {
                    withContext(Dispatchers.Main) {
                        toast("검색할 작품명을 찾지 못했습니다. 위 입력칸에 한국어 제목을 적어주세요.")
                    }
                    return@launch
                }

                withContext(Dispatchers.Main) {
                    statusTextView.text = "애니시아 검색 중: $searchKeyword (${currentEpisodeNum}화)"
                }

                val encoded = URLEncoder.encode(searchKeyword, "UTF-8")
                val listUrl = URL("https://api.anissia.net/anime/list/0?q=$encoded")
                val conn = listUrl.openConnection() as HttpURLConnection
                conn.setRequestProperty("User-Agent", "Mozilla/5.0")
                conn.connectTimeout = 8000
                conn.readTimeout = 8000
                val listJson = JSONObject(conn.inputStream.bufferedReader().readText())
                conn.disconnect()

                val contentArr = listJson.optJSONObject("data")?.optJSONArray("content")
                if (contentArr == null || contentArr.length() == 0) {
                    withContext(Dispatchers.Main) {
                        toast("애니시아에서 '$searchKeyword' 작품을 찾지 못했습니다.")
                    }
                    return@launch
                }

                val animeNo = contentArr.getJSONObject(0).optInt("animeNo", -1)
                val matchedSubject = contentArr.getJSONObject(0).optString("subject", searchKeyword)

                val capUrl = URL("https://api.anissia.net/anime/caption/animeNo/$animeNo")
                val capConn = capUrl.openConnection() as HttpURLConnection
                capConn.setRequestProperty("User-Agent", "Mozilla/5.0")
                capConn.connectTimeout = 8000
                capConn.readTimeout = 8000
                val capJson = JSONObject(capConn.inputStream.bufferedReader().readText())
                capConn.disconnect()

                val captions = capJson.optJSONArray("data") ?: JSONArray()
                var targetDownloadUrl = ""
                for (i in 0 until captions.length()) {
                    val item = captions.getJSONObject(i)
                    val epStr = item.optString("episode", "")
                    val epNum = Regex("""\d+""").find(epStr)?.value?.toIntOrNull()
                    val website = item.optString("website", "")
                    if (website.startsWith("http") && (epNum == currentEpisodeNum || targetDownloadUrl.isEmpty())) {
                        targetDownloadUrl = website
                        if (epNum == currentEpisodeNum) break
                    }
                }

                if (targetDownloadUrl.isBlank()) {
                    withContext(Dispatchers.Main) {
                        toast("애니시아 '$matchedSubject'에 다운로드 가능한 자막 링크가 없습니다.")
                    }
                    return@launch
                }

                // 직접 자막 파일(.ass/.srt/.zip) URL인 경우 즉시 다운로드 및 파싱
                val fileConn = URL(targetDownloadUrl).openConnection() as HttpURLConnection
                fileConn.instanceFollowRedirects = true
                fileConn.setRequestProperty("User-Agent", "Mozilla/5.0")
                fileConn.connectTimeout = 10000
                fileConn.readTimeout = 10000
                val contentType = fileConn.contentType.orEmpty().lowercase()
                val lowerUrl = targetDownloadUrl.lowercase()

                if (!contentType.contains("text/html") || lowerUrl.endsWith(".ass") || lowerUrl.endsWith(".srt") || lowerUrl.endsWith(".zip")) {
                    val parsed = parseAnySubtitleStream(lowerUrl, fileConn.inputStream)
                    fileConn.disconnect()
                    if (parsed.isNotEmpty()) {
                        withContext(Dispatchers.Main) {
                            cues = parsed
                            refreshStatusLabel()
                            toast("애니시아 자막 자동 적용 완료: $matchedSubject (${cues.size}줄)")
                        }
                        return@launch
                    }
                } else {
                    fileConn.disconnect()
                }

                withContext(Dispatchers.Main) {
                    toast("애니시아 '$matchedSubject' 자막은 제작자 블로그 링크 형태입니다. 파일 다운 후 업로드해 주세요.")
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    toast("애니시아 조회 오류: ${e.message}")
                }
            }
        }
    }

    private fun simplifyTitleForAnissia(raw: String): String {
        return raw.split(" ").filter { it.length > 2 }.take(3).joinToString(" ")
    }

    private fun translateTitleToKoreanForAnissia(apiKey: String, engTitle: String): String? {
        val prompt = "다음 애니메이션 영문 제목의 공식 한국어 제목만 한 줄로 출력하세요(부제/설명 금지): $engTitle"
        return callGeminiWithFallback(apiKey, listOf("gemini-2.5-flash", "gemini-2.5-flash-lite"), prompt)
            ?.lines()?.firstOrNull()?.trim()
    }

    // 넷째 요구사항(2): iframe 네트워크로 포착된 .vtt/.srt 자막 URL을 직접 내려받아 Gemini API로 한국어 번역
    private fun startGeminiFallbackTranslation() {
        val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
        if (apiKey.isBlank()) {
            toast("3. API 설정 탭에서 먼저 Gemini API 키를 입력하고 저장해 주세요.")
            return
        }

        translateJob?.cancel()
        translateJob = CoroutineScope(Dispatchers.IO).launch {
            withContext(Dispatchers.Main) {
                statusTextView.text = "플레이어 자막 트랙(.vtt/.srt) 탐색 중..."
            }

            // 네트워크 인터셉터에서 포착된 자막 URL 중 영어(메인) 우선, 없으면 일어(서브), 그 외 순으로 선택
            val urls = capturedTrackUrls.keys.toList()
            val selectedUrl = urls.firstOrNull { Regex("""(?i)(eng|english|_en\.|-en\.|/en/)""").containsMatchIn(it) }
                ?: urls.firstOrNull { Regex("""(?i)(jpn|jap|japanese|_ja\.|_jp\.|-ja\.)""").containsMatchIn(it) }
                ?: urls.firstOrNull { it.lowercase().endsWith(".vtt") || it.lowercase().endsWith(".srt") }
                ?: urls.firstOrNull()

            if (selectedUrl == null) {
                withContext(Dispatchers.Main) {
                    toast("플레이어 자막 트랙을 아직 못 잡았습니다. 영상을 2~3초 재생한 뒤 다시 눌러주세요.")
                }
                return@launch
            }

            try {
                val conn = URL(selectedUrl).openConnection() as HttpURLConnection
                conn.setRequestProperty("User-Agent", "Mozilla/5.0")
                conn.setRequestProperty("Referer", baseUrl)
                conn.connectTimeout = 10000
                conn.readTimeout = 15000
                val rawSubText = conn.inputStream.bufferedReader().readText()
                conn.disconnect()

                val extracted = if (selectedUrl.lowercase().endsWith(".ass")) {
                    parseAss(rawSubText)
                } else {
                    parseSrtOrVtt(rawSubText)
                }

                if (extracted.isEmpty()) {
                    withContext(Dispatchers.Main) {
                        toast("포착된 트랙에서 대사 줄을 파싱하지 못했습니다.")
                    }
                    return@launch
                }

                translateCuesWithGemini(apiKey, extracted)
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    toast("자막 트랙 다운로드 실패: ${e.message}")
                }
            }
        }
    }

    private suspend fun translateCuesWithGemini(apiKey: String, sourceCues: List<SubtitleCue>) {
        val translatedAll = mutableListOf<SubtitleCue>()
        val chunkSize = 25
        val total = sourceCues.size
        val models = listOf("gemini-2.5-flash", "gemini-2.5-flash-lite")

        var i = 0
        while (i < total) {
            val chunk = sourceCues.subList(i, (i + chunkSize).coerceAtMost(total))
            val linesPayload = chunk.mapIndexed { idx, cue -> "${idx + 1}|${cue.text.replace("\n", " ")}" }
                .joinToString("\n")

            val prompt = """
                다음 영어 또는 일본어 애니메이션 자막을 자연스러운 한국어로 번역해 주세요.
                일본어 인명은 반드시 '성 + 이름' 순서로 표기하고, 입력된 번호(1|...) 형식을 유지해 번역된 줄만 출력하세요.
                $linesPayload
            """.trimIndent()

            val translatedText = callGeminiWithFallback(apiKey, models, prompt)
            if (translatedText == null) {
                withContext(Dispatchers.Main) {
                    toast("Gemini API 번역 중 오류가 발생했습니다. API 키 또는 한도를 확인하세요.")
                }
                return
            }

            val outLines = translatedText.lines().filter { it.isNotBlank() }
            chunk.forEachIndexed { idx, original ->
                val candidate = outLines.getOrNull(idx)
                    ?.replace(Regex("""^\s*\d+\s*\|\s*"""), "")
                    ?.trim()
                    .orEmpty()
                translatedAll.add(
                    original.copy(text = if (candidate.isNotEmpty()) candidate else original.text)
                )
            }

            i += chunk.size
            val pct = ((i.toFloat() / total) * 100).toInt().coerceAtMost(100)
            withContext(Dispatchers.Main) {
                statusTextView.text = "AI 자막 번역 진행률: $pct% ($i/$total)"
            }
        }

        withContext(Dispatchers.Main) {
            cues = translatedAll
            refreshStatusLabel()
            toast("한국어 AI 자막 번역 완료 (${cues.size}줄)")
        }
    }

    private fun callGeminiWithFallback(apiKey: String, models: List<String>, prompt: String): String? {
        for (model in models) {
            try {
                val url = URL("https://generativelanguage.googleapis.com/v1beta/models/$model:generateContent?key=$apiKey")
                val conn = url.openConnection() as HttpURLConnection
                conn.requestMethod = "POST"
                conn.setRequestProperty("Content-Type", "application/json; charset=UTF-8")
                conn.doOutput = true
                conn.connectTimeout = 10000
                conn.readTimeout = 20000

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

                if (conn.responseCode == 200) {
                    val resJson = JSONObject(conn.inputStream.bufferedReader().readText())
                    val text = resJson.optJSONArray("candidates")
                        ?.optJSONObject(0)
                        ?.optJSONObject("content")
                        ?.optJSONArray("parts")
                        ?.optJSONObject(0)
                        ?.optString("text")
                    conn.disconnect()
                    if (!text.isNullOrBlank()) return text
                } else {
                    conn.disconnect()
                }
            } catch (_: Exception) {
            }
        }
        return null
    }

    private fun updateSubtitleAtCurrentTime() {
        if (cues.isEmpty()) {
            if (subtitleTextView.visibility != View.GONE) {
                subtitleTextView.visibility = View.GONE
            }
            return
        }

        // 1순위: iframe 브릿지에서 보고된 video.currentTime 사용, 2순위: 최상위 document의 video 탐색
        if (iframeVideoTimeMs >= 0L) {
            renderCueForTime(iframeVideoTimeMs)
            return
        }

        val js = """
            (function() {
                const v = document.querySelector('video');
                return v ? Math.round((v.currentTime || 0) * 1000) : -1;
            })();
        """.trimIndent()

        webView.evaluateJavascript(js) { res ->
            val videoMs = res?.toLongOrNull() ?: -1L
            if (videoMs >= 0L) {
                renderCueForTime(videoMs)
            }
        }
    }

    private fun renderCueForTime(videoMs: Long) {
        val adjustedMs = videoMs + (syncOffsetSec * 1000.0).toLong()
        val active = cues.firstOrNull { adjustedMs in it.startMs..it.endMs }
        if (active != null) {
            subtitleTextView.text = active.text
            subtitleTextView.visibility = View.VISIBLE
        } else {
            subtitleTextView.visibility = View.GONE
        }
    }

    private fun toast(msg: String) {
        Toast.makeText(this, msg, Toast.LENGTH_SHORT).show()
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (panelContainer.visibility == View.VISIBLE) {
            panelContainer.visibility = View.GONE
        } else if (customView != null) {
            webView.webChromeClient?.onHideCustomView()
        } else if (webView.canGoBack()) {
            webView.goBack()
        } else {
            super.onBackPressed()
        }
    }
}
