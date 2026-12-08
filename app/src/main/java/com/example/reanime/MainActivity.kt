package com.example.reanime

import android.annotation.SuppressLint
import android.app.Activity
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
import android.content.pm.ActivityInfo
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.text.InputType
import android.util.TypedValue
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.webkit.ConsoleMessage
import android.webkit.JavascriptInterface
import android.webkit.PermissionRequest
import android.webkit.ValueCallback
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
import android.widget.ScrollView
import android.widget.TextView
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedReader
import java.io.ByteArrayInputStream
import java.io.InputStream
import java.io.OutputStreamWriter
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.nio.charset.Charset
import java.util.Locale
import java.util.concurrent.Executors
import java.util.regex.Pattern
import java.util.zip.ZipInputStream

class MainActivity : AppCompatActivity() {

    companion object {
        private const val HOME_URL = "https://reanime.cz/"
        private const val ANISSIA_HOME_URL = "https://anissia.net/"
        private const val PREFS_NAME = "reanime_prefs"
        private const val KEY_GEMINI_API_KEY = "gemini_api_key"
        private const val KEY_SYNC_OFFSET_MS = "sync_offset_ms"
        private const val KEY_SUBTITLE_SIZE_SP = "subtitle_size_sp"
        private const val KEY_SUBTITLE_BOTTOM_DP = "subtitle_bottom_dp"

        private val TRANSLATE_MODELS = listOf(
            "gemini-3-flash-preview",
            "gemini-3.1-flash-lite-preview",
            "gemma-4-31b-it"
        )

        private val AD_HOSTS = setOf(
            "doubleclick.net",
            "googlesyndication.com",
            "googleadservices.com",
            "adservice.google.com",
            "popads.net",
            "popcash.net",
            "propellerads.com",
            "exoclick.com",
            "juicyads.com",
            "trafficjunky.com",
            "yllix.com",
            "hilltopads.net",
            "clickadu.com",
            "revcontent.com",
            "mgid.com",
            "taboola.com",
            "outbrain.com"
        )
    }

    data class SubtitleCue(
        val startMs: Long,
        val endMs: Long,
        val text: String
    )

    private lateinit var prefs: SharedPreferences
    private lateinit var rootContainer: FrameLayout
    private lateinit var webView: WebView
    private lateinit var customFullscreenContainer: FrameLayout
    private var customFullscreenView: View? = null
    private var customFullscreenCallback: WebChromeClient.CustomViewCallback? = null

    private lateinit var subtitleTextView: TextView
    private lateinit var fabToggleButton: Button
    private lateinit var controlPanelScroll: ScrollView
    private lateinit var statusBannerView: TextView
    private lateinit var syncValueView: TextView
    private lateinit var sizeValueView: TextView
    private lateinit var posValueView: TextView
    private lateinit var progressView: TextView
    private lateinit var apiKeyInput: EditText
    private lateinit var searchQueryInput: EditText

    private var filePathCallback: ValueCallback<Array<Uri>>? = null
    private val bgExecutor = Executors.newCachedThreadPool()
    private val mainHandler = Handler(Looper.getMainLooper())

    private val activeSubtitleCues = mutableListOf<SubtitleCue>()
    private var lastLoadedRawCues = mutableListOf<SubtitleCue>()
    private var subtitleEnabled: Boolean = false
    private var syncOffsetMs: Long = 0L
    private var subtitleSizeSp: Float = 18f
    private var subtitleBottomDp: Int = 56
    private var lastRenderedSubtitle: String = ""

    private var isPanelExpanded: Boolean = false
    private var isFullscreenMode: Boolean = false
    private var isTranslating: Boolean = false
    private var currentVideoPosMs: Long = 0L

    private val subtitlePickLauncher =
        registerForActivityResult(ActivityResultContracts.GetContent()) { uri: Uri? ->
            if (uri != null) {
                handlePickedSubtitleUri(uri)
            }
        }

    private val webFileChooserLauncher =
        registerForActivityResult(ActivityResultContracts.StartActivityForResult()) { result ->
            val callback = filePathCallback
            filePathCallback = null
            if (callback == null) return@registerForActivityResult

            if (result.resultCode == Activity.RESULT_OK && result.data != null) {
                val clipData = result.data?.clipData
                val singleUri = result.data?.data
                when {
                    clipData != null && clipData.itemCount > 0 -> {
                        val uris = Array(clipData.itemCount) { idx -> clipData.getItemAt(idx).uri }
                        callback.onReceiveValue(uris)
                    }
                    singleUri != null -> callback.onReceiveValue(arrayOf(singleUri))
                    else -> callback.onReceiveValue(null)
                }
            } else {
                callback.onReceiveValue(null)
            }
        }

    private val playbackTickRunnable = object : Runnable {
        override fun run() {
            queryWebVideoPositionAndUpdateSubtitles()
            mainHandler.postDelayed(this, 120L)
        }
    }

    private val hideBannerRunnable = Runnable {
        statusBannerView.visibility = View.GONE
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
        syncOffsetMs = prefs.getLong(KEY_SYNC_OFFSET_MS, 0L)
        subtitleSizeSp = prefs.getFloat(KEY_SUBTITLE_SIZE_SP, 18f)
        subtitleBottomDp = prefs.getInt(KEY_SUBTITLE_BOTTOM_DP, 56)

        configureWindowCutoutAndBars()
        buildUiHierarchy()
        setupWebView()
        applySubtitleAppearance()
        refreshLabels()

        webView.loadUrl(HOME_URL)
        mainHandler.post(playbackTickRunnable)
    }

    private fun configureWindowCutoutAndBars() {
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            window.attributes.layoutInDisplayCutoutMode =
                WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES
        }
        applySystemBarsForFullscreen(false)
    }

    private fun applySystemBarsForFullscreen(fullscreen: Boolean) {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            window.setDecorFitsSystemWindows(!fullscreen)
            val controller = window.insetsController
            if (controller != null) {
                if (fullscreen) {
                    controller.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                    controller.systemBarsBehavior =
                        WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
                } else {
                    controller.show(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                }
            }
        } else {
            @Suppress("DEPRECATION")
            val flags = if (fullscreen) {
                View.SYSTEM_UI_FLAG_FULLSCREEN or
                    View.SYSTEM_UI_FLAG_HIDE_NAVIGATION or
                    View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY or
                    View.SYSTEM_UI_FLAG_LAYOUT_FULLSCREEN or
                    View.SYSTEM_UI_FLAG_LAYOUT_HIDE_NAVIGATION
            } else {
                View.SYSTEM_UI_FLAG_LAYOUT_STABLE
            }
            @Suppress("DEPRECATION")
            window.decorView.systemUiVisibility = flags
        }
    }

    private fun dp(value: Int): Int =
        TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_DIP, value.toFloat(), resources.displayMetrics).toInt()

    private fun buildUiHierarchy() {
        rootContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
            layoutParams = ViewGroup.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        }

        webView = WebView(this).apply {
            layoutParams = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        }
        rootContainer.addView(webView)

        customFullscreenContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.BLACK)
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        }
        rootContainer.addView(customFullscreenContainer)

        subtitleTextView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setShadowLayer(6f, 2f, 2f, Color.BLACK)
            setBackgroundColor(Color.parseColor("#99000000"))
            setPadding(dp(14), dp(6), dp(14), dp(6))
            gravity = Gravity.CENTER
            textAlignment = View.TEXT_ALIGNMENT_CENTER
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            ).apply {
                bottomMargin = dp(subtitleBottomDp)
                leftMargin = dp(20)
                rightMargin = dp(20)
            }
        }
        rootContainer.addView(subtitleTextView)

        statusBannerView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
            setBackgroundColor(Color.parseColor("#DD111827"))
            setPadding(dp(12), dp(6), dp(12), dp(6))
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.MATCH_PARENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.TOP
            )
        }
        rootContainer.addView(statusBannerView)

        fabToggleButton = Button(this).apply {
            text = "+"
            setTextColor(Color.WHITE)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 24f)
            typeface = Typeface.DEFAULT_BOLD
            background = GradientDrawable().apply {
                shape = GradientDrawable.OVAL
                setColor(Color.parseColor("#CC1F2937"))
            }
            layoutParams = FrameLayout.LayoutParams(dp(60), dp(60), Gravity.BOTTOM or Gravity.END).apply {
                rightMargin = dp(18)
                bottomMargin = dp(18)
            }
        }
        rootContainer.addView(fabToggleButton)

        val panelInner = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#F0111827"))
            setPadding(dp(14), dp(14), dp(14), dp(14))
        }

        panelInner.addView(sectionTitle("자막"))
        val subRow1 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val btnPickSub = actionButton("자막파일(.ass/.srt/.zip)")
        val btnSubOff = actionButton("자막 끄기")
        subRow1.addView(btnPickSub)
        subRow1.addView(spacer(dp(8)))
        subRow1.addView(btnSubOff)
        panelInner.addView(subRow1)

        panelInner.addView(spacer(dp(8)))
        searchQueryInput = EditText(this).apply {
            hint = "애니 제목 검색 (한글/영문)"
            setTextColor(Color.WHITE)
            setHintTextColor(Color.parseColor("#9CA3AF"))
            setBackgroundColor(Color.parseColor("#1F2937"))
            setPadding(dp(10), dp(8), dp(10), dp(8))
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f)
            singleLine = true
        }
        panelInner.addView(searchQueryInput)

        panelInner.addView(spacer(dp(6)))
        val subRow2 = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val btnSearchAnissia = actionButton("애니시아 검색")
        val btnAiTranslate = actionButton("AI 한국어 번역")
        subRow2.addView(btnSearchAnissia)
        subRow2.addView(spacer(dp(8)))
        subRow2.addView(btnAiTranslate)
        panelInner.addView(subRow2)

        progressView = TextView(this).apply {
            text = "번역 대기 중 (0%)"
            setTextColor(Color.parseColor("#93C5FD"))
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
            setPadding(0, dp(6), 0, dp(4))
        }
        panelInner.addView(progressView)

        panelInner.addView(sectionTitle("싱크"))
        syncValueView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
        }
        panelInner.addView(syncValueView)

        val syncScroll = HorizontalScrollView(this).apply { isHorizontalScrollBarEnabled = false }
        val syncRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val btnSyncMinus10 = actionButton("-1.0s")
        val btnSyncMinus01 = actionButton("-0.1s")
        val btnSyncPlus01 = actionButton("+0.1s")
        val btnSyncPlus10 = actionButton("+1.0s")
        val btnSyncReset = actionButton("싱크 초기화")
        listOf(btnSyncMinus10, btnSyncMinus01, btnSyncPlus01, btnSyncPlus10, btnSyncReset).forEach {
            syncRow.addView(it)
            syncRow.addView(spacer(dp(6)))
        }
        syncScroll.addView(syncRow)
        panelInner.addView(syncScroll)

        panelInner.addView(spacer(dp(6)))
        sizeValueView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
        }
        panelInner.addView(sizeValueView)
        val sizeRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val btnSizeDown = actionButton("글자 작게")
        val btnSizeUp = actionButton("글자 크게")
        sizeRow.addView(btnSizeDown)
        sizeRow.addView(spacer(dp(8)))
        sizeRow.addView(btnSizeUp)
        panelInner.addView(sizeRow)

        panelInner.addView(spacer(dp(6)))
        posValueView = TextView(this).apply {
            setTextColor(Color.WHITE)
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
        }
        panelInner.addView(posValueView)
        val posRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        val btnPosUp = actionButton("위치 위로")
        val btnPosDown = actionButton("위치 아래로")
        val btnPosReset = actionButton("기본값 복원")
        posRow.addView(btnPosUp)
        posRow.addView(spacer(dp(6)))
        posRow.addView(btnPosDown)
        posRow.addView(spacer(dp(6)))
        posRow.addView(btnPosReset)
        panelInner.addView(posRow)

        panelInner.addView(sectionTitle("API"))
        apiKeyInput = EditText(this).apply {
            hint = "Gemini API Key 입력"
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
            setText(prefs.getString(KEY_GEMINI_API_KEY, "") ?: "")
            setTextColor(Color.WHITE)
            setHintTextColor(Color.parseColor("#9CA3AF"))
            setBackgroundColor(Color.parseColor("#1F2937"))
            setPadding(dp(10), dp(8), dp(10), dp(8))
            setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f)
            singleLine = true
        }
        panelInner.addView(apiKeyInput)

        panelInner.addView(spacer(dp(6)))
        val btnSaveApi = actionButton("API 키 저장")
        panelInner.addView(btnSaveApi)

        controlPanelScroll = ScrollView(this).apply {
            visibility = View.GONE
            layoutParams = FrameLayout.LayoutParams(
                dp(320),
                dp(380),
                Gravity.BOTTOM or Gravity.END
            ).apply {
                rightMargin = dp(18)
                bottomMargin = dp(86)
            }
            addView(panelInner)
        }
        rootContainer.addView(controlPanelScroll)

        setContentView(rootContainer)

        fabToggleButton.setOnClickListener { toggleControlPanel() }
        btnPickSub.setOnClickListener { subtitlePickLauncher.launch("*/*") }
        btnSubOff.setOnClickListener { disableAllSubtitles() }
        btnSearchAnissia.setOnClickListener { searchAnissiaByQuery(searchQueryInput.text.toString().trim()) }
        btnAiTranslate.setOnClickListener { startAiTranslationForCurrentSubtitles() }

        btnSyncMinus10.setOnClickListener { adjustSyncOffset(-1000L) }
        btnSyncMinus01.setOnClickListener { adjustSyncOffset(-100L) }
        btnSyncPlus01.setOnClickListener { adjustSyncOffset(100L) }
        btnSyncPlus10.setOnClickListener { adjustSyncOffset(1000L) }
        btnSyncReset.setOnClickListener { resetSyncOffset() }

        btnSizeDown.setOnClickListener { updateSubtitleSize(subtitleSizeSp - 2f) }
        btnSizeUp.setOnClickListener { updateSubtitleSize(subtitleSizeSp + 2f) }
        btnPosUp.setOnClickListener { updateSubtitlePosition(subtitleBottomDp + 16) }
        btnPosDown.setOnClickListener { updateSubtitlePosition(subtitleBottomDp - 16) }
        btnPosReset.setOnClickListener { resetSubtitleSyncAndAppearance() }

        btnSaveApi.setOnClickListener {
            val key = apiKeyInput.text.toString().trim()
            prefs.edit().putString(KEY_GEMINI_API_KEY, key).apply()
            showBanner("Gemini API 키가 저장되었습니다.")
        }
    }

    private fun sectionTitle(title: String): TextView = TextView(this).apply {
        text = title
        setTextColor(Color.parseColor("#60A5FA"))
        setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f)
        typeface = Typeface.DEFAULT_BOLD
        setPadding(0, dp(8), 0, dp(4))
    }

    private fun actionButton(label: String): Button = Button(this).apply {
        text = label
        setTextColor(Color.WHITE)
        setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f)
        setBackgroundColor(Color.parseColor("#2563EB"))
        setPadding(dp(10), dp(6), dp(10), dp(6))
        minHeight = 0
        minimumHeight = 0
    }

    private fun spacer(px: Int): View = View(this).apply {
        layoutParams = LinearLayout.LayoutParams(px, px)
    }

    private fun toggleControlPanel() {
        isPanelExpanded = !isPanelExpanded
        controlPanelScroll.visibility = if (isPanelExpanded) View.VISIBLE else View.GONE
        fabToggleButton.text = if (isPanelExpanded) "×" else "+"
        refreshLabels()
    }

    private fun refreshLabels() {
        syncValueView.text = String.format(Locale.US, "현재 싱크: %+.1fs", syncOffsetMs / 1000.0)
        sizeValueView.text = String.format(Locale.US, "글자 크기: %.0fsp", subtitleSizeSp)
        posValueView.text = String.format(Locale.US, "하단 여백: %ddp", subtitleBottomDp)
    }

    private fun showBanner(message: String) {
        runOnUiThread {
            statusBannerView.text = message
            statusBannerView.visibility = View.VISIBLE
            mainHandler.removeCallbacks(hideBannerRunnable)
            mainHandler.postDelayed(hideBannerRunnable, 3500L)
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun setupWebView() {
        webView.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            databaseEnabled = true
            mediaPlaybackRequiresUserGesture = false
            allowFileAccess = true
            allowContentAccess = true
            mixedContentMode = WebSettings.MIXED_CONTENT_COMPATIBILITY_MODE
            userAgentString = userAgentString.replace("; wv", "")
        }

        webView.addJavascriptInterface(BridgeInterface(), "ReanimeBridge")

        webView.webViewClient = object : WebViewClient() {
            override fun shouldOverrideUrlLoading(view: WebView?, request: WebResourceRequest?): Boolean {
                val url = request?.url?.toString() ?: return false
                val host = Uri.parse(url).host?.lowercase(Locale.US) ?: ""
                if (url.startsWith("http://") || url.startsWith("https://")) {
                    if (AD_HOSTS.any { host == it || host.endsWith(".$it") }) {
                        return true
                    }
                    return false
                }
                return true
            }

            override fun shouldInterceptRequest(view: WebView?, request: WebResourceRequest?): WebResourceResponse? {
                val host = request?.url?.host?.lowercase(Locale.US) ?: ""
                if (AD_HOSTS.any { host == it || host.endsWith(".$it") }) {
                    return WebResourceResponse("text/plain", "UTF-8", ByteArrayInputStream(ByteArray(0)))
                }
                return super.shouldInterceptRequest(view, request)
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                injectVideoTimeReporter()
            }
        }

        webView.webChromeClient = object : WebChromeClient() {
            override fun onConsoleMessage(consoleMessage: ConsoleMessage?): Boolean = true

            override fun onPermissionRequest(request: PermissionRequest?) {
                request?.grant(request.resources)
            }

            override fun onShowFileChooser(
                webView: WebView?,
                filePathCallback: ValueCallback<Array<Uri>>?,
                fileChooserParams: FileChooserParams?
            ): Boolean {
                this@MainActivity.filePathCallback?.onReceiveValue(null)
                this@MainActivity.filePathCallback = filePathCallback
                val intent = fileChooserParams?.createIntent() ?: Intent(Intent.ACTION_GET_CONTENT).apply {
                    type = "*/*"
                }
                webFileChooserLauncher.launch(intent)
                return true
            }

            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (customFullscreenView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                customFullscreenView = view
                customFullscreenCallback = callback
                isFullscreenMode = true

                customFullscreenContainer.removeAllViews()
                customFullscreenContainer.addView(
                    view,
                    FrameLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.MATCH_PARENT
                    )
                )
                customFullscreenContainer.visibility = View.VISIBLE
                webView.visibility = View.GONE
                fabToggleButton.setBackgroundColor(Color.TRANSPARENT)

                requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE
                applySystemBarsForFullscreen(true)
                ensureSubtitleAboveFullscreen()
            }

            override fun onHideCustomView() {
                exitCustomFullscreen()
            }
        }
    }

    private fun exitCustomFullscreen() {
        if (!isFullscreenMode && customFullscreenView == null) return
        isFullscreenMode = false
        customFullscreenContainer.removeAllViews()
        customFullscreenContainer.visibility = View.GONE
        webView.visibility = View.VISIBLE
        customFullscreenView = null
        customFullscreenCallback?.onCustomViewHidden()
        customFullscreenCallback = null

        fabToggleButton.background = GradientDrawable().apply {
            shape = GradientDrawable.OVAL
            setColor(Color.parseColor("#CC1F2937"))
        }
        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED
        applySystemBarsForFullscreen(false)
        ensureSubtitleAboveFullscreen()
    }

    private fun ensureSubtitleAboveFullscreen() {
        runOnUiThread {
            subtitleTextView.bringToFront()
            if (isPanelExpanded) controlPanelScroll.bringToFront()
            fabToggleButton.bringToFront()
            statusBannerView.bringToFront()
            lastRenderedSubtitle = ""
            updateSubtitleAtPosition(currentVideoPosMs)
        }
    }

    private fun injectVideoTimeReporter() {
        val js = """
            (function() {
                if (window.__reanimeHooked) return;
                window.__reanimeHooked = true;
                function report() {
                    try {
                        var v = document.querySelector('video');
                        if (v && !isNaN(v.currentTime)) {
                            window.ReanimeBridge.onVideoTimeMs(Math.floor(v.currentTime * 1000));
                        }
                    } catch (e) {}
                }
                setInterval(report, 150);
                document.addEventListener('timeupdate', report, true);
            })();
        """.trimIndent()
        webView.evaluateJavascript(js, null)
    }

    private fun queryWebVideoPositionAndUpdateSubtitles() {
        if (::webView.isInitialized) {
            webView.evaluateJavascript(
                "(function(){var v=document.querySelector('video'); return v && !isNaN(v.currentTime) ? Math.floor(v.currentTime*1000) : -1;})()"
            ) { raw ->
                val parsed = raw?.trim()?.trim('"')?.toLongOrNull()
                if (parsed != null && parsed >= 0L) {
                    currentVideoPosMs = parsed
                }
                updateSubtitleAtPosition(currentVideoPosMs)
            }
        } else {
            updateSubtitleAtPosition(currentVideoPosMs)
        }
    }

    inner class BridgeInterface {
        @JavascriptInterface
        fun onVideoTimeMs(ms: Long) {
            if (ms >= 0L) {
                currentVideoPosMs = ms
                runOnUiThread {
                    updateSubtitleAtPosition(currentVideoPosMs)
                }
            }
        }
    }

    private fun setSingleActiveSubtitles(cues: List<SubtitleCue>, enable: Boolean) {
        runOnUiThread {
            activeSubtitleCues.clear()
            activeSubtitleCues.addAll(cues)
            subtitleEnabled = enable && activeSubtitleCues.isNotEmpty()
            lastRenderedSubtitle = ""
            applySubtitleAppearance()
            updateSubtitleAtPosition(currentVideoPosMs)
        }
    }

    private fun disableAllSubtitles() {
        runOnUiThread {
            subtitleEnabled = false
            activeSubtitleCues.clear()
            lastRenderedSubtitle = ""
            subtitleTextView.text = ""
            subtitleTextView.visibility = View.GONE
            showBanner("자막이 꺼졌습니다.")
        }
    }

    private fun adjustSyncOffset(deltaMs: Long) {
        syncOffsetMs += deltaMs
        prefs.edit().putLong(KEY_SYNC_OFFSET_MS, syncOffsetMs).apply()
        lastRenderedSubtitle = ""
        refreshLabels()
        updateSubtitleAtPosition(currentVideoPosMs)
    }

    private fun resetSyncOffset() {
        syncOffsetMs = 0L
        prefs.edit().putLong(KEY_SYNC_OFFSET_MS, 0L).apply()
        lastRenderedSubtitle = ""
        refreshLabels()
        updateSubtitleAtPosition(currentVideoPosMs)
    }

    private fun updateSubtitleSize(newSp: Float) {
        subtitleSizeSp = newSp.coerceIn(12f, 36f)
        prefs.edit().putFloat(KEY_SUBTITLE_SIZE_SP, subtitleSizeSp).apply()
        applySubtitleAppearance()
        refreshLabels()
    }

    private fun updateSubtitlePosition(newBottomDp: Int) {
        subtitleBottomDp = newBottomDp.coerceIn(12, 240)
        prefs.edit().putInt(KEY_SUBTITLE_BOTTOM_DP, subtitleBottomDp).apply()
        applySubtitleAppearance()
        refreshLabels()
    }

    private fun resetSubtitleSyncAndAppearance() {
        syncOffsetMs = 0L
        subtitleSizeSp = 18f
        subtitleBottomDp = 56
        prefs.edit()
            .putLong(KEY_SYNC_OFFSET_MS, 0L)
            .putFloat(KEY_SUBTITLE_SIZE_SP, 18f)
            .putInt(KEY_SUBTITLE_BOTTOM_DP, 56)
            .apply()
        lastRenderedSubtitle = ""
        applySubtitleAppearance()
        refreshLabels()
        updateSubtitleAtPosition(currentVideoPosMs)
    }

    private fun applySubtitleAppearance() {
        runOnUiThread {
            subtitleTextView.setTextSize(TypedValue.COMPLEX_UNIT_SP, subtitleSizeSp)
            val lp = (subtitleTextView.layoutParams as? FrameLayout.LayoutParams) ?: FrameLayout.LayoutParams(
                FrameLayout.LayoutParams.WRAP_CONTENT,
                FrameLayout.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            )
            lp.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            lp.bottomMargin = dp(subtitleBottomDp)
            subtitleTextView.layoutParams = lp
            subtitleTextView.bringToFront()
        }
    }

    private fun updateSubtitleAtPosition(posMs: Long) {
        if (!subtitleEnabled || activeSubtitleCues.isEmpty()) {
            runOnUiThread {
                if (subtitleTextView.visibility != View.GONE) {
                    subtitleTextView.text = ""
                    subtitleTextView.visibility = View.GONE
                }
            }
            return
        }

        val effectiveTimeMs = posMs - syncOffsetMs
        val sb = StringBuilder()
        for (cue in activeSubtitleCues) {
            if (effectiveTimeMs >= cue.startMs && effectiveTimeMs <= cue.endMs) {
                val cleaned = cue.text.trim()
                if (cleaned.isNotEmpty()) {
                    if (sb.isNotEmpty()) sb.append("\n")
                    sb.append(cleaned)
                }
            }
        }

        val rendered = sb.toString()
        if (rendered != lastRenderedSubtitle) {
            lastRenderedSubtitle = rendered
            runOnUiThread {
                if (rendered.isEmpty()) {
                    subtitleTextView.text = ""
                    subtitleTextView.visibility = View.GONE
                } else {
                    subtitleTextView.text = rendered
                    subtitleTextView.visibility = View.VISIBLE
                    subtitleTextView.bringToFront()
                }
            }
        }
    }

    private fun handlePickedSubtitleUri(uri: Uri) {
        bgExecutor.execute {
            try {
                val name = (uri.lastPathSegment ?: "").lowercase(Locale.US)
                contentResolver.openInputStream(uri)?.use { input ->
                    val parsed = if (name.endsWith(".zip")) {
                        extractAndParseZipSubtitles(input)
                    } else {
                        val raw = readTextSmart(input)
                        parseSubtitleText(raw, name)
                    }

                    if (parsed.isEmpty()) {
                        showBanner("자막 항목을 찾지 못했습니다.")
                    } else {
                        lastLoadedRawCues = parsed.toMutableList()
                        setSingleActiveSubtitles(parsed, true)
                        showBanner("자막 ${parsed.size}줄 불러오기 완료")
                    }
                }
            } catch (e: Exception) {
                showBanner("자막 읽기 오류: ${e.message}")
            }
        }
    }

    private fun extractAndParseZipSubtitles(zipInput: InputStream): List<SubtitleCue> {
        val zis = ZipInputStream(zipInput)
        val candidates = mutableListOf<Pair<String, String>>()
        var entry = zis.nextEntry
        while (entry != null) {
            if (!entry.isDirectory) {
                val lower = entry.name.lowercase(Locale.US)
                if (lower.endsWith(".ass") || lower.endsWith(".srt") || lower.endsWith(".vtt") || lower.endsWith(".smi")) {
                    val bytes = zis.readBytes()
                    val text = decodeBytesSmart(bytes)
                    candidates.add(lower to text)
                }
            }
            zis.closeEntry()
            entry = zis.nextEntry
        }
        val preferred = candidates.firstOrNull { (n, _) ->
            n.contains("ko") || n.contains("kor") || n.contains("한글")
        } ?: candidates.firstOrNull() ?: return emptyList()

        return parseSubtitleText(preferred.second, preferred.first)
    }

    private fun readTextSmart(input: InputStream): String = decodeBytesSmart(input.readBytes())

    private fun decodeBytesSmart(bytes: ByteArray): String {
        if (bytes.size >= 3 && bytes[0] == 0xEF.toByte() && bytes[1] == 0xBB.toByte() && bytes[2] == 0xBF.toByte()) {
            return String(bytes, 3, bytes.size - 3, Charsets.UTF_8)
        }
        val utf8 = String(bytes, Charsets.UTF_8)
        if (!utf8.contains('\uFFFD')) return utf8
        return try {
            String(bytes, Charset.forName("CP949"))
        } catch (_: Exception) {
            utf8
        }
    }

    private fun parseSubtitleText(raw: String, filenameHint: String): List<SubtitleCue> {
        val normalized = raw.replace("\r\n", "\n").replace("\r", "\n")
        return when {
            filenameHint.endsWith(".ass") || normalized.contains("[Events]") -> parseAss(normalized)
            filenameHint.endsWith(".smi") || normalized.contains("<SYNC", true) -> parseSmi(normalized)
            else -> parseSrtOrVtt(normalized)
        }
    }

    private fun parseAss(content: String): List<SubtitleCue> {
        val cues = mutableListOf<SubtitleCue>()
        var formatFields: List<String>? = null

        for (line in content.lines()) {
            val trimmed = line.trim()
            if (trimmed.startsWith("Format:", true)) {
                formatFields = trimmed.substringAfter(":").split(",").map { it.trim().lowercase(Locale.US) }
            } else if (trimmed.startsWith("Dialogue:", true)) {
                val payload = trimmed.substringAfter(":")
                val fields = formatFields ?: listOf("layer", "start", "end", "style", "name", "marginl", "marginr", "marginv", "effect", "text")
                val parts = payload.split(",", limit = fields.size)
                if (parts.size < 3) continue
                val startIdx = fields.indexOf("start").coerceAtLeast(1)
                val endIdx = fields.indexOf("end").coerceAtLeast(2)
                val textIdx = fields.indexOf("text").coerceAtLeast(parts.lastIndex)

                val startMs = parseAssTimeToMs(parts.getOrNull(startIdx).orEmpty().trim())
                val endMs = parseAssTimeToMs(parts.getOrNull(endIdx).orEmpty().trim())
                val rawText = parts.getOrNull(textIdx).orEmpty()
                val cleanText = rawText
                    .replace(Regex("\\{[^}]*\\}"), "")
                    .replace("\\N", "\n")
                    .replace("\\n", "\n")
                    .replace("\\h", " ")
                    .trim()

                if (startMs >= 0L && endMs >= startMs && cleanText.isNotEmpty()) {
                    cues.add(SubtitleCue(startMs, endMs, cleanText))
                }
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun parseAssTimeToMs(timeStr: String): Long {
        val parts = timeStr.split(":", ".")
        if (parts.size < 4) return -1L
        val h = parts[0].toLongOrNull() ?: return -1L
        val m = parts[1].toLongOrNull() ?: return -1L
        val s = parts[2].toLongOrNull() ?: return -1L
        val cs = parts[3].padEnd(2, '0').take(2).toLongOrNull() ?: return -1L
        return ((h * 3600L) + (m * 60L) + s) * 1000L + (cs * 10L)
    }

    private fun parseSrtOrVtt(content: String): List<SubtitleCue> {
        val cues = mutableListOf<SubtitleCue>()
        val timePattern = Pattern.compile(
            "(\\d{1,2}:)?(\\d{2}):(\\d{2})[,.](\\d{1,3})\\s*-->\\s*(\\d{1,2}:)?(\\d{2}):(\\d{2})[,.](\\d{1,3})"
        )
        val blocks = content.split(Regex("\n\\s*\n"))
        for (block in blocks) {
            val lines = block.lines().map { it.trimEnd() }.filter { it.isNotEmpty() }
            if (lines.isEmpty()) continue
            val timeLineIdx = lines.indexOfFirst { timePattern.matcher(it).find() }
            if (timeLineIdx < 0) continue
            val matcher = timePattern.matcher(lines[timeLineIdx])
            if (!matcher.find()) continue

            val startMs = hmsMsToMs(
                matcher.group(1)?.replace(":", "")?.toLongOrNull() ?: 0L,
                matcher.group(2)?.toLongOrNull() ?: 0L,
                matcher.group(3)?.toLongOrNull() ?: 0L,
                matcher.group(4)?.padEnd(3, '0')?.take(3)?.toLongOrNull() ?: 0L
            )
            val endMs = hmsMsToMs(
                matcher.group(5)?.replace(":", "")?.toLongOrNull() ?: 0L,
                matcher.group(6)?.toLongOrNull() ?: 0L,
                matcher.group(7)?.toLongOrNull() ?: 0L,
                matcher.group(8)?.padEnd(3, '0')?.take(3)?.toLongOrNull() ?: 0L
            )

            val text = lines.drop(timeLineIdx + 1)
                .joinToString("\n")
                .replace(Regex("<[^>]+>"), "")
                .trim()

            if (startMs >= 0L && endMs >= startMs && text.isNotEmpty()) {
                cues.add(SubtitleCue(startMs, endMs, text))
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun parseSmi(content: String): List<SubtitleCue> {
        val syncRegex = Regex("<SYNC\\s+Start=(\\d+)[^>]*>(.*?)(?=(<SYNC|$))", setOf(RegexOption.IGNORE_CASE, RegexOption.DOT_MATCHES_ALL))
        val matches = syncRegex.findAll(content).toList()
        val cues = mutableListOf<SubtitleCue>()
        for (i in matches.indices) {
            val startMs = matches[i].groupValues[1].toLongOrNull() ?: continue
            val nextStartMs = if (i + 1 < matches.size) {
                (matches[i + 1].groupValues[1].toLongOrNull() ?: (startMs + 2000L)).coerceAtLeast(startMs + 500L)
            } else {
                startMs + 2500L
            }
            val body = matches[i].groupValues[2]
                .replace(Regex("<br\\s*/?>", RegexOption.IGNORE_CASE), "\n")
                .replace(Regex("<[^>]+>"), "")
                .replace("&nbsp;", " ", ignoreCase = true)
                .replace("&amp;", "&", ignoreCase = true)
                .replace("&lt;", "<", ignoreCase = true)
                .replace("&gt;", ">", ignoreCase = true)
                .trim()
            if (body.isNotEmpty() && body != "\u00A0") {
                cues.add(SubtitleCue(startMs, nextStartMs, body))
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun hmsMsToMs(h: Long, m: Long, s: Long, ms: Long): Long =
        ((h * 3600L) + (m * 60L) + s) * 1000L + ms

    private fun startAiTranslationForCurrentSubtitles() {
        if (isTranslating) {
            showBanner("이미 AI 번역이 진행 중입니다.")
            return
        }
        val apiKey = (apiKeyInput.text?.toString()?.trim()).orEmpty().ifEmpty {
            prefs.getString(KEY_GEMINI_API_KEY, "")?.trim().orEmpty()
        }
        if (apiKey.isEmpty()) {
            showBanner("API 구획에서 Gemini API 키를 먼저 저장해 주세요.")
            return
        }
        val sourceCues = if (activeSubtitleCues.isNotEmpty()) {
            activeSubtitleCues.toList()
        } else {
            lastLoadedRawCues.toList()
        }
        if (sourceCues.isEmpty()) {
            showBanner("번역할 자막을 먼저 불러오거나 애니시아에서 선택해 주세요.")
            return
        }

        isTranslating = true
        updateProgressLabel(0)
        showBanner("AI 한국어 번역 시작 (${sourceCues.size}줄)")

        bgExecutor.execute {
            try {
                val translatedCues = mutableListOf<SubtitleCue>()
                val batchSize = 20
                val total = sourceCues.size

                var index = 0
                while (index < total) {
                    val endIdx = (index + batchSize).coerceAtMost(total)
                    val batch = sourceCues.subList(index, endIdx)
                    val translatedBatch = translateBatchWithFallback(apiKey, batch.map { it.text })

                    for (i in batch.indices) {
                        val orig = batch[i]
                        val koText = translatedBatch.getOrNull(i)?.trim().orEmpty().ifEmpty { orig.text }
                        translatedCues.add(SubtitleCue(orig.startMs, orig.endMs, koText))
                    }

                    index = endIdx
                    val pct = ((index * 100.0) / total).toInt().coerceIn(0, 99)
                    updateProgressLabel(pct)
                }

                updateProgressLabel(100)
                setSingleActiveSubtitles(translatedCues, true)
                showBanner("AI 한국어 번역 완료 (${translatedCues.size}줄)")
            } catch (e: Exception) {
                showBanner("AI 번역 실패: ${e.message}")
            } finally {
                isTranslating = false
            }
        }
    }

    private fun updateProgressLabel(percent: Int) {
        runOnUiThread {
            progressView.text = "AI 번역 진행률: $percent%"
        }
    }

    private fun translateBatchWithFallback(apiKey: String, lines: List<String>): List<String> {
        var lastError: Exception? = null
        for (model in TRANSLATE_MODELS) {
            try {
                val result = callGeminiTranslateModel(apiKey, model, lines)
                if (result.size == lines.size && result.none { it.isBlank() }) {
                    return result
                }
            } catch (e: Exception) {
                lastError = e
            }
        }
        throw lastError ?: IllegalStateException("모든 번역 모델 응답 실패")
    }

    private fun callGeminiTranslateModel(apiKey: String, model: String, lines: List<String>): List<String> {
        val endpoint = "https://generativelanguage.googleapis.com/v1beta/models/$model:generateContent?key=${URLEncoder.encode(apiKey, "UTF-8")}"
        val inputJsonArray = JSONArray()
        for (line in lines) inputJsonArray.put(line)

        val instruction = """
            Translate the following subtitle lines into natural Korean.
            Keep the exact array length (${lines.size}) and exact order.
            Keep Japanese/foreign character names in surname-first order (성+이름 순서 유지).
            Do not add explanations or markdown fences. Return ONLY a JSON array of strings.
        """.trimIndent()

        val payload = JSONObject()
        val isGemma = model.startsWith("gemma", ignoreCase = true)
        if (isGemma) {
            val contentObj = JSONObject().put(
                "parts",
                JSONArray().put(JSONObject().put("text", "$instruction\n\n${inputJsonArray}"))
            )
            payload.put("contents", JSONArray().put(contentObj))
        } else {
            payload.put(
                "systemInstruction",
                JSONObject().put("parts", JSONArray().put(JSONObject().put("text", instruction)))
            )
            payload.put(
                "contents",
                JSONArray().put(
                    JSONObject().put(
                        "parts",
                        JSONArray().put(JSONObject().put("text", inputJsonArray.toString()))
                    )
                )
            )
            payload.put(
                "generationConfig",
                JSONObject()
                    .put("responseMimeType", "application/json")
                    .put("temperature", 0.2)
            )
        }

        val url = URL(endpoint)
        val conn = (url.openConnection() as HttpURLConnection).apply {
            requestMethod = "POST"
            connectTimeout = 15000
            readTimeout = 30000
            doOutput = true
            setRequestProperty("Content-Type", "application/json; charset=UTF-8")
        }

        try {
            OutputStreamWriter(conn.outputStream, Charsets.UTF_8).use { writer ->
                writer.write(payload.toString())
                writer.flush()
            }

            val code = conn.responseCode
            val stream = if (code in 200..299) conn.inputStream else conn.errorStream
            val body = stream?.bufferedReader(Charsets.UTF_8)?.use(BufferedReader::readText).orEmpty()
            if (code !in 200..299) {
                throw IllegalStateException("HTTP $code ($model):$body")
            }

            val root = JSONObject(body)
            val candidates = root.optJSONArray("candidates") ?: throw IllegalStateException("후보 응답 없음")
            if (candidates.length() == 0) throw IllegalStateException("후보 배열 비어 있음")
            val parts = candidates.getJSONObject(0)
                .optJSONObject("content")
                ?.optJSONArray("parts") ?: throw IllegalStateException("parts 없음")

            val rawText = buildString {
                for (i in 0 until parts.length()) {
                    append(parts.getJSONObject(i).optString("text", ""))
                }
            }.trim()

            return parseJsonStringArray(rawText)
        } finally {
            conn.disconnect()
        }
    }

    private fun parseJsonStringArray(raw: String): List<String> {
        val cleaned = raw
            .removePrefix("```json")
            .removePrefix("```")
            .removeSuffix("```")
            .trim()
        val start = cleaned.indexOf('[')
        val end = cleaned.lastIndexOf(']')
        if (start < 0 || end <= start) {
            throw IllegalStateException("JSON 배열 파싱 실패")
        }
        val arr = JSONArray(cleaned.substring(start, end + 1))
        return List(arr.length()) { idx -> arr.optString(idx, "") }
    }

    private fun searchAnissiaByQuery(query: String) {
        if (query.isEmpty()) {
            showBanner("검색할 애니 제목을 입력해 주세요.")
            return
        }
        showBanner("애니시아 검색 중: $query")
        bgExecutor.execute {
            try {
                val normalizedQuery = normalizeAnimeSearchTerm(query)
                val encoded = URLEncoder.encode(normalizedQuery, "UTF-8")
                val searchUrl = "$ANISSIA_HOME_URL?s=$encoded"
                runOnUiThread {
                    webView.loadUrl(searchUrl)
                    showBanner("애니시아 검색 페이지로 이동했습니다.")
                }
            } catch (e: Exception) {
                showBanner("애니시아 검색 오류: ${e.message}")
            }
        }
    }

    private fun normalizeAnimeSearchTerm(query: String): String {
        val lower = query.lowercase(Locale.KOREA)
        return when {
            lower.contains("슬라임") -> "slime"
            lower.contains("진격") -> "attack on titan"
            lower.contains("나루토") -> "naruto"
            lower.contains("블랙클로버") || lower.contains("블랙 클로버") -> "black clover"
            lower.contains("공의 경계") -> "kara no kyoukai"
            else -> query
        }
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (isFullscreenMode) {
            exitCustomFullscreen()
            return
        }
        if (isPanelExpanded) {
            toggleControlPanel()
            return
        }
        if (::webView.isInitialized && webView.canGoBack()) {
            webView.goBack()
            return
        }
        @Suppress("DEPRECATION")
        super.onBackPressed()
    }

    override fun onDestroy() {
        mainHandler.removeCallbacks(playbackTickRunnable)
        mainHandler.removeCallbacks(hideBannerRunnable)
        bgExecutor.shutdownNow()
        if (::webView.isInitialized) {
            webView.destroy()
        }
        super.onDestroy()
    }
}
