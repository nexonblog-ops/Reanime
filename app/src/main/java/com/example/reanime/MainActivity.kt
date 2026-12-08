package com.example.reanime

import android.annotation.SuppressLint
import android.app.AlertDialog
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
import android.graphics.Bitmap
import android.graphics.Color
import android.graphics.Typeface
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.text.Html
import android.text.InputType
import android.util.Log
import android.util.TypedValue
import android.view.Gravity
import android.view.MotionEvent
import android.view.View
import android.view.ViewGroup
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.webkit.ConsoleMessage
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.PermissionRequest
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebResourceResponse
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.EditText
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.view.ViewCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.updatePadding
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import java.io.BufferedReader
import java.io.ByteArrayInputStream
import java.io.File
import java.io.InputStreamReader
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.nio.charset.Charset
import java.util.Locale
import java.util.UUID
import java.util.concurrent.Executors
import java.util.regex.Pattern
import java.util.zip.ZipInputStream
import org.json.JSONArray
import org.json.JSONObject

class MainActivity : AppCompatActivity() {

    companion object {
        private const val TAG = "ReAnimeMain"
        private const val START_URL = "https://reanime.cz/"
        private const val PREFS_NAME = "reanime_prefs"
        private const val KEY_API_KEY = "gemini_api_key"
        private const val KEY_FONT_SP = "subtitle_font_sp"
        private const val KEY_POS_DP = "subtitle_pos_dp"
        private const val KEY_SAVED_SUBS_JSON = "saved_subtitles_fifo_json"
        private const val KEY_ACTIVE_SUB_ID = "active_saved_subtitle_id"
        private const val MAX_SAVED_SUBS = 10

        private const val GEMINI_ENDPOINT_PREFIX =
            "https://generativelanguage.googleapis.com/v1beta/models/"
        private const val ANISSIA_LIST_URL = "https://api.anissia.net/anime/list/0?q="
        private const val ANISSIA_CAPTION_URL =
            "https://api.anissia.net/anime/caption/animeNo/"
        private const val ANILIST_GRAPHQL_URL = "https://graphql.anilist.co"

        private val GEMINI_TRANSLATE_MODELS = listOf(
            "gemini-3-flash-preview",
            "gemini-3.1-flash-lite-preview",
            "gemma-4-31b-it"
        )

        private val GEMINI_TITLE_FALLBACK_MODELS = listOf(
            "gemini-3.1-flash-lite-preview",
            "gemma-4-31b-it",
            "gemini-3-flash-preview"
        )

        private val AD_HOSTS = setOf(
            "doubleclick.net",
            "googlesyndication.com",
            "googleadservices.com",
            "adservice.google.com",
            "googletagmanager.com",
            "googletagservices.com",
            "scorecardresearch.com",
            "quantserve.com",
            "adnxs.com",
            "criteo.com",
            "taboola.com",
            "outbrain.com",
            "popads.net",
            "popcash.net",
            "propellerads.com",
            "juicyads.com",
            "exoclick.com",
            "trafficjunky.com",
            "revcontent.com",
            "mgid.com",
            "zedo.com",
            "histats.com",
            "shinystat.com",
            "bannersnack.com",
            "ads-twitter.com",
            "analytics.tiktok.com"
        )

        private val AD_URL_PATTERNS = listOf(
            "/ads", "/adserver", "/adframe", "/adview", "/banner", "/banners",
            "/popunder", "/popup", "doubleclick", "googlesyndication",
            "google-analytics", "googletagmanager", "adsystem", "adnxs",
            "criteo", "outbrain", "taboola", "popads", "popcash",
            "propellerads", "exoclick", "juicyads", "histats", "shinystat"
        )

        private val SUBTITLE_LINE_REGEX = Regex(
            """^Dialogue:\s*\d+,(\d+:\d{2}:\d{2}\.\d{2}),(\d+:\d{2}:\d{2}\.\d{2}),([^,]*),([^,]*),\d+,\d+,\d+,([^,]*),(.*)$"""
        )
        private val ASS_TAG_REGEX = Regex("""\{[^}]*\}""")
        private val SRT_TAG_REGEX = Regex("""<[^>]+>""")
    }

    data class SubtitleCue(
        val startMs: Long,
        val endMs: Long,
        val style: String,
        val actor: String,
        val effect: String,
        val rawText: String,
        val plainText: String
    )

    data class ParsedSubtitle(
        val title: String,
        val format: String,
        val cues: List<SubtitleCue>,
        val rawAssContent: String
    )

    data class SavedSubtitleItem(
        val id: String,
        val displayTitle: String,
        val sourceType: String,
        val format: String,
        val cueCount: Int,
        val savedAtMs: Long,
        val filePath: String
    )

    private lateinit var prefs: SharedPreferences
    private val mainHandler = Handler(Looper.getMainLooper())
    private val bgExecutor = Executors.newCachedThreadPool()

    private var webView: WebView? = null
    private lateinit var fullscreenContainer: FrameLayout
    private lateinit var tvNativeSubtitle: TextView
    private lateinit var tvStatusBanner: TextView
    private lateinit var tvLoadedSubInfo: TextView
    private lateinit var tvDetectedSubCount: TextView
    private lateinit var tvSyncOffset: TextView
    private lateinit var tvSubStyleInfo: TextView
    private lateinit var layoutTranslateProgress: LinearLayout
    private lateinit var pbTranslateProgress: ProgressBar
    private lateinit var tvTranslatePercent: TextView
    private lateinit var menuContainer: View
    private lateinit var controlOverlay: View

    private lateinit var btnToggleMenu: View
    private lateinit var btnRecentSubs: View
    private lateinit var btnRetryTranslate: View
    private lateinit var btnClosePanel: View
    private lateinit var btnClearSub: View
    private lateinit var btnAnissiaSub: View
    private lateinit var btnApiKey: View
    private lateinit var btnReloadPage: View
    private lateinit var btnLoadAss: View
    private lateinit var btnAiTranslate: View

    private lateinit var pageSubtitles: View
    private lateinit var pageSyncAndStyle: View
    private lateinit var pageApiSettings: View
    private lateinit var btnTabSub: TextView
    private lateinit var btnTabSync: TextView
    private lateinit var btnTabApi: TextView

    private var customView: View? = null
    private var customViewCallback: WebChromeClient.CustomViewCallback? = null
    private var isFullscreen = false
    private var isMenuOpen = false
    private var isDestroyedActivity = false
    private var filePathCallback: ValueCallback<Array<Uri>>? = null

    private var activeSubtitle: ParsedSubtitle? = null
    private var sourceSubtitleForTranslation: ParsedSubtitle? = null
    private val detectedRemoteSubtitles = mutableListOf<ParsedSubtitle>()
    private val seenRemoteSubtitleKeys = linkedSetOf<String>()
    private val savedSubtitles = mutableListOf<SavedSubtitleItem>()
    private var activeSavedSubtitleId: String? = null

    private var currentVideoTimeSec = 0.0
    private var isVideoPlaying = false
    private var syncOffsetMs = 0L
    private var subtitleFontSp = 20f
    private var subtitleBottomMarginDp = 0
    private var currentPageTitle = ""
    private var currentPageUrl = START_URL
    private var isTranslating = false
    private var cancelTranslationRequested = false
    private var activeTabIndex = 0
    private var lastRenderedSubtitleText = ""

    private val subtitleTickRunnable = object : Runnable {
        override fun run() {
            if (isDestroyedActivity) return
            runCatching { updateSubtitleOverlay() }
            mainHandler.postDelayed(this, 80L)
        }
    }

    private val pickSubtitleLauncher =
        registerForActivityResult(ActivityResultContracts.OpenDocument()) { uri: Uri? ->
            if (uri != null) {
                handlePickedSubtitleUri(uri)
            }
        }

    inner class AndroidBridge {
        @JavascriptInterface
        fun onSubtitleCaptured(url: String, content: String, label: String) {
            if (content.isBlank()) return
            mainHandler.post {
                val parsed = parseSubtitleContent(
                    content = content,
                    hintName = if (label.isNotBlank()) label else url.substringAfterLast('/')
                ) ?: return@post
                val dedupeKey = "${parsed.cues.size}:${parsed.cues.firstOrNull()?.plainText.orEmpty()}"
                if (seenRemoteSubtitleKeys.add(dedupeKey)) {
                    detectedRemoteSubtitles.add(parsed)
                    refreshSubtitleStatusUi()
                    if (activeSubtitle == null && activeSavedSubtitleId == null) {
                        applyParsedSubtitle(
                            parsed = parsed,
                            sourceType = "WEB",
                            persistToHistory = true
                        )
                    }
                }
            }
        }

        @JavascriptInterface
        fun onPlayerState(currentTimeSec: Double, paused: Boolean, pageTitle: String, pageUrl: String) {
            mainHandler.post {
                currentVideoTimeSec = currentTimeSec
                isVideoPlaying = !paused
                if (pageTitle.isNotBlank()) currentPageTitle = pageTitle
                if (pageUrl.isNotBlank()) currentPageUrl = pageUrl
                updateSubtitleOverlay()
            }
        }

        @JavascriptInterface
        fun onUserInteract() {
            mainHandler.post {
                if (!isMenuOpen) {
                    scheduleControlOverlayAutoHide()
                }
            }
        }
    }

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        try {
            prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)

            val isTablet = resources.configuration.smallestScreenWidthDp >= 600
            subtitleFontSp = prefs.getFloat(KEY_FONT_SP, if (isTablet) 26f else 20f)
            subtitleBottomMarginDp = prefs.getInt(KEY_POS_DP, if (isTablet) 24 else 0)
            activeSavedSubtitleId = prefs.getString(KEY_ACTIVE_SUB_ID, null)

            setContentView(R.layout.activity_main)
            bindViews()
            applyInsets()
            loadSavedSubtitlesFromPrefs()
            setupListeners()
            setupWebView()
            selectTab(0)
            applySubtitleAppearance()
            refreshSubtitleStatusUi()

            if (!activeSavedSubtitleId.isNullOrBlank()) {
                runCatching { loadSavedSubtitleById(activeSavedSubtitleId!!, showToast = false) }
            }

            webView?.loadUrl(START_URL)
            mainHandler.post(subtitleTickRunnable)

            onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
                override fun handleOnBackPressed() {
                    val wv = webView
                    when {
                        isFullscreen && customView != null -> {
                            wv?.webChromeClient?.onHideCustomView()
                        }
                        isMenuOpen -> {
                            setMenuOpen(false)
                        }
                        wv != null && wv.canGoBack() -> {
                            wv.goBack()
                        }
                        else -> {
                            isEnabled = false
                            onBackPressedDispatcher.onBackPressed()
                        }
                    }
                }
            })
        } catch (t: Throwable) {
            Log.e(TAG, "Fatal startup error", t)
            showStartupErrorScreen(t)
        }
    }

    private fun showStartupErrorScreen(t: Throwable) {
        val scroll = ScrollView(this).apply {
            setBackgroundColor(Color.parseColor("#121216"))
            setPadding(32, 64, 32, 64)
        }
        val tv = TextView(this).apply {
            setTextColor(Color.parseColor("#FF6B6B"))
            textSize = 13f
            text = "앱 초기화 오류 (스크린샷으로 전달해주세요):\n\n${Log.getStackTraceString(t)}"
        }
        scroll.addView(tv)
        setContentView(scroll)
    }

    private fun <T : View> requireView(id: Int, name: String): T {
        return findViewById<T>(id)
            ?: throw IllegalStateException("activity_main.xml에 필수 ID 누락: R.id.$name")
    }

    private fun bindViews() {
        webView = requireView(R.id.webView, "webView")
        fullscreenContainer = requireView(R.id.fullscreenContainer, "fullscreenContainer")
        tvNativeSubtitle = requireView(R.id.tvNativeSubtitle, "tvNativeSubtitle")
        tvStatusBanner = requireView(R.id.tvStatusBanner, "tvStatusBanner")
        tvLoadedSubInfo = requireView(R.id.tvLoadedSubInfo, "tvLoadedSubInfo")
        tvDetectedSubCount = requireView(R.id.tvDetectedSubCount, "tvDetectedSubCount")
        tvSyncOffset = requireView(R.id.tvSyncOffset, "tvSyncOffset")
        tvSubStyleInfo = requireView(R.id.tvSubStyleInfo, "tvSubStyleInfo")
        layoutTranslateProgress = requireView(R.id.layoutTranslateProgress, "layoutTranslateProgress")
        pbTranslateProgress = requireView(R.id.pbTranslateProgress, "pbTranslateProgress")
        tvTranslatePercent = requireView(R.id.tvTranslatePercent, "tvTranslatePercent")
        menuContainer = requireView(R.id.menuContainer, "menuContainer")
        controlOverlay = requireView(R.id.controlOverlay, "controlOverlay")

        btnToggleMenu = requireView(R.id.btnToggleMenu, "btnToggleMenu")
        btnRecentSubs = requireView(R.id.btnRecentSubs, "btnRecentSubs")
        btnRetryTranslate = requireView(R.id.btnRetryTranslate, "btnRetryTranslate")
        btnClosePanel = requireView(R.id.btnClosePanel, "btnClosePanel")
        btnClearSub = requireView(R.id.btnClearSub, "btnClearSub")
        btnAnissiaSub = requireView(R.id.btnAnissiaSub, "btnAnissiaSub")
        btnApiKey = requireView(R.id.btnApiKey, "btnApiKey")
        btnReloadPage = requireView(R.id.btnReloadPage, "btnReloadPage")
        btnLoadAss = requireView(R.id.btnLoadAss, "btnLoadAss")
        btnAiTranslate = requireView(R.id.btnAiTranslate, "btnAiTranslate")

        pageSubtitles = requireView(R.id.pageSubtitles, "pageSubtitles")
        pageSyncAndStyle = requireView(R.id.pageSyncAndStyle, "pageSyncAndStyle")
        pageApiSettings = requireView(R.id.pageApiSettings, "pageApiSettings")
        btnTabSub = requireView(R.id.btnTabSub, "btnTabSub")
        btnTabSync = requireView(R.id.btnTabSync, "btnTabSync")
        btnTabApi = requireView(R.id.btnTabApi, "btnTabApi")
    }

    private fun applyInsets() {
        val root = findViewById<View>(android.R.id.content) ?: return
        ViewCompat.setOnApplyWindowInsetsListener(root) { v, insets ->
            val sysBars = insets.getInsets(WindowInsetsCompat.Type.systemBars())
            v.updatePadding(
                left = sysBars.left,
                top = if (isFullscreen) 0 else sysBars.top,
                right = sysBars.right,
                bottom = if (isFullscreen) 0 else sysBars.bottom
            )
            insets
        }
    }

    private fun setupListeners() {
        btnToggleMenu.setOnClickListener { setMenuOpen(!isMenuOpen) }
        btnClosePanel.setOnClickListener { setMenuOpen(false) }
        btnTabSub.setOnClickListener { selectTab(0) }
        btnTabSync.setOnClickListener { selectTab(1) }
        btnTabApi.setOnClickListener { selectTab(2) }

        btnLoadAss.setOnClickListener {
            pickSubtitleLauncher.launch(
                arrayOf(
                    "application/zip",
                    "application/x-zip-compressed",
                    "application/octet-stream",
                    "text/plain",
                    "*/*"
                )
            )
        }

        btnRecentSubs.setOnClickListener { showRecentSubtitlesDialog() }
        btnClearSub.setOnClickListener { turnOffCurrentSubtitleOnly() }
        btnAnissiaSub.setOnClickListener { showAnissiaSearchDialog() }

        btnAiTranslate.setOnClickListener {
            if (isTranslating) {
                cancelTranslationRequested = true
                setStatusBanner("번역 취소 요청 중...")
            } else {
                startGeminiTranslationFlow(forceRetry = false)
            }
        }

        btnRetryTranslate.setOnClickListener {
            startGeminiTranslationFlow(forceRetry = true)
        }

        btnApiKey.setOnClickListener { showApiKeyDialog() }

        btnReloadPage.setOnClickListener {
            webView?.reload()
            setStatusBanner("페이지 새로고침 중...")
        }

        requireView<View>(R.id.btnSyncMinus01, "btnSyncMinus01").setOnClickListener { adjustSync(-100L) }
        requireView<View>(R.id.btnSyncPlus01, "btnSyncPlus01").setOnClickListener { adjustSync(100L) }
        requireView<View>(R.id.btnSyncMinus1, "btnSyncMinus1").setOnClickListener { adjustSync(-1000L) }
        requireView<View>(R.id.btnSyncPlus1, "btnSyncPlus1").setOnClickListener { adjustSync(1000L) }

        tvSyncOffset.setOnClickListener {
            syncOffsetMs = 0L
            updateSyncLabel()
            updateSubtitleOverlay()
            toast("싱크 오프셋이 0.0s로 초기화되었습니다.")
        }

        requireView<View>(R.id.btnFontMinus, "btnFontMinus").setOnClickListener {
            subtitleFontSp = (subtitleFontSp - 2f).coerceIn(12f, 44f)
            prefs.edit().putFloat(KEY_FONT_SP, subtitleFontSp).apply()
            applySubtitleAppearance()
        }

        requireView<View>(R.id.btnFontPlus, "btnFontPlus").setOnClickListener {
            subtitleFontSp = (subtitleFontSp + 2f).coerceIn(12f, 44f)
            prefs.edit().putFloat(KEY_FONT_SP, subtitleFontSp).apply()
            applySubtitleAppearance()
        }

        requireView<View>(R.id.btnPosUp, "btnPosUp").setOnClickListener {
            subtitleBottomMarginDp = (subtitleBottomMarginDp + 8).coerceIn(0, 240)
            prefs.edit().putInt(KEY_POS_DP, subtitleBottomMarginDp).apply()
            applySubtitleAppearance()
        }

        requireView<View>(R.id.btnPosDown, "btnPosDown").setOnClickListener {
            subtitleBottomMarginDp = (subtitleBottomMarginDp - 8).coerceIn(0, 240)
            prefs.edit().putInt(KEY_POS_DP, subtitleBottomMarginDp).apply()
            applySubtitleAppearance()
        }
    }

    private fun selectTab(index: Int) {
        activeTabIndex = index
        pageSubtitles.visibility = if (index == 0) View.VISIBLE else View.GONE
        pageSyncAndStyle.visibility = if (index == 1) View.VISIBLE else View.GONE
        pageApiSettings.visibility = if (index == 2) View.VISIBLE else View.GONE

        val activeColor = Color.parseColor("#FF7A00")
        val inactiveColor = Color.parseColor("#B0B0B8")
        btnTabSub.setTextColor(if (index == 0) activeColor else inactiveColor)
        btnTabSync.setTextColor(if (index == 1) activeColor else inactiveColor)
        btnTabApi.setTextColor(if (index == 2) activeColor else inactiveColor)
    }

    private fun setMenuOpen(open: Boolean) {
        isMenuOpen = open
        menuContainer.visibility = if (open) View.VISIBLE else View.GONE
        if (open) {
            controlOverlay.visibility = View.VISIBLE
            controlOverlay.alpha = 1f
            mainHandler.removeCallbacks(hideOverlayRunnable)
        } else {
            scheduleControlOverlayAutoHide()
        }
    }

    private val hideOverlayRunnable = Runnable {
        if (!isMenuOpen && !isDestroyedActivity) {
            controlOverlay.animate().alpha(0.35f).setDuration(250).start()
        }
    }

    private fun scheduleControlOverlayAutoHide() {
        mainHandler.removeCallbacks(hideOverlayRunnable)
        controlOverlay.visibility = View.VISIBLE
        controlOverlay.alpha = 1f
        mainHandler.postDelayed(hideOverlayRunnable, 4000L)
    }

    @SuppressLint("SetJavaScriptEnabled", "ClickableViewAccessibility")
    private fun setupWebView() {
        val wv = webView ?: return
        wv.setBackgroundColor(Color.BLACK)

        runCatching {
            CookieManager.getInstance().setAcceptCookie(true)
            CookieManager.getInstance().setAcceptThirdPartyCookies(wv, true)
        }

        wv.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            databaseEnabled = true
            mediaPlaybackRequiresUserGesture = false
            mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            useWideViewPort = true
            loadWithOverviewMode = true
            builtInZoomControls = true
            displayZoomControls = false
            setSupportMultipleWindows(false)
            cacheMode = WebSettings.LOAD_DEFAULT
            userAgentString =
                "Mozilla/5.0 (Linux; Android 15; SM-S938N) AppleWebKit/537.36 " +
                    "(KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36"
        }

        wv.addJavascriptInterface(AndroidBridge(), "AndroidBridge")

        runCatching {
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
                WebViewCompat.addDocumentStartJavaScript(
                    wv,
                    buildDocumentStartHookScript(),
                    setOf("*")
                )
            }
        }

        wv.setOnTouchListener { _, event ->
            if (event.action == MotionEvent.ACTION_DOWN) {
                scheduleControlOverlayAutoHide()
            }
            false
        }

        wv.webViewClient = object : WebViewClient() {
            override fun shouldOverrideUrlLoading(
                view: WebView?,
                request: WebResourceRequest?
            ): Boolean {
                val targetUrl = request?.url?.toString().orEmpty()
                if (targetUrl.isBlank()) return true
                val host = Uri.parse(targetUrl).host.orEmpty().lowercase(Locale.ROOT)
                if (isAdUrl(targetUrl, host)) {
                    return true
                }
                if (!targetUrl.startsWith("http://") && !targetUrl.startsWith("https://")) {
                    return true
                }
                if (host.isNotEmpty() && !host.contains("reanime") && request?.isForMainFrame == true) {
                    view?.loadUrl(targetUrl)
                    return true
                }
                return false
            }

            override fun shouldInterceptRequest(
                view: WebView?,
                request: WebResourceRequest?
            ): WebResourceResponse? {
                val url = request?.url?.toString().orEmpty()
                val host = Uri.parse(url).host.orEmpty().lowercase(Locale.ROOT)
                if (isAdUrl(url, host)) {
                    return WebResourceResponse(
                        "text/plain",
                        "utf-8",
                        ByteArrayInputStream(ByteArray(0))
                    )
                }
                return super.shouldInterceptRequest(view, request)
            }

            override fun onPageStarted(view: WebView?, url: String?, favicon: Bitmap?) {
                super.onPageStarted(view, url, favicon)
                if (!url.isNullOrBlank()) {
                    currentPageUrl = url
                }
                detectedRemoteSubtitles.clear()
                seenRemoteSubtitleKeys.clear()
                refreshSubtitleStatusUi()
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                if (!url.isNullOrBlank()) {
                    currentPageUrl = url
                }
                view?.evaluateJavascript(buildRuntimeBridgeScript(), null)
            }
        }

        wv.webChromeClient = object : WebChromeClient() {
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
                return try {
                    val intent = fileChooserParams?.createIntent() ?: Intent(Intent.ACTION_GET_CONTENT)
                    @Suppress("DEPRECATION")
                    startActivityForResult(intent, 9001)
                    true
                } catch (_: Exception) {
                    this@MainActivity.filePathCallback = null
                    false
                }
            }

            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (customView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                customView = view
                customViewCallback = callback
                isFullscreen = true
                fullscreenContainer.removeAllViews()
                fullscreenContainer.addView(
                    view,
                    FrameLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.MATCH_PARENT
                    )
                )
                fullscreenContainer.visibility = View.VISIBLE
                webView?.visibility = View.GONE
                requestedOrientation = 6
                setSystemBarsHidden(true)
                applyInsets()
                applySubtitleAppearance()
            }

            override fun onHideCustomView() {
                if (customView == null) return
                fullscreenContainer.removeAllViews()
                fullscreenContainer.visibility = View.GONE
                webView?.visibility = View.VISIBLE
                customViewCallback?.onCustomViewHidden()
                customView = null
                customViewCallback = null
                isFullscreen = false
                requestedOrientation = -1
                setSystemBarsHidden(false)
                applyInsets()
                applySubtitleAppearance()
            }
        }
    }

    @Deprecated("Deprecated in AndroidX Activity")
    override fun onActivityResult(requestCode: Int, resultCode: Int, data: Intent?) {
        super.onActivityResult(requestCode, resultCode, data)
        if (requestCode == 9001) {
            val cb = filePathCallback
            filePathCallback = null
            if (resultCode == RESULT_OK && data != null) {
                cb?.onReceiveValue(WebChromeClient.FileChooserParams.parseResult(resultCode, data))
            } else {
                cb?.onReceiveValue(null)
            }
        }
    }

    private fun setSystemBarsHidden(hidden: Boolean) {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            val controller = window.insetsController ?: return
            if (hidden) {
                controller.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                controller.systemBarsBehavior =
                    WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
            } else {
                controller.show(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
            }
        } else {
            @Suppress("DEPRECATION")
            if (hidden) {
                window.addFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN)
            } else {
                window.clearFlags(WindowManager.LayoutParams.FLAG_FULLSCREEN)
            }
        }
    }

    private fun isAdUrl(url: String, host: String): Boolean {
        if (AD_HOSTS.any { host == it || host.endsWith(".$it") }) return true
        val lower = url.lowercase(Locale.ROOT)
        return AD_URL_PATTERNS.any { lower.contains(it) }
    }

    private fun buildDocumentStartHookScript(): String = """
        (function() {
            window.open = function() { return null; };
            const origFetch = window.fetch;
            if (origFetch) {
                window.fetch = async function(...args) {
                    const res = await origFetch.apply(this, args);
                    try {
                        const reqUrl = typeof args[0] === 'string' ? args[0] : (args[0] && args[0].url) || '';
                        if (/\.(ass|ssa|srt|vtt|smi)(\?|$)/i.test(reqUrl)) {
                            const clone = res.clone();
                            clone.text().then(txt => {
                                if (window.AndroidBridge && txt && txt.length > 10) {
                                    window.AndroidBridge.onSubtitleCaptured(reqUrl, txt, reqUrl);
                                }
                            }).catch(() => {});
                        }
                    } catch (e) {}
                    return res;
                };
            }
        })();
    """.trimIndent()

    private fun buildRuntimeBridgeScript(): String = """
        (function() {
            if (window.__reAnimeBridgeInstalled) return;
            window.__reAnimeBridgeInstalled = true;
            setInterval(function() {
                try {
                    const videos = Array.from(document.querySelectorAll('video'));
                    const v = videos.find(el => el.readyState > 0 || !el.paused) || videos[0];
                    const t = v ? (v.currentTime || 0) : 0;
                    const paused = v ? !!v.paused : true;
                    document.querySelectorAll('track').forEach(tr => {
                        if (tr.mode === 'showing') tr.mode = 'hidden';
                    });
                    if (window.AndroidBridge) {
                        window.AndroidBridge.onPlayerState(
                            t,
                            paused,
                            document.title || '',
                            location.href || ''
                        );
                    }
                } catch (e) {}
            }, 250);
        })();
    """.trimIndent()

    private fun handlePickedSubtitleUri(uri: Uri) {
        bgExecutor.execute {
            try {
                val displayName = queryDisplayName(uri) ?: "subtitle"
                val bytes = contentResolver.openInputStream(uri)?.use { it.readBytes() }
                if (bytes == null || bytes.isEmpty()) {
                    mainHandler.post { toast("자막 파일을 읽을 수 없습니다.") }
                    return@execute
                }

                if (displayName.lowercase(Locale.ROOT).endsWith(".zip") || isZipBytes(bytes)) {
                    val extracted = extractSubtitlesFromZip(bytes)
                    if (extracted.isEmpty()) {
                        mainHandler.post { toast("ZIP 파일 안에 지원되는 자막(.ass/.srt/.smi/.vtt)이 없습니다.") }
                        return@execute
                    }
                    mainHandler.post {
                        if (extracted.size == 1) {
                            val (entryName, text) = extracted.first()
                            val parsed = parseSubtitleContent(text, entryName)
                            if (parsed != null) {
                                applyParsedSubtitle(parsed, "ZIP", persistToHistory = true)
                            } else {
                                toast("자막 형식을 해석할 수 없습니다.")
                            }
                        } else {
                            showZipEntrySelectionDialog(displayName, extracted)
                        }
                    }
                } else {
                    val decoded = decodeBytesSmart(bytes)
                    val parsed = parseSubtitleContent(decoded, displayName)
                    mainHandler.post {
                        if (parsed != null) {
                            applyParsedSubtitle(parsed, "LOCAL", persistToHistory = true)
                        } else {
                            toast("자막 형식을 해석할 수 없습니다.")
                        }
                    }
                }
            } catch (e: Exception) {
                Log.e(TAG, "Failed to load picked subtitle", e)
                mainHandler.post { toast("자막 불러오기 실패: ${e.message}") }
            }
        }
    }

    private fun queryDisplayName(uri: Uri): String? {
        return try {
            contentResolver.query(uri, null, null, null, null)?.use { cursor ->
                val idx = cursor.getColumnIndex(android.provider.OpenableColumns.DISPLAY_NAME)
                if (idx >= 0 && cursor.moveToFirst()) cursor.getString(idx) else null
            }
        } catch (_: Exception) {
            null
        }
    }

    private fun isZipBytes(bytes: ByteArray): Boolean =
        bytes.size >= 4 &&
            bytes[0] == 0x50.toByte() &&
            bytes[1] == 0x4B.toByte() &&
            bytes[2] == 0x03.toByte() &&
            bytes[3] == 0x04.toByte()

    private fun extractSubtitlesFromZip(zipBytes: ByteArray): List<Pair<String, String>> {
        val results = mutableListOf<Pair<String, String>>()
        val subExts = setOf(".ass", ".ssa", ".srt", ".vtt", ".smi")
        ZipInputStream(ByteArrayInputStream(zipBytes)).use { zis ->
            var entry = zis.nextEntry
            while (entry != null) {
                if (!entry.isDirectory) {
                    val lower = entry.name.lowercase(Locale.ROOT)
                    if (subExts.any { lower.endsWith(it) }) {
                        val entryBytes = zis.readBytes()
                        if (entryBytes.isNotEmpty()) {
                            results.add(entry.name to decodeBytesSmart(entryBytes))
                        }
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return results
    }

    private fun decodeBytesSmart(bytes: ByteArray): String {
        val utf8 = bytes.toString(Charsets.UTF_8)
        val replacementCount = utf8.count { it == '\uFFFD' }
        return if (replacementCount > 0) {
            try {
                bytes.toString(Charset.forName("CP949"))
            } catch (_: Exception) {
                utf8
            }
        } else {
            utf8.removePrefix("\uFEFF")
        }
    }

    private fun showZipEntrySelectionDialog(
        zipName: String,
        entries: List<Pair<String, String>>
    ) {
        val labels = entries.map { it.first.substringAfterLast('/') }.toTypedArray()
        AlertDialog.Builder(this)
            .setTitle("$zipName 자막 선택")
            .setItems(labels) { _, which ->
                val (name, raw) = entries[which]
                val parsed = parseSubtitleContent(raw, name)
                if (parsed != null) {
                    applyParsedSubtitle(parsed, "ZIP", persistToHistory = true)
                } else {
                    toast("선택한 자막 파싱에 실패했습니다.")
                }
            }
            .setNegativeButton("취소", null)
            .show()
    }

    private fun parseSubtitleContent(content: String, hintName: String): ParsedSubtitle? {
        val clean = content.removePrefix("\uFEFF").replace("\r\n", "\n").replace("\r", "\n")
        if (clean.isBlank()) return null

        val lowerName = hintName.lowercase(Locale.ROOT)
        val cues = when {
            lowerName.endsWith(".ass") || lowerName.endsWith(".ssa") || clean.contains("[Events]") ->
                parseAssCues(clean)
            lowerName.endsWith(".smi") || clean.contains("<SAMI>", ignoreCase = true) ->
                parseSmiCues(clean)
            lowerName.endsWith(".vtt") || clean.startsWith("WEBVTT") ->
                parseSrtOrVttCues(clean, isVtt = true)
            else ->
                parseSrtOrVttCues(clean, isVtt = false)
        }

        if (cues.isEmpty()) return null
        val title = hintName.substringAfterLast('/').substringBeforeLast('.')
            .ifBlank { "불러온 자막" }
        val format = when {
            lowerName.endsWith(".ass") || lowerName.endsWith(".ssa") || clean.contains("[Events]") -> "ASS"
            lowerName.endsWith(".smi") -> "SMI"
            lowerName.endsWith(".vtt") -> "VTT"
            else -> "SRT"
        }
        val rawAss = buildAssDocument(title, cues)
        return ParsedSubtitle(
            title = title,
            format = format,
            cues = cues,
            rawAssContent = rawAss
        )
    }

    private fun parseAssCues(content: String): List<SubtitleCue> {
        val cues = mutableListOf<SubtitleCue>()
        for (line in content.lineSequence()) {
            val match = SUBTITLE_LINE_REGEX.matchEntire(line.trim()) ?: continue
            val startMs = parseAssTimeToMs(match.groupValues[1])
            val endMs = parseAssTimeToMs(match.groupValues[2])
            val style = match.groupValues[3]
            val actor = match.groupValues[4]
            val effect = match.groupValues[5]
            val rawText = match.groupValues[6]
            val plain = cleanAssTextToPlain(rawText)
            if (plain.isNotBlank()) {
                cues.add(
                    SubtitleCue(
                        startMs = startMs,
                        endMs = endMs.coerceAtLeast(startMs + 500L),
                        style = style,
                        actor = actor,
                        effect = effect,
                        rawText = rawText,
                        plainText = plain
                    )
                )
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun parseSrtOrVttCues(content: String, isVtt: Boolean): List<SubtitleCue> {
        val cues = mutableListOf<SubtitleCue>()
        val timePattern = if (isVtt) {
            Regex("""(\d{1,2}:\d{2}:\d{2}[.,]\d{1,3}|\d{2}:\d{2}[.,]\d{1,3})\s*-->\s*(\d{1,2}:\d{2}:\d{2}[.,]\d{1,3}|\d{2}:\d{2}[.,]\d{1,3})""")
        } else {
            Regex("""(\d{1,2}:\d{2}:\d{2}[.,]\d{1,3})\s*-->\s*(\d{1,2}:\d{2}:\d{2}[.,]\d{1,3})""")
        }

        val blocks = content.split(Regex("""\n\s*\n"""))
        for (block in blocks) {
            val lines = block.lines().map { it.trimEnd() }.filter { it.isNotBlank() }
            if (lines.isEmpty()) continue
            val timeLineIdx = lines.indexOfFirst { timePattern.containsMatchIn(it) }
            if (timeLineIdx < 0) continue
            val m = timePattern.find(lines[timeLineIdx]) ?: continue
            val startMs = parseGenericTimeToMs(m.groupValues[1])
            val endMs = parseGenericTimeToMs(m.groupValues[2])
            val textLines = lines.drop(timeLineIdx + 1)
            if (textLines.isEmpty()) continue
            val rawText = textLines.joinToString("\\N")
            val plain = cleanSrtOrVttTextToPlain(rawText)
            if (plain.isNotBlank()) {
                cues.add(
                    SubtitleCue(
                        startMs = startMs,
                        endMs = endMs.coerceAtLeast(startMs + 500L),
                        style = "Default",
                        actor = "",
                        effect = "",
                        rawText = rawText,
                        plainText = plain
                    )
                )
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun parseSmiCues(content: String): List<SubtitleCue> {
        val syncPattern = Pattern.compile(
            "<SYNC\\s+Start=(\\d+)[^>]*>(.*?)(?=<SYNC\\s+Start=|</BODY>|</SAMI>|$)",
            Pattern.CASE_INSENSITIVE or Pattern.DOTALL
        )
        val matcher = syncPattern.matcher(content)
        val rawEvents = mutableListOf<Pair<Long, String>>()
        while (matcher.find()) {
            val startMs = matcher.group(1)?.toLongOrNull() ?: continue
            val body = matcher.group(2).orEmpty()
            val plain = Html.fromHtml(
                body.replace(Regex("<br\\s*/?>", RegexOption.IGNORE_CASE), "\n"),
                Html.FROM_HTML_MODE_LEGACY
            ).toString().replace(Regex("\n{2,}"), "\n").trim()
            rawEvents.add(startMs to plain)
        }

        val cues = mutableListOf<SubtitleCue>()
        for (i in rawEvents.indices) {
            val (startMs, text) = rawEvents[i]
            if (text.isBlank() || text == "&nbsp;") continue
            val nextStart = rawEvents.getOrNull(i + 1)?.first ?: (startMs + 2500L)
            val endMs = nextStart.coerceAtLeast(startMs + 400L)
            cues.add(
                SubtitleCue(
                    startMs = startMs,
                    endMs = endMs,
                    style = "Default",
                    actor = "",
                    effect = "",
                    rawText = text.replace("\n", "\\N"),
                    plainText = text
                )
            )
        }
        return cues.sortedBy { it.startMs }
    }

    private fun cleanAssTextToPlain(text: String): String =
        text.replace(ASS_TAG_REGEX, "")
            .replace("\\N", "\n")
            .replace("\\n", "\n")
            .replace("\\h", " ")
            .trim()

    private fun cleanSrtOrVttTextToPlain(text: String): String =
        text.replace(SRT_TAG_REGEX, "")
            .replace(ASS_TAG_REGEX, "")
            .replace("\\N", "\n")
            .trim()

    private fun parseAssTimeToMs(timeStr: String): Long {
        val parts = timeStr.trim().split(":", ".")
        if (parts.size < 4) return 0L
        val h = parts[0].toLongOrNull() ?: 0L
        val m = parts[1].toLongOrNull() ?: 0L
        val s = parts[2].toLongOrNull() ?: 0L
        val cs = parts[3].padEnd(2, '0').take(2).toLongOrNull() ?: 0L
        return h * 3_600_000L + m * 60_000L + s * 1_000L + cs * 10L
    }

    private fun parseGenericTimeToMs(timeStr: String): Long {
        val normalized = timeStr.trim().replace(',', '.')
        val mainAndMs = normalized.split(".")
        val ms = mainAndMs.getOrNull(1)?.padEnd(3, '0')?.take(3)?.toLongOrNull() ?: 0L
        val hms = mainAndMs[0].split(":")
        return when (hms.size) {
            3 -> {
                val h = hms[0].toLongOrNull() ?: 0L
                val m = hms[1].toLongOrNull() ?: 0L
                val s = hms[2].toLongOrNull() ?: 0L
                h * 3_600_000L + m * 60_000L + s * 1_000L + ms
            }
            2 -> {
                val m = hms[0].toLongOrNull() ?: 0L
                val s = hms[1].toLongOrNull() ?: 0L
                m * 60_000L + s * 1_000L + ms
            }
            else -> 0L
        }
    }

    private fun formatMsToAssTime(ms: Long): String {
        val safe = ms.coerceAtLeast(0L)
        val h = safe / 3_600_000L
        val m = (safe % 3_600_000L) / 60_000L
        val s = (safe % 60_000L) / 1_000L
        val cs = (safe % 1_000L) / 10L
        return String.format(Locale.US, "%d:%02d:%02d.%02d", h, m, s, cs)
    }

    private fun buildAssDocument(title: String, cues: List<SubtitleCue>): String {
        val sb = StringBuilder()
        sb.appendLine("[Script Info]")
        sb.appendLine("Title: $title")
        sb.appendLine("ScriptType: v4.00+")
        sb.appendLine("PlayResX: 1920")
        sb.appendLine("PlayResY: 1080")
        sb.appendLine()
        sb.appendLine("[V4+ Styles]")
        sb.appendLine(
            "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, " +
                "BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, " +
                "BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding"
        )
        sb.appendLine(
            "Style: Default,Noto Sans KR,54,&H00FFFFFF,&H000000FF,&H00000000,&H00000000," +
                "0,0,0,0,100,100,0,0,1,2,0,2,20,20,36,1"
        )
        sb.appendLine()
        sb.appendLine("[Events]")
        sb.appendLine(
            "Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text"
        )
        for (cue in cues) {
            val startStr = formatMsToAssTime(cue.startMs)
            val endStr = formatMsToAssTime(cue.endMs)
            val assText = cue.plainText.replace("\n", "\\N")
            sb.appendLine(
                "Dialogue: 0,$startStr,$endStr,${cue.style.ifBlank { "Default" }}," +
                    "${cue.actor},0,0,0,${cue.effect},$assText"
            )
        }
        return sb.toString()
    }

    private fun applyParsedSubtitle(
        parsed: ParsedSubtitle,
        sourceType: String,
        persistToHistory: Boolean
    ) {
        activeSubtitle = parsed
        if (sourceType != "AI_KO") {
            sourceSubtitleForTranslation = parsed
        }
        syncOffsetMs = 0L
        updateSyncLabel()

        if (persistToHistory) {
            saveSubtitleToFifoCache(parsed, sourceType)
        } else {
            prefs.edit().putString(KEY_ACTIVE_SUB_ID, activeSavedSubtitleId).apply()
        }

        refreshSubtitleStatusUi()
        updateSubtitleOverlay()
        toast("자막 적용됨: ${parsed.title} (${parsed.cues.size}줄)")
    }

    private fun turnOffCurrentSubtitleOnly() {
        activeSubtitle = null
        activeSavedSubtitleId = null
        prefs.edit().remove(KEY_ACTIVE_SUB_ID).apply()
        lastRenderedSubtitleText = ""
        tvNativeSubtitle.text = ""
        tvNativeSubtitle.visibility = View.GONE
        tvLoadedSubInfo.text = "자막 꺼짐 ('최근'에서 다시 적용 가능)"
        refreshSubtitleStatusUi()
        toast("현재 자막을 껐습니다.")
    }

    private fun getCacheDirSubtitles(): File {
        val dir = File(filesDir, "sub_cache")
        if (!dir.exists()) dir.mkdirs()
        return dir
    }

    private fun saveSubtitleToFifoCache(parsed: ParsedSubtitle, sourceType: String) {
        try {
            val id = UUID.randomUUID().toString()
            val file = File(getCacheDirSubtitles(), "$id.ass")
            file.writeText(parsed.rawAssContent, Charsets.UTF_8)

            val newItem = SavedSubtitleItem(
                id = id,
                displayTitle = parsed.title,
                sourceType = sourceType,
                format = parsed.format,
                cueCount = parsed.cues.size,
                savedAtMs = System.currentTimeMillis(),
                filePath = file.absolutePath
            )

            savedSubtitles.removeAll { it.displayTitle == parsed.title && it.sourceType == sourceType }
            savedSubtitles.add(0, newItem)

            while (savedSubtitles.size > MAX_SAVED_SUBS) {
                val evicted = savedSubtitles.removeAt(savedSubtitles.lastIndex)
                runCatching { File(evicted.filePath).delete() }
            }

            activeSavedSubtitleId = id
            persistSavedSubtitlesToPrefs()
        } catch (e: Exception) {
            Log.e(TAG, "Failed to save subtitle to FIFO cache", e)
        }
    }

    private fun persistSavedSubtitlesToPrefs() {
        val arr = JSONArray()
        for (item in savedSubtitles) {
            arr.put(
                JSONObject().apply {
                    put("id", item.id)
                    put("displayTitle", item.displayTitle)
                    put("sourceType", item.sourceType)
                    put("format", item.format)
                    put("cueCount", item.cueCount)
                    put("savedAtMs", item.savedAtMs)
                    put("filePath", item.filePath)
                }
            )
        }
        prefs.edit()
            .putString(KEY_SAVED_SUBS_JSON, arr.toString())
            .putString(KEY_ACTIVE_SUB_ID, activeSavedSubtitleId)
            .apply()
    }

    private fun loadSavedSubtitlesFromPrefs() {
        savedSubtitles.clear()
        val jsonStr = prefs.getString(KEY_SAVED_SUBS_JSON, null).orEmpty()
        if (jsonStr.isBlank()) return
        try {
            val arr = JSONArray(jsonStr)
            for (i in 0 until arr.length()) {
                val obj = arr.getJSONObject(i)
                val path = obj.optString("filePath")
                val file = File(path)
                if (file.exists()) {
                    savedSubtitles.add(
                        SavedSubtitleItem(
                            id = obj.optString("id"),
                            displayTitle = obj.optString("displayTitle"),
                            sourceType = obj.optString("sourceType"),
                            format = obj.optString("format", "ASS"),
                            cueCount = obj.optInt("cueCount", 0),
                            savedAtMs = obj.optLong("savedAtMs", 0L),
                            filePath = path
                        )
                    )
                }
            }
        } catch (e: Exception) {
            Log.e(TAG, "Failed to load saved subtitles list", e)
        }
    }

    private fun loadSavedSubtitleById(id: String, showToast: Boolean = true) {
        val item = savedSubtitles.find { it.id == id } ?: return
        val file = File(item.filePath)
        if (!file.exists()) return
        val content = file.readText(Charsets.UTF_8)
        val parsed = parseSubtitleContent(content, "${item.displayTitle}.ass") ?: return
        activeSavedSubtitleId = item.id
        applyParsedSubtitle(parsed, item.sourceType, persistToHistory = false)
        if (showToast) {
            toast("저장된 자막 불러옴: ${item.displayTitle}")
        }
    }

    private fun showRecentSubtitlesDialog() {
        if (savedSubtitles.isEmpty()) {
            toast("저장된 최근 자막이 없습니다.")
            return
        }
        val labels = savedSubtitles.mapIndexed { index, item ->
            "${index + 1}. [${item.sourceType}] ${item.displayTitle} (${item.cueCount}줄)"
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("최근 자막 (최대 ${MAX_SAVED_SUBS}개)")
            .setItems(labels) { _, which ->
                loadSavedSubtitleById(savedSubtitles[which].id, showToast = true)
            }
            .setNegativeButton("닫기", null)
            .show()
    }

    private fun adjustSync(deltaMs: Long) {
        syncOffsetMs += deltaMs
        updateSyncLabel()
        updateSubtitleOverlay()
    }

    private fun updateSyncLabel() {
        val sec = syncOffsetMs / 1000.0
        tvSyncOffset.text = String.format(Locale.US, "%+.1fs", sec)
    }

    private fun applySubtitleAppearance() {
        tvNativeSubtitle.setTextSize(TypedValue.COMPLEX_UNIT_SP, subtitleFontSp)
        tvNativeSubtitle.setTextColor(Color.WHITE)
        tvNativeSubtitle.setBackgroundColor(Color.TRANSPARENT)
        tvNativeSubtitle.setTypeface(Typeface.SANS_SERIF, Typeface.BOLD)
        tvNativeSubtitle.setShadowLayer(6f, 0f, 0f, Color.BLACK)
        tvNativeSubtitle.gravity = Gravity.CENTER

        val lp = tvNativeSubtitle.layoutParams as? FrameLayout.LayoutParams
        if (lp != null) {
            val marginPx = TypedValue.applyDimension(
                TypedValue.COMPLEX_UNIT_DIP,
                subtitleBottomMarginDp.toFloat(),
                resources.displayMetrics
            ).toInt()
            lp.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            lp.bottomMargin = marginPx
            tvNativeSubtitle.layoutParams = lp
        }

        tvSubStyleInfo.text = "크기 ${subtitleFontSp.toInt()}sp · 위치 ${subtitleBottomMarginDp}dp"
    }

    private fun updateSubtitleOverlay() {
        val sub = activeSubtitle
        if (sub == null || sub.cues.isEmpty()) {
            if (tvNativeSubtitle.visibility != View.GONE) {
                tvNativeSubtitle.text = ""
                tvNativeSubtitle.visibility = View.GONE
            }
            return
        }

        val currentMs = (currentVideoTimeSec * 1000.0).toLong() + syncOffsetMs
        val activeLines = sub.cues
            .filter { currentMs >= it.startMs && currentMs <= it.endMs }
            .map { it.plainText }

        val combined = activeLines.joinToString("\n").trim()
        if (combined.isBlank()) {
            if (lastRenderedSubtitleText.isNotEmpty()) {
                lastRenderedSubtitleText = ""
                tvNativeSubtitle.text = ""
                tvNativeSubtitle.visibility = View.GONE
            }
        } else if (combined != lastRenderedSubtitleText || tvNativeSubtitle.visibility != View.VISIBLE) {
            lastRenderedSubtitleText = combined
            tvNativeSubtitle.text = combined
            tvNativeSubtitle.visibility = View.VISIBLE
        }
    }

    private fun refreshSubtitleStatusUi() {
        val sub = activeSubtitle
        if (sub != null) {
            tvLoadedSubInfo.text = "${sub.title} (${sub.format}, ${sub.cues.size}줄)"
        } else if (tvLoadedSubInfo.text.toString() != "자막 꺼짐 ('최근'에서 다시 적용 가능)") {
            tvLoadedSubInfo.text = "적용된 자막 없음"
        }
        tvDetectedSubCount.text = "감지된 웹 자막: ${detectedRemoteSubtitles.size}개"
    }

    private fun setStatusBanner(msg: String) {
        tvStatusBanner.text = msg
        tvStatusBanner.visibility = if (msg.isBlank()) View.GONE else View.VISIBLE
    }

    private fun showAnissiaSearchDialog() {
        val initialQuery = inferSearchQueryFromPage()
        val input = EditText(this).apply {
            setText(initialQuery)
            hint = "애니메이션 제목 입력 (한글/영문)"
            inputType = InputType.TYPE_CLASS_TEXT
        }

        AlertDialog.Builder(this)
            .setTitle("애니시아 자막 검색")
            .setView(input)
            .setPositiveButton("검색") { _, _ ->
                val query = input.text.toString().trim()
                if (query.isNotEmpty()) {
                    searchAnissiaWithFallback(query)
                }
            }
            .setNegativeButton("취소", null)
            .show()
    }

    private fun inferSearchQueryFromPage(): String {
        return currentPageTitle
            .replace("ReAnime", "", ignoreCase = true)
            .replace(Regex("""\b(ep\.?|episode|화|자막|무료|다시보기)\b.*""", RegexOption.IGNORE_CASE), "")
            .trim()
    }

    private fun searchAnissiaWithFallback(query: String) {
        bgExecutor.execute {
            mainHandler.post { setStatusBanner("애니시아에서 '$query' 검색 중...") }
            var items = queryAnissiaList(query)

            if (items.isEmpty()) {
                val candidates = generateTitleCandidates(query)
                for (cand in candidates) {
                    if (cand.equals(query, ignoreCase = true)) continue
                    mainHandler.post { setStatusBanner("대체 제목 '$cand'로 애니시아 재검색 중...") }
                    items = queryAnissiaList(cand)
                    if (items.isNotEmpty()) break
                }
            }

            mainHandler.post {
                setStatusBanner("")
                if (items.isEmpty()) {
                    toast("애니시아에서 '$query' 자막 목록을 찾지 못했습니다.")
                } else if (items.size == 1) {
                    fetchAnissiaCaptions(items.first())
                } else {
                    showAnissiaResultDialog(items)
                }
            }
        }
    }

    private data class AnissiaAnimeItem(
        val animeNo: Int,
        val title: String,
        val episode: String
    )

    private fun queryAnissiaList(query: String): List<AnissiaAnimeItem> {
        return try {
            val encoded = URLEncoder.encode(query, "UTF-8")
            val body = httpGet("$ANISSIA_LIST_URL$encoded") ?: return emptyList()
            val root = JSONObject(body)
            val data = root.opt("data") as? JSONArray ?: return emptyList()
            val list = mutableListOf<AnissiaAnimeItem>()
            for (i in 0 until data.length()) {
                val obj = data.optJSONObject(i) ?: continue
                val no = obj.optInt("animeNo", -1)
                val title = obj.optString("subject", obj.optString("title", ""))
                val ep = obj.optString("episode", "")
                if (no > 0 && title.isNotBlank()) {
                    list.add(AnissiaAnimeItem(no, title, ep))
                }
            }
            list
        } catch (e: Exception) {
            Log.e(TAG, "Anissia list query failed for $query", e)
            emptyList()
        }
    }

    private fun generateTitleCandidates(query: String): List<String> {
        val candidates = linkedSetOf<String>()
        fetchAniListTitles(query).forEach { candidates.add(it) }
        translateTitleViaGoogle(query)?.let { candidates.add(it) }
        translateTitleViaGemini(query)?.let { candidates.add(it) }
        return candidates.toList()
    }

    private fun fetchAniListTitles(query: String): List<String> {
        return try {
            val gql = JSONObject().apply {
                put(
                    "query",
                    "query (\$s: String) { Media(search: \$s, type: ANIME) { title { romaji english native } synonyms } }"
                )
                put("variables", JSONObject().put("s", query))
            }
            val resp = httpPostJson(ANILIST_GRAPHQL_URL, gql.toString(), emptyMap()) ?: return emptyList()
            val media = JSONObject(resp)
                .optJSONObject("data")
                ?.optJSONObject("Media") ?: return emptyList()
            val titleObj = media.optJSONObject("title")
            val out = mutableListOf<String>()
            listOf("romaji", "english", "native").forEach { key ->
                val v = titleObj?.optString(key).orEmpty()
                if (v.isNotBlank()) out.add(v)
            }
            val syns = media.optJSONArray("synonyms")
            if (syns != null) {
                for (i in 0 until syns.length().coerceAtMost(4)) {
                    val s = syns.optString(i)
                    if (s.isNotBlank()) out.add(s)
                }
            }
            out
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun translateTitleViaGoogle(query: String): String? {
        return try {
            val encoded = URLEncoder.encode(query, "UTF-8")
            val url =
                "https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=en&dt=t&q=$encoded"
            val raw = httpGet(url) ?: return null
            val arr = JSONArray(raw)
            val sentences = arr.optJSONArray(0) ?: return null
            val sb = StringBuilder()
            for (i in 0 until sentences.length()) {
                val part = sentences.optJSONArray(i)?.optString(0)
                if (!part.isNullOrBlank()) sb.append(part)
            }
            sb.toString().trim().ifBlank { null }
        } catch (_: Exception) {
            null
        }
    }

    private fun translateTitleViaGemini(query: String): String? {
        val apiKey = getSavedApiKey()
        if (apiKey.isBlank()) return null
        val prompt =
            "Convert this anime title to its most common English or Japanese title for subtitle search. " +
                "Reply with ONLY the title, no extra words:\n$query"
        for (model in GEMINI_TITLE_FALLBACK_MODELS) {
            val result = callGeminiText(apiKey, model, prompt)
            if (!result.isNullOrBlank()) {
                return result.lineSequence().firstOrNull()?.trim()
            }
        }
        return null
    }

    private fun showAnissiaResultDialog(items: List<AnissiaAnimeItem>) {
        val labels = items.map { item ->
            if (item.episode.isNotBlank()) "${item.title} (${item.episode}화)" else item.title
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("애니시아 검색 결과 (${items.size}건)")
            .setItems(labels) { _, which ->
                fetchAnissiaCaptions(items[which])
            }
            .setNegativeButton("닫기", null)
            .show()
    }

    private fun fetchAnissiaCaptions(item: AnissiaAnimeItem) {
        bgExecutor.execute {
            mainHandler.post { setStatusBanner("'${item.title}' 자막 다운로드 중...") }
            try {
                val body = httpGet("$ANISSIA_CAPTION_URL${item.animeNo}")
                if (body.isNullOrBlank()) {
                    mainHandler.post {
                        setStatusBanner("")
                        toast("자막 데이터를 가져오지 못했습니다.")
                    }
                    return@execute
                }
                val root = JSONObject(body)
                val dataArr = root.opt("data") as? JSONArray ?: JSONArray()
                val captions = mutableListOf<Pair<String, String>>()
                for (i in 0 until dataArr.length()) {
                    val obj = dataArr.optJSONObject(i) ?: continue
                    val capText = obj.optString("caption", obj.optString("text", ""))
                    if (capText.isNotBlank()) {
                        val name = obj.optString("name", obj.optString("episode", "${i + 1}"))
                        captions.add(name to capText)
                    }
                }
                mainHandler.post {
                    setStatusBanner("")
                    if (captions.isEmpty()) {
                        toast("등록된 자막 파일이 없습니다.")
                    } else if (captions.size == 1) {
                        val (epLabel, rawText) = captions.first()
                        val parsed = parseSubtitleContent(rawText, "${item.title}_$epLabel.smi")
                        if (parsed != null) {
                            applyParsedSubtitle(parsed, "ANISSIA", persistToHistory = true)
                        } else {
                            toast("자막 파싱에 실패했습니다.")
                        }
                    } else {
                        val labels = captions.map { "${item.title} - ${it.first}" }.toTypedArray()
                        AlertDialog.Builder(this@MainActivity)
                            .setTitle("자막 에피소드 선택")
                            .setItems(labels) { _, idx ->
                                val (epLabel, rawText) = captions[idx]
                                val parsed = parseSubtitleContent(rawText, "${item.title}_$epLabel.smi")
                                if (parsed != null) {
                                    applyParsedSubtitle(parsed, "ANISSIA", persistToHistory = true)
                                } else {
                                    toast("자막 파싱에 실패했습니다.")
                                }
                            }
                            .setNegativeButton("취소", null)
                            .show()
                    }
                }
            } catch (e: Exception) {
                Log.e(TAG, "Failed to fetch Anissia caption", e)
                mainHandler.post {
                    setStatusBanner("")
                    toast("애니시아 자막 오류: ${e.message}")
                }
            }
        }
    }

    private fun startGeminiTranslationFlow(forceRetry: Boolean) {
        val apiKey = getSavedApiKey()
        if (apiKey.isBlank()) {
            toast("먼저 Gemini API 키를 입력하세요.")
            selectTab(2)
            showApiKeyDialog()
            return
        }

        val sourceSub = if (forceRetry && sourceSubtitleForTranslation != null) {
            sourceSubtitleForTranslation!!
        } else {
            activeSubtitle ?: sourceSubtitleForTranslation
        }

        if (sourceSub == null || sourceSub.cues.isEmpty()) {
            toast("번역할 원본 자막이 없습니다. 먼저 자막을 불러오세요.")
            return
        }

        sourceSubtitleForTranslation = sourceSub
        isTranslating = true
        cancelTranslationRequested = false
        layoutTranslateProgress.visibility = View.VISIBLE
        pbTranslateProgress.max = 100
        pbTranslateProgress.progress = 0
        tvTranslatePercent.text = "0%"
        setStatusBanner("Gemini AI 자막 번역 시작 (${sourceSub.cues.size}줄)...")

        bgExecutor.execute {
            val batchSize = 25
            val translatedCues = mutableListOf<SubtitleCue>()
            val total = sourceSub.cues.size

            var idx = 0
            while (idx < total) {
                if (cancelTranslationRequested) {
                    mainHandler.post {
                        finishTranslationUi(success = false, message = "번역이 취소되었습니다.")
                    }
                    return@execute
                }

                val endIdx = (idx + batchSize).coerceAtMost(total)
                val chunk = sourceSub.cues.subList(idx, endIdx)
                val translatedLines = translateCueChunkWithFallback(apiKey, chunk)

                for (i in chunk.indices) {
                    val origCue = chunk[i]
                    val koText = translatedLines.getOrNull(i)?.trim().orEmpty().ifBlank {
                        origCue.plainText
                    }
                    translatedCues.add(
                        origCue.copy(
                            rawText = koText.replace("\n", "\\N"),
                            plainText = koText
                        )
                    )
                }

                idx = endIdx
                val pct = ((idx * 100f) / total).toInt().coerceIn(0, 100)
                mainHandler.post {
                    pbTranslateProgress.progress = pct
                    tvTranslatePercent.text = "$pct%"
                    setStatusBanner("Gemini 번역 진행 중: $idx / $total ($pct%)")
                }
            }

            val translatedTitle = "${sourceSub.title} [한글 AI]"
            val translatedSub = ParsedSubtitle(
                title = translatedTitle,
                format = "ASS",
                cues = translatedCues,
                rawAssContent = buildAssDocument(translatedTitle, translatedCues)
            )

            mainHandler.post {
                applyParsedSubtitle(translatedSub, "AI_KO", persistToHistory = true)
                finishTranslationUi(success = true, message = "번역 완료: $translatedTitle")
            }
        }
    }

    private fun finishTranslationUi(success: Boolean, message: String) {
        isTranslating = false
        cancelTranslationRequested = false
        layoutTranslateProgress.visibility = View.GONE
        setStatusBanner(message)
        toast(message)
        if (!success) {
            mainHandler.postDelayed({
                if (!isTranslating) setStatusBanner("")
            }, 3000L)
        }
    }

    private fun translateCueChunkWithFallback(
        apiKey: String,
        chunk: List<SubtitleCue>
    ): List<String> {
        val numberedInput = chunk.mapIndexed { i, cue ->
            "${i + 1}|${cue.plainText.replace("\n", " / ")}"
        }.joinToString("\n")

        val prompt = """
            You are an anime subtitle translator translating into natural Korean.
            Rules:
            - Keep Japanese character names in Japanese order (e.g. 우치하 이타치, not 이타치 우치하).
            - Preserve natural honorifics (-씨, -군, -짱, -님, 선배, 형, 누나 etc. when appropriate) and casual speech between friends.
            - Keep exact line count (${chunk.size} lines). Each output line must start with "<number>|" matching the input index.
            - Output ONLY the translated lines, with no explanations or markdown code fences.

            Lines:
            $numberedInput
        """.trimIndent()

        for (model in GEMINI_TRANSLATE_MODELS) {
            val rawResponse = callGeminiText(apiKey, model, prompt) ?: continue
            val parsedMap = mutableMapOf<Int, String>()
            for (line in rawResponse.lines()) {
                val trimmed = line.trim().removePrefix("```").trim()
                val pipeIdx = trimmed.indexOf('|')
                if (pipeIdx > 0) {
                    val num = trimmed.substring(0, pipeIdx).trim().toIntOrNull()
                    val text = trimmed.substring(pipeIdx + 1).trim()
                    if (num != null && num in 1..chunk.size && text.isNotBlank()) {
                        parsedMap[num] = text
                    }
                }
            }
            if (parsedMap.size >= (chunk.size * 0.7).toInt().coerceAtLeast(1)) {
                return (1..chunk.size).map { n ->
                    parsedMap[n] ?: chunk[n - 1].plainText
                }
            }
        }

        return chunk.map { it.plainText }
    }

    private fun callGeminiText(apiKey: String, model: String, prompt: String): String? {
        return try {
            val endpoint = "$GEMINI_ENDPOINT_PREFIX$model:generateContent"
            val payload = JSONObject().apply {
                put(
                    "contents",
                    JSONArray().put(
                        JSONObject().put(
                            "parts",
                            JSONArray().put(JSONObject().put("text", prompt))
                        )
                    )
                )
            }
            val resp = httpPostJson(
                urlStr = endpoint,
                jsonBody = payload.toString(),
                headers = mapOf("x-goog-api-key" to apiKey)
            ) ?: return null

            val root = JSONObject(resp)
            val candidates = root.optJSONArray("candidates") ?: return null
            val first = candidates.optJSONObject(0) ?: return null
            val parts = first
                .optJSONObject("content")
                ?.optJSONArray("parts") ?: return null
            val sb = StringBuilder()
            for (i in 0 until parts.length()) {
                val txt = parts.optJSONObject(i)?.optString("text")
                if (!txt.isNullOrEmpty()) sb.append(txt)
            }
            sb.toString().trim().ifBlank { null }
        } catch (e: Exception) {
            Log.e(TAG, "Gemini call failed for model=$model", e)
            null
        }
    }

    private fun getSavedApiKey(): String =
        prefs.getString(KEY_API_KEY, "").orEmpty().trim()

    private fun showApiKeyDialog() {
        val edit = EditText(this).apply {
            setText(getSavedApiKey())
            hint = "AIza..."
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
        }

        AlertDialog.Builder(this)
            .setTitle("Gemini API 키 설정")
            .setView(edit)
            .setPositiveButton("저장") { _, _ ->
                val key = edit.text.toString().trim()
                prefs.edit().putString(KEY_API_KEY, key).apply()
                toast(if (key.isNotEmpty()) "Gemini API 키가 저장되었습니다." else "API 키가 삭제되었습니다.")
            }
            .setNegativeButton("취소", null)
            .show()
    }

    private fun httpGet(urlStr: String): String? {
        var conn: HttpURLConnection? = null
        return try {
            conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 12_000
                readTimeout = 20_000
                setRequestProperty("User-Agent", "Mozilla/5.0")
            }
            val code = conn.responseCode
            val stream = if (code in 200..299) conn.inputStream else conn.errorStream
            if (code !in 200..299 || stream == null) return null
            BufferedReader(InputStreamReader(stream, Charsets.UTF_8)).use { it.readText() }
        } catch (e: Exception) {
            Log.e(TAG, "GET failed: $urlStr", e)
            null
        } finally {
            conn?.disconnect()
        }
    }

    private fun httpPostJson(
        urlStr: String,
        jsonBody: String,
        headers: Map<String, String>
    ): String? {
        var conn: HttpURLConnection? = null
        return try {
            conn = (URL(urlStr).openConnection() as HttpURLConnection).apply {
                requestMethod = "POST"
                doOutput = true
                connectTimeout = 15_000
                readTimeout = 35_000
                setRequestProperty("Content-Type", "application/json; charset=UTF-8")
                headers.forEach { (k, v) -> setRequestProperty(k, v) }
            }
            conn.outputStream.use { os ->
                os.write(jsonBody.toByteArray(Charsets.UTF_8))
                os.flush()
            }
            val code = conn.responseCode
            val stream = if (code in 200..299) conn.inputStream else conn.errorStream
            if (code !in 200..299 || stream == null) return null
            BufferedReader(InputStreamReader(stream, Charsets.UTF_8)).use { it.readText() }
        } catch (e: Exception) {
            Log.e(TAG, "POST failed: $urlStr", e)
            null
        } finally {
            conn?.disconnect()
        }
    }

    private fun toast(msg: String) {
        if (!isDestroyedActivity) {
            Toast.makeText(this, msg, Toast.LENGTH_SHORT).show()
        }
    }

    override fun onResume() {
        super.onResume()
        webView?.onResume()
        webView?.resumeTimers()
    }

    override fun onPause() {
        webView?.onPause()
        webView?.pauseTimers()
        super.onPause()
    }

    override fun onDestroy() {
        isDestroyedActivity = true
        mainHandler.removeCallbacks(subtitleTickRunnable)
        mainHandler.removeCallbacks(hideOverlayRunnable)
        bgExecutor.shutdownNow()
        runCatching {
            webView?.stopLoading()
            webView?.destroy()
        }
        super.onDestroy()
    }
}
