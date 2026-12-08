package com.reanime.app

import android.animation.ValueAnimator
import android.annotation.SuppressLint
import android.app.AlertDialog
import android.content.Context
import android.content.Intent
import android.content.SharedPreferences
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
import android.provider.OpenableColumns
import android.text.InputType
import android.text.SpannableStringBuilder
import android.text.Spanned
import android.text.style.ForegroundColorSpan
import android.text.style.StyleSpan
import android.util.Base64
import android.util.Log
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.WindowInsets
import android.view.WindowInsetsController
import android.view.WindowManager
import android.view.animation.DecelerateInterpolator
import android.webkit.CookieManager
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
import android.widget.ScrollView
import android.widget.TextView
import android.widget.Toast
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.ActivityResultLauncher
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.view.ViewCompat
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.lifecycle.lifecycleScope
import androidx.webkit.ScriptHandler
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.delay
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.json.JSONArray
import org.json.JSONObject
import java.io.BufferedInputStream
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.FileInputStream
import java.io.FileOutputStream
import java.io.InputStream
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder
import java.nio.charset.Charset
import java.nio.charset.StandardCharsets
import java.util.Locale
import java.util.regex.Pattern
import java.util.zip.ZipEntry
import java.util.zip.ZipInputStream
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt

class MainActivity : AppCompatActivity() {

    private val TAG = "ReanimeApp"
    private val HOME_URL = "https://reanime.cz/"
    private val ANISSIA_HOME_URL = "https://anissia.net/"
    private val PREFS_NAME = "reanime_native_prefs"
    private val KEY_GEMINI_API_KEY = "gemini_api_key"
    private val KEY_GEMINI_MODEL_OVERRIDE = "gemini_model_override"
    private val KEY_SUB_OFFSET_MS = "sub_offset_ms"
    private val KEY_SUB_FONT_SP = "sub_font_sp"
    private val KEY_SUB_BOTTOM_MARGIN_DP = "sub_bottom_margin_dp"
    private val KEY_RECENT_SUBS_JSON = "recent_subs_json"
    private val MAX_RECENT_SUBS = 10

    // Core Views
    private lateinit var webView: WebView
    private lateinit var fullscreenContainer: FrameLayout
    private lateinit var tvNativeSubtitle: TextView
    private lateinit var controlOverlay: View
    private lateinit var btnToggleMenu: View
    private lateinit var menuContainer: View
    private lateinit var btnClosePanel: View

    // Tabs & Pages
    private lateinit var btnTabSub: View
    private lateinit var btnTabSync: View
    private lateinit var btnTabApi: View
    private lateinit var pageSubtitles: View
    private lateinit var pageSyncAndStyle: View
    private lateinit var pageApiSettings: View

    // Subtitle Tab Views
    private lateinit var btnLoadAss: View
    private lateinit var btnAnissiaSub: View
    private lateinit var btnRecentSubs: View
    private lateinit var btnClearSub: View
    private lateinit var btnAiTranslate: View
    private lateinit var btnRetryTranslate: View
    private lateinit var layoutTranslateProgress: View
    private lateinit var pbTranslateProgress: ProgressBar
    private lateinit var tvTranslatePercent: TextView

    // Sync & Style Tab Views
    private lateinit var btnSyncMinus01: View
    private lateinit var btnSyncPlus01: View
    private lateinit var btnSyncMinus1: View
    private lateinit var btnSyncPlus1: View
    private lateinit var tvSyncOffset: TextView
    private lateinit var btnFontMinus: View
    private lateinit var btnFontPlus: View
    private lateinit var btnPosUp: View
    private lateinit var btnPosDown: View
    private lateinit var tvSubStyleInfo: TextView

    // API Tab Views
    private lateinit var btnApiKey: View
    private lateinit var btnReloadPage: View
    private lateinit var tvStatusBanner: TextView
    private lateinit var tvLoadedSubInfo: TextView
    private lateinit var tvDetectedSubCount: TextView

    // WebView & Fullscreen State
    private var customView: View? = null
    private var customViewCallback: WebChromeClient.CustomViewCallback? = null
    private var isFullscreenMode = false
    private var isMenuExpanded = false
    private var activeTabIndex = 0
    private var docStartScriptHandler: ScriptHandler? = null

    // Subtitle & Playback State
    private var subtitleCues: MutableList<SubtitleCue> = mutableListOf()
    private var activeSubtitleSourceName: String = ""
    private var isCurrentSubtitleTranslated: Boolean = false
    private var syncOffsetMs: Long = 0L
    private var subFontSp: Float = 18f
    private var subBottomMarginDp: Int = 44
    private var currentVideoTimeMs: Long = 0L
    private var lastDetectedVideoTimeMs: Long = -1L
    private var lastVideoAdvanceWallMs: Long = 0L
    private var isVideoPlayingHint: Boolean = false
    private var playerControlsVisible: Boolean = true
    private var lastPageTitle: String = ""
    private var lastPageUrl: String = HOME_URL
    private var capturedSubtitles: MutableList<CapturedSubtitle> = mutableListOf()
    private var lastAutoSearchQuery: String = ""
    private var lastAutoSearchWallMs: Long = 0L
    private var isReplacingSearchInput: Boolean = false

    // AI Translation State
    private var translateJob: Job? = null
    private var isTranslating: Boolean = false
    private var lastTranslationFailed: Boolean = false
    private var untranslatedSnapshot: List<SubtitleCue>? = null

    // In-app Anissia Browser Dialog State
    private var anissiaDialog: AlertDialog? = null
    private var anissiaWebView: WebView? = null
    private var anissiaCurrentUrl: String = ANISSIA_HOME_URL
    private var anissiaBackPressedCallback: OnBackPressedCallback? = null

    private lateinit var prefs: SharedPreferences
    private val mainHandler = Handler(Looper.getMainLooper())
    private lateinit var filePickerLauncher: ActivityResultLauncher<Array<String>>

    private val subtitleLoopRunnable = object : Runnable {
        override fun run() {
            updateSubtitleDisplay()
            mainHandler.postDelayed(this, 65L)
        }
    }

    private val hideOverlayRunnable = Runnable {
        if (!isMenuExpanded && !isFullscreenMode && !playerControlsVisible) {
            setOverlayVisible(false)
        }
    }

    data class SubtitleCue(
        val startMs: Long,
        val endMs: Long,
        val text: String,
        val rawPrefix: String = "",
        val styleName: String = "Default"
    )

    data class CapturedSubtitle(
        val url: String,
        val format: String,
        val content: String,
        val detectedAtMs: Long
    )

    data class RecentSubtitleEntry(
        val name: String,
        val content: String,
        val isTranslated: Boolean,
        val savedAtMs: Long
    )

    private val adBlockedDomains = setOf(
        "doubleclick.net",
        "googlesyndication.com",
        "googleadservices.com",
        "adservice.google.com",
        "adnxs.com",
        "rubiconproject.com",
        "pubmatic.com",
        "criteo.com",
        "taboola.com",
        "outbrain.com",
        "popads.net",
        "popcash.net",
        "propellerads.com",
        "juicyads.com",
        "exoclick.com",
        "trafficjunky.com",
        "hilltopads.com",
        "adsterra.com",
        "revcontent.com",
        "mgid.com",
        "scorecardresearch.com",
        "quantserve.com",
        "histats.com",
        "flagcounter.com",
        "amung.us",
        "whos.amung.us",
        "statcounter.com",
        "yandexmetrica.com",
        "mc.yandex.ru"
    )

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        prefs = getSharedPreferences(PREFS_NAME, Context.MODE_PRIVATE)
        loadSavedPreferences()

        WindowCompat.setDecorFitsSystemWindows(window, false)
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
            window.attributes.layoutInDisplayCutoutMode =
                WindowManager.LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES
        }

        setContentView(R.layout.activity_main)

        initViews()
        applyEdgeToEdgeInsets()
        setupFilePicker()
        setupListeners()
        setupWebView()
        setupBackNavigation()

        switchTab(0)
        refreshSyncAndStyleLabels()
        refreshStatusLabels()
        setMenuExpanded(false, animate = false)
        updateToggleButtonAppearance()

        webView.loadUrl(HOME_URL)
        mainHandler.post(subtitleLoopRunnable)
    }

    private fun loadSavedPreferences() {
        syncOffsetMs = prefs.getLong(KEY_SUB_OFFSET_MS, 0L)
        subFontSp = prefs.getFloat(KEY_SUB_FONT_SP, 18f).coerceIn(11f, 38f)
        subBottomMarginDp = prefs.getInt(KEY_SUB_BOTTOM_MARGIN_DP, 44).coerceIn(8, 260)
    }

    private fun initViews() {
        webView = findViewById(R.id.webView)
        fullscreenContainer = findViewById(R.id.fullscreenContainer)
        tvNativeSubtitle = findViewById(R.id.tvNativeSubtitle)
        controlOverlay = findViewById(R.id.controlOverlay)
        btnToggleMenu = findViewById(R.id.btnToggleMenu)
        menuContainer = findViewById(R.id.menuContainer)
        btnClosePanel = findViewById(R.id.btnClosePanel)

        btnTabSub = findViewById(R.id.btnTabSub)
        btnTabSync = findViewById(R.id.btnTabSync)
        btnTabApi = findViewById(R.id.btnTabApi)
        pageSubtitles = findViewById(R.id.pageSubtitles)
        pageSyncAndStyle = findViewById(R.id.pageSyncAndStyle)
        pageApiSettings = findViewById(R.id.pageApiSettings)

        btnLoadAss = findViewById(R.id.btnLoadAss)
        btnAnissiaSub = findViewById(R.id.btnAnissiaSub)
        btnRecentSubs = findViewById(R.id.btnRecentSubs)
        btnClearSub = findViewById(R.id.btnClearSub)
        btnAiTranslate = findViewById(R.id.btnAiTranslate)
        btnRetryTranslate = findViewById(R.id.btnRetryTranslate)
        layoutTranslateProgress = findViewById(R.id.layoutTranslateProgress)
        pbTranslateProgress = findViewById(R.id.pbTranslateProgress)
        tvTranslatePercent = findViewById(R.id.tvTranslatePercent)

        btnSyncMinus01 = findViewById(R.id.btnSyncMinus01)
        btnSyncPlus01 = findViewById(R.id.btnSyncPlus01)
        btnSyncMinus1 = findViewById(R.id.btnSyncMinus1)
        btnSyncPlus1 = findViewById(R.id.btnSyncPlus1)
        tvSyncOffset = findViewById(R.id.tvSyncOffset)
        btnFontMinus = findViewById(R.id.btnFontMinus)
        btnFontPlus = findViewById(R.id.btnFontPlus)
        btnPosUp = findViewById(R.id.btnPosUp)
        btnPosDown = findViewById(R.id.btnPosDown)
        tvSubStyleInfo = findViewById(R.id.tvSubStyleInfo)

        btnApiKey = findViewById(R.id.btnApiKey)
        btnReloadPage = findViewById(R.id.btnReloadPage)
        tvStatusBanner = findViewById(R.id.tvStatusBanner)
        tvLoadedSubInfo = findViewById(R.id.tvLoadedSubInfo)
        tvDetectedSubCount = findViewById(R.id.tvDetectedSubCount)

        tvNativeSubtitle.setShadowLayer(7f, 0f, 0f, Color.BLACK)
        tvNativeSubtitle.setTextColor(Color.WHITE)
        tvNativeSubtitle.setBackgroundColor(Color.TRANSPARENT)
        layoutTranslateProgress.visibility = View.GONE
        btnRetryTranslate.visibility = View.GONE
    }

    private fun applyEdgeToEdgeInsets() {
        val rootView = findViewById<View>(android.R.id.content)
        ViewCompat.setOnApplyWindowInsetsListener(rootView) { _, windowInsets ->
            val systemBars = windowInsets.getInsets(WindowInsetsCompat.Type.systemBars())
            val cutout = windowInsets.getInsets(WindowInsetsCompat.Type.displayCutout())
            val topInset = max(systemBars.top, cutout.top)
            val bottomInset = max(systemBars.bottom, cutout.bottom)
            val leftInset = max(systemBars.left, cutout.left)
            val rightInset = max(systemBars.right, cutout.right)

            webView.setPadding(leftInset, if (isFullscreenMode) 0 else topInset, rightInset, 0)
            controlOverlay.setPadding(
                leftInset + dpToPx(8),
                topInset + dpToPx(8),
                rightInset + dpToPx(8),
                bottomInset + dpToPx(8)
            )
            applySubtitlePositionAndSize()
            windowInsets
        }
    }

    private fun setupFilePicker() {
        filePickerLauncher = registerForActivityResult(
            ActivityResultContracts.OpenDocument()
        ) { uri: Uri? ->
            uri ?: return@registerForActivityResult
            try {
                contentResolver.takePersistableUriPermission(
                    uri,
                    Intent.FLAG_GRANT_READ_URI_PERMISSION
                )
            } catch (_: Exception) {
            }
            loadSubtitleFromUri(uri)
        }
    }

    private fun setupListeners() {
        btnToggleMenu.setOnClickListener {
            bumpOverlayActivity()
            setMenuExpanded(!isMenuExpanded, animate = true)
        }

        btnClosePanel.setOnClickListener {
            bumpOverlayActivity()
            setMenuExpanded(false, animate = true)
        }

        btnTabSub.setOnClickListener {
            bumpOverlayActivity()
            switchTab(0)
        }
        btnTabSync.setOnClickListener {
            bumpOverlayActivity()
            switchTab(1)
        }
        btnTabApi.setOnClickListener {
            bumpOverlayActivity()
            switchTab(2)
        }

        btnLoadAss.setOnClickListener {
            bumpOverlayActivity()
            filePickerLauncher.launch(
                arrayOf(
                    "*/*"
                )
            )
        }

        btnAnissiaSub.setOnClickListener {
            bumpOverlayActivity()
            handleAnissiaButtonClick()
        }

        btnRecentSubs.setOnClickListener {
            bumpOverlayActivity()
            showRecentSubtitlesDialog()
        }

        // 자막 끄기 버튼은 기존 로드된 자막/번역 상태를 지우지 않고 자막 표시만 끔
        btnClearSub.setOnClickListener {
            bumpOverlayActivity()
            turnOffSubtitleDisplayOnly()
        }

        btnAiTranslate.setOnClickListener {
            bumpOverlayActivity()
            startAiTranslation(retryFailedOnly = false)
        }

        btnRetryTranslate.setOnClickListener {
            bumpOverlayActivity()
            startAiTranslation(retryFailedOnly = true)
        }

        btnSyncMinus01.setOnClickListener { adjustSyncOffset(-100L) }
        btnSyncPlus01.setOnClickListener { adjustSyncOffset(+100L) }
        btnSyncMinus1.setOnClickListener { adjustSyncOffset(-1000L) }
        btnSyncPlus1.setOnClickListener { adjustSyncOffset(+1000L) }

        tvSyncOffset.setOnClickListener {
            bumpOverlayActivity()
            syncOffsetMs = 0L
            prefs.edit().putLong(KEY_SUB_OFFSET_MS, 0L).apply()
            refreshSyncAndStyleLabels()
            Toast.makeText(this, "싱크를 0.0s로 초기화했습니다.", Toast.LENGTH_SHORT).show()
        }

        btnFontMinus.setOnClickListener { adjustFontSize(-1.5f) }
        btnFontPlus.setOnClickListener { adjustFontSize(+1.5f) }
        btnPosUp.setOnClickListener { adjustSubPosition(+12) }
        btnPosDown.setOnClickListener { adjustSubPosition(-12) }

        tvSubStyleInfo.setOnClickListener {
            bumpOverlayActivity()
            subFontSp = 18f
            subBottomMarginDp = 44
            prefs.edit()
                .putFloat(KEY_SUB_FONT_SP, subFontSp)
                .putInt(KEY_SUB_BOTTOM_MARGIN_DP, subBottomMarginDp)
                .apply()
            applySubtitlePositionAndSize()
            refreshSyncAndStyleLabels()
            Toast.makeText(this, "자막 크기와 위치를 기본값으로 초기화했습니다.", Toast.LENGTH_SHORT).show()
        }

        btnApiKey.setOnClickListener {
            bumpOverlayActivity()
            showApiKeyDialog()
        }

        btnReloadPage.setOnClickListener {
            bumpOverlayActivity()
            val targetUrl = webView.url?.takeIf { it.isNotBlank() } ?: HOME_URL
            webView.loadUrl(targetUrl)
            updateStatusBanner("페이지 새로고침 중...")
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun setupWebView() {
        val cookieManager = CookieManager.getInstance()
        cookieManager.setAcceptCookie(true)
        cookieManager.setAcceptThirdPartyCookies(webView, true)

        webView.setBackgroundColor(Color.BLACK)
        webView.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            databaseEnabled = true
            mediaPlaybackRequiresUserGesture = false
            mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            loadWithOverviewMode = true
            useWideViewPort = true
            builtInZoomControls = false
            displayZoomControls = false
            setSupportMultipleWindows(false)
            allowFileAccess = true
            allowContentAccess = true
            cacheMode = WebSettings.LOAD_DEFAULT
            userAgentString =
                "Mozilla/5.0 (Linux; Android 15; SM-S938N) AppleWebKit/537.36 " +
                "(KHTML, like Gecko) Chrome/131.0.0.0 Mobile Safari/537.36"
        }

        webView.addJavascriptInterface(NativeBridge(), "NativeBridge")

        if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT)) {
            docStartScriptHandler = WebViewCompat.addDocumentStartJavaScript(
                webView,
                buildInjectedPageScript(),
                setOf("*")
            )
        }

        webView.webViewClient = object : WebViewClient() {
            override fun shouldInterceptRequest(
                view: WebView?,
                request: WebResourceRequest?
            ): WebResourceResponse? {
                val req = request ?: return null
                val urlStr = req.url?.toString() ?: return null
                if (isAdUrl(urlStr)) {
                    return WebResourceResponse(
                        "text/plain",
                        "UTF-8",
                        204,
                        "No Content",
                        emptyMap(),
                        "".byteInputStream()
                    )
                }
                return super.shouldInterceptRequest(view, req)
            }

            override fun shouldOverrideUrlLoading(
                view: WebView?,
                request: WebResourceRequest?
            ): Boolean {
                val uri = request?.url ?: return false
                val scheme = uri.scheme?.lowercase(Locale.ROOT) ?: return false
                if (scheme == "intent" || scheme == "market" || scheme == "tel" || scheme == "mailto") {
                    return true
                }
                if (scheme != "http" && scheme != "https") {
                    return true
                }
                val host = uri.host?.lowercase(Locale.ROOT) ?: ""
                if (isAdDomain(host)) {
                    return true
                }
                val currentHost = Uri.parse(view?.url ?: HOME_URL).host?.lowercase(Locale.ROOT) ?: ""
                if (host.isNotEmpty() && currentHost.isNotEmpty() && host != currentHost) {
                    if (!host.contains("reanime") && !host.contains("anissia")) {
                        view?.loadUrl(uri.toString())
                        return true
                    }
                }
                return false
            }

            override fun onPageStarted(view: WebView?, url: String?, favicon: android.graphics.Bitmap?) {
                super.onPageStarted(view, url, favicon)
                if (!url.isNullOrBlank()) {
                    lastPageUrl = url
                }
                updateStatusBanner("페이지 로딩 중...")
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                if (!url.isNullOrBlank()) {
                    lastPageUrl = url
                }
                val title = view?.title ?: ""
                if (title.isNotBlank()) {
                    lastPageTitle = title
                }
                if (docStartScriptHandler == null) {
                    view?.evaluateJavascript(buildInjectedPageScript(), null)
                }
                view?.evaluateJavascript(buildHookMediaAndSearchScript(), null)
                updateStatusBanner("준비 완료")
            }
        }

        webView.webChromeClient = object : WebChromeClient() {
            override fun onReceivedTitle(view: WebView?, title: String?) {
                super.onReceivedTitle(view, title)
                if (!title.isNullOrBlank()) {
                    lastPageTitle = title
                }
            }

            override fun onCreateWindow(
                view: WebView?,
                isDialog: Boolean,
                isUserGesture: Boolean,
                resultMsg: android.os.Message?
            ): Boolean {
                // 팝업 창 차단 (원치 않는 외부 광고 탭 차단)
                return false
            }

            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (customView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                customView = view
                customViewCallback = callback
                enterFullscreenMode(view)
            }

            override fun onHideCustomView() {
                exitFullscreenMode()
            }

            override fun onConsoleMessage(consoleMessage: android.webkit.ConsoleMessage?): Boolean {
                return true
            }
        }
    }

    private fun setupBackNavigation() {
        onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                if (isMenuExpanded) {
                    setMenuExpanded(false, animate = true)
                    return
                }
                if (customView != null) {
                    exitFullscreenMode()
                    return
                }
                if (webView.canGoBack()) {
                    webView.goBack()
                } else {
                    finish()
                }
            }
        })
    }

    private fun enterFullscreenMode(view: View?) {
        if (view == null) return
        isFullscreenMode = true
        setMenuExpanded(false, animate = false)
        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE

        webView.visibility = View.GONE
        fullscreenContainer.visibility = View.VISIBLE
        fullscreenContainer.removeAllViews()
        fullscreenContainer.addView(
            view,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )

        applySystemBarsFullscreen(true)
        updateToggleButtonAppearance()
        applySubtitlePositionAndSize()
        bumpOverlayActivity()
    }

    private fun exitFullscreenMode() {
        isFullscreenMode = false
        requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED

        fullscreenContainer.removeAllViews()
        fullscreenContainer.visibility = View.GONE
        webView.visibility = View.VISIBLE
        customView = null
        customViewCallback?.onCustomViewHidden()
        customViewCallback = null

        applySystemBarsFullscreen(false)
        updateToggleButtonAppearance()
        applySubtitlePositionAndSize()
        setOverlayVisible(true)
    }

    override fun onConfigurationChanged(newConfig: Configuration) {
        super.onConfigurationChanged(newConfig)
        applySubtitlePositionAndSize()
        updateToggleButtonAppearance()
    }

    private fun applySystemBarsFullscreen(fullscreen: Boolean) {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
            val controller = window.insetsController
            if (fullscreen) {
                controller?.hide(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
                controller?.systemBarsBehavior =
                    WindowInsetsController.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
            } else {
                controller?.show(WindowInsets.Type.statusBars() or WindowInsets.Type.navigationBars())
            }
        } else {
            @Suppress("DEPRECATION")
            if (fullscreen) {
                window.decorView.systemUiVisibility =
                    View.SYSTEM_UI_FLAG_FULLSCREEN or
                    View.SYSTEM_UI_FLAG_HIDE_NAVIGATION or
                    View.SYSTEM_UI_FLAG_IMMERSIVE_STICKY
            } else {
                window.decorView.systemUiVisibility = View.SYSTEM_UI_FLAG_LAYOUT_STABLE
            }
        }
    }

    private fun updateToggleButtonAppearance() {
        val sizeDp = if (isFullscreenMode) 34 else 60
        val px = dpToPx(sizeDp)
        val lp = btnToggleMenu.layoutParams
        if (lp.width != px || lp.height != px) {
            lp.width = px
            lp.height = px
            btnToggleMenu.layoutParams = lp
        }
        val bg = GradientDrawable().apply {
            shape = GradientDrawable.OVAL
            if (isFullscreenMode) {
                setColor(Color.argb(115, 20, 22, 28))
                setStroke(0, Color.TRANSPARENT)
            } else {
                setColor(Color.argb(215, 28, 32, 42))
                setStroke(dpToPx(1), Color.argb(90, 255, 255, 255))
            }
        }
        btnToggleMenu.background = bg
        if (btnToggleMenu is TextView) {
            (btnToggleMenu as TextView).textSize = if (isFullscreenMode) 18f else 26f
            (btnToggleMenu as TextView).setTextColor(
                if (isFullscreenMode) Color.argb(200, 255, 255, 255) else Color.WHITE
            )
        }
    }

    private fun setMenuExpanded(expand: Boolean, animate: Boolean) {
        isMenuExpanded = expand
        bumpOverlayActivity()
        if (expand) {
            menuContainer.visibility = View.VISIBLE
            if (animate) {
                menuContainer.alpha = 0f
                menuContainer.translationY = dpToPx(14).toFloat()
                menuContainer.animate()
                    .alpha(1f)
                    .translationY(0f)
                    .setDuration(180L)
                    .setInterpolator(DecelerateInterpolator())
                    .start()
            } else {
                menuContainer.alpha = 1f
                menuContainer.translationY = 0f
            }
        } else {
            if (animate && menuContainer.visibility == View.VISIBLE) {
                menuContainer.animate()
                    .alpha(0f)
                    .translationY(dpToPx(10).toFloat())
                    .setDuration(140L)
                    .withEndAction {
                        if (!isMenuExpanded) {
                            menuContainer.visibility = View.GONE
                        }
                    }
                    .start()
            } else {
                menuContainer.visibility = View.GONE
            }
        }
    }

    private fun switchTab(index: Int) {
        activeTabIndex = index.coerceIn(0, 2)
        pageSubtitles.visibility = if (activeTabIndex == 0) View.VISIBLE else View.GONE
        pageSyncAndStyle.visibility = if (activeTabIndex == 1) View.VISIBLE else View.GONE
        pageApiSettings.visibility = if (activeTabIndex == 2) View.VISIBLE else View.GONE

        btnTabSub.isSelected = activeTabIndex == 0
        btnTabSync.isSelected = activeTabIndex == 1
        btnTabApi.isSelected = activeTabIndex == 2
    }

    private fun setOverlayVisible(visible: Boolean) {
        controlOverlay.visibility = if (visible) View.VISIBLE else View.GONE
    }

    private fun bumpOverlayActivity() {
        setOverlayVisible(true)
        mainHandler.removeCallbacks(hideOverlayRunnable)
        if (isFullscreenMode && !isMenuExpanded) {
            mainHandler.postDelayed(hideOverlayRunnable, 3500L)
        }
    }

    private fun isAdUrl(url: String): Boolean {
        val lower = url.lowercase(Locale.ROOT)
        if (lower.contains("/ads/") || lower.contains("adserver") || lower.contains("doubleclick")) {
            return true
        }
        val host = Uri.parse(url).host?.lowercase(Locale.ROOT) ?: return false
        return isAdDomain(host)
    }

    private fun isAdDomain(host: String): Boolean {
        if (host.isBlank()) return false
        if (host in adBlockedDomains) return true
        return adBlockedDomains.any { domain -> host.endsWith(".$domain") }
    }

    private fun buildInjectedPageScript(): String {
        return """
            (function() {
                if (window.__reanimeInjected) return;
                window.__reanimeInjected = true;

                const style = document.createElement('style');
                style.id = 'reanime-hide-orig-sub';
                style.textContent = `
                    video::cue { opacity: 0 !important; color: transparent !important; background: transparent !important; }
                    .jw-captions, .vjs-text-track-display, .plyr__captions, .artplayer-subtitle,
                    [class*="subtitle"], [class*="subtitles"], [class*="caption"], [id*="subtitle"] {
                        opacity: 0 !important;
                    }
                    iframe[src*="ads"], iframe[src*="doubleclick"], [id*="ad-container"], [class*="popup-ad"] {
                        display: none !important;
                        pointer-events: none !important;
                    }
                `;
                (document.head || document.documentElement).appendChild(style);

                function notifyNativeSubCandidate(text, url) {
                    if (!text || typeof text !== 'string') return;
                    if (text.length < 15 || text.length > 5000000) return;
                    const trimmed = text.trim();
                    if (
                        trimmed.startsWith('WEBVTT') ||
                        trimmed.includes('[Script Info]') ||
                        trimmed.includes('[V4+ Styles]') ||
                        trimmed.includes('[Events]') ||
                        /\d{2}:\d{2}:\d{2}[,\.]\d{2,3}\s*-->\s*\d{2}:\d{2}:\d{2}[,\.]\d{2,3}/.test(trimmed)
                    ) {
                        if (window.NativeBridge && window.NativeBridge.onSubtitleIntercepted) {
                            window.NativeBridge.onSubtitleIntercepted(trimmed, url || location.href);
                        }
                    }
                }

                const origFetch = window.fetch;
                if (origFetch) {
                    window.fetch = async function(...args) {
                        const res = await origFetch.apply(this, args);
                        try {
                            const reqUrl = (typeof args[0] === 'string') ? args[0] : (args[0] && args[0].url) || res.url || '';
                            if (/\.(ass|srt|vtt|smi|sub|txt)(\?|$)/i.test(reqUrl) || reqUrl.includes('sub')) {
                                const clone = res.clone();
                                clone.text().then(t => notifyNativeSubCandidate(t, reqUrl)).catch(() => {});
                            }
                        } catch (_) {}
                        return res;
                    };
                }

                const origOpen = XMLHttpRequest.prototype.open;
                const origSend = XMLHttpRequest.prototype.send;
                XMLHttpRequest.prototype.open = function(method, url, ...rest) {
                    this.__reanimeUrl = url;
                    return origOpen.call(this, method, url, ...rest);
                };
                XMLHttpRequest.prototype.send = function(...args) {
                    this.addEventListener('load', function() {
                        try {
                            if (this.responseType === '' || this.responseType === 'text') {
                                notifyNativeSubCandidate(this.responseText, this.__reanimeUrl || location.href);
                            }
                        } catch (_) {}
                    });
                    return origSend.apply(this, args);
                };

                function scanMediaState() {
                    const videos = Array.from(document.querySelectorAll('video'));
                    let activeVideo = videos.find(v => !v.paused && v.readyState > 1) || videos[0] || null;
                    let timeMs = 0;
                    let playing = false;
                    let controlsVis = true;

                    if (activeVideo) {
                        timeMs = Math.max(0, Math.floor((activeVideo.currentTime || 0) * 1000));
                        playing = !activeVideo.paused && !activeVideo.ended;
                    }

                    const hiddenUi = document.querySelector('.jw-flag-user-inactive, .vjs-user-inactive, .plyr--hide-controls, .artplayer-control-show[style*="opacity: 0"]');
                    if (playing && hiddenUi) {
                        controlsVis = false;
                    }

                    if (window.NativeBridge && window.NativeBridge.onMediaTick) {
                        window.NativeBridge.onMediaTick(
                            timeMs,
                            playing,
                            controlsVis,
                            document.title || '',
                            location.href || ''
                        );
                    }
                }

                setInterval(scanMediaState, 250);
                document.addEventListener('DOMContentLoaded', scanMediaState);
                window.addEventListener('load', scanMediaState);
            })();
        """.trimIndent()
    }

    private fun buildHookMediaAndSearchScript(): String {
        return """
            (function() {
                if (window.__reanimeSearchHooked) return;
                window.__reanimeSearchHooked = true;

                function hasKorean(str) {
                    return /[\uAC00-\uD7A3]/.test(str || '');
                }

                function attachSearchInput(input) {
                    if (!input || input.__reanimeBound) return;
                    input.__reanimeBound = true;

                    const triggerTranslate = () => {
                        const val = (input.value || '').trim();
                        if (!val || !hasKorean(val)) return;
                        if (window.NativeBridge && window.NativeBridge.onKoreanSearchQuery) {
                            window.NativeBridge.onKoreanSearchQuery(val);
                        }
                    };

                    input.addEventListener('keydown', function(e) {
                        if (e.key === 'Enter' || e.keyCode === 13) {
                            const val = (input.value || '').trim();
                            if (hasKorean(val)) {
                                e.preventDefault();
                                e.stopPropagation();
                                triggerTranslate();
                            }
                        }
                    }, true);

                    const form = input.closest('form');
                    if (form) {
                        form.addEventListener('submit', function(e) {
                            const val = (input.value || '').trim();
                            if (hasKorean(val)) {
                                e.preventDefault();
                                e.stopPropagation();
                                triggerTranslate();
                            }
                        }, true);
                    }
                }

                function scanInputs() {
                    const inputs = document.querySelectorAll('input[type="search"], input[type="text"], input:not([type])');
                    inputs.forEach(inp => {
                        const hint = ((inp.name || '') + ' ' + (inp.id || '') + ' ' + (inp.placeholder || '') + ' ' + (inp.className || '')).toLowerCase();
                        if (hint.includes('search') || hint.includes('query') || hint.includes('q') || hint.includes('검색') || inp.type === 'search') {
                            attachSearchInput(inp);
                        }
                    });
                }

                scanInputs();
                const observer = new MutationObserver(scanInputs);
                observer.observe(document.documentElement, { childList: true, subtree: true });
            })();
        """.trimIndent()
    }

    private fun applyEnglishSearchToPage(englishQuery: String) {
        if (englishQuery.isBlank() || isReplacingSearchInput) return
        isReplacingSearchInput = true
        val escaped = JSONObject.quote(englishQuery)
        val js = """
            (function() {
                const targetQuery = $escaped;
                const inputs = Array.from(document.querySelectorAll('input[type="search"], input[type="text"], input:not([type])'));
                const searchInput = inputs.find(inp => {
                    const hint = ((inp.name || '') + ' ' + (inp.id || '') + ' ' + (inp.placeholder || '') + ' ' + (inp.className || '')).toLowerCase();
                    return hint.includes('search') || hint.includes('query') || hint.includes('검색') || inp.type === 'search';
                }) || inputs[0];

                if (searchInput) {
                    const nativeSetter = Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value')?.set;
                    if (nativeSetter) {
                        nativeSetter.call(searchInput, targetQuery);
                    } else {
                        searchInput.value = targetQuery;
                    }
                    searchInput.dispatchEvent(new Event('input', { bubbles: true }));
                    searchInput.dispatchEvent(new Event('change', { bubbles: true }));

                    const form = searchInput.closest('form');
                    if (form) {
                        const submitBtn = form.querySelector('button[type="submit"], input[type="submit"]');
                        if (submitBtn) {
                            submitBtn.click();
                            return;
                        }
                        if (typeof form.requestSubmit === 'function') {
                            form.requestSubmit();
                            return;
                        }
                        form.submit();
                        return;
                    }
                    searchInput.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', code: 'Enter', keyCode: 13, which: 13, bubbles: true }));
                }
            })();
        """.trimIndent()

        webView.evaluateJavascript(js) {
            mainHandler.postDelayed({ isReplacingSearchInput = false }, 800L)
        }
    }

    inner class NativeBridge {
        @JavascriptInterface
        fun onMediaTick(
            timeMs: Long,
            playing: Boolean,
            controlsVisible: Boolean,
            title: String,
            url: String
        ) {
            mainHandler.post {
                val now = android.os.SystemClock.elapsedRealtime()
                if (timeMs != lastDetectedVideoTimeMs && timeMs > 0L) {
                    lastDetectedVideoTimeMs = timeMs
                    lastVideoAdvanceWallMs = now
                    currentVideoTimeMs = timeMs
                } else if (playing && lastVideoAdvanceWallMs > 0L && now - lastVideoAdvanceWallMs < 1500L) {
                    currentVideoTimeMs = lastDetectedVideoTimeMs + (now - lastVideoAdvanceWallMs)
                } else if (timeMs > 0L) {
                    currentVideoTimeMs = timeMs
                }

                isVideoPlayingHint = playing
                if (playerControlsVisible != controlsVisible) {
                    playerControlsVisible = controlsVisible
                    if (isFullscreenMode && !isMenuExpanded) {
                        if (controlsVisible) {
                            bumpOverlayActivity()
                        } else {
                            mainHandler.removeCallbacks(hideOverlayRunnable)
                            mainHandler.postDelayed(hideOverlayRunnable, 400L)
                        }
                    }
                }

                if (title.isNotBlank()) {
                    lastPageTitle = title
                }
                if (url.isNotBlank()) {
                    lastPageUrl = url
                }
            }
        }

        @JavascriptInterface
        fun onSubtitleIntercepted(rawText: String, sourceUrl: String) {
            mainHandler.post {
                if (rawText.isBlank()) return@post
                val parsed = parseSubtitleContent(rawText, sourceUrl)
                if (parsed.isEmpty()) return@post

                val fmt = when {
                    rawText.contains("[Script Info]") || rawText.contains("[V4+ Styles]") -> "ASS"
                    rawText.trimStart().startsWith("WEBVTT") -> "VTT"
                    else -> "SRT"
                }
                val entry = CapturedSubtitle(
                    url = sourceUrl,
                    format = fmt,
                    content = rawText,
                    detectedAtMs = System.currentTimeMillis()
                )
                capturedSubtitles.removeAll { it.content.hashCode() == rawText.hashCode() }
                capturedSubtitles.add(0, entry)
                if (capturedSubtitles.size > 20) {
                    capturedSubtitles.removeAt(capturedSubtitles.lastIndex)
                }
                refreshStatusLabels()
            }
        }

        @JavascriptInterface
        fun onKoreanSearchQuery(koreanText: String) {
            if (isReplacingSearchInput) return
            val cleaned = koreanText.trim()
            if (cleaned.isEmpty()) return

            val now = android.os.SystemClock.elapsedRealtime()
            if (cleaned == lastAutoSearchQuery && now - lastAutoSearchWallMs < 2500L) {
                return
            }
            lastAutoSearchQuery = cleaned
            lastAutoSearchWallMs = now

            mainHandler.post {
                updateStatusBanner("한글 검색어 변환 중: $cleaned")
                Toast.makeText(this@MainActivity, "영문 제목으로 변환해 검색합니다: $cleaned", Toast.LENGTH_SHORT).show()
            }

            lifecycleScope.launch {
                val englishTitle = resolveKoreanAnimeTitleToEnglish(cleaned)
                withContext(Dispatchers.Main) {
                    if (!englishTitle.isNullOrBlank()) {
                        updateStatusBanner("영문 검색 실행: $englishTitle")
                        applyEnglishSearchToPage(englishTitle)
                    } else {
                        updateStatusBanner("영문 변환 실패 — 원본 검색어 사용")
                        applyEnglishSearchToPage(cleaned)
                    }
                }
            }
        }
    }

    private suspend fun resolveKoreanAnimeTitleToEnglish(koreanQuery: String): String? {
        return withContext(Dispatchers.IO) {
            // 1차: AniList GraphQL (애니메이션 한글->영문 제목 매칭에 유리)
            try {
                val gql = JSONObject().apply {
                    put(
                        "query",
                        """
                        query (${'$'}search: String) {
                          Media(search: ${'$'}search, type: ANIME) {
                            title {
                              english
                              romaji
                              native
                            }
                          }
                        }
                        """.trimIndent()
                    )
                    put("variables", JSONObject().apply { put("search", koreanQuery) })
                }
                val conn = (URL("https://graphql.anilist.co").openConnection() as HttpURLConnection).apply {
                    requestMethod = "POST"
                    connectTimeout = 5000
                    readTimeout = 5000
                    doOutput = true
                    setRequestProperty("Content-Type", "application/json")
                    setRequestProperty("Accept", "application/json")
                    outputStream.use { it.write(gql.toString().toByteArray(Charsets.UTF_8)) }
                }
                if (conn.responseCode in 200..299) {
                    val body = conn.inputStream.bufferedReader().use { it.readText() }
                    val media = JSONObject(body).optJSONObject("data")?.optJSONObject("Media")
                    val titleObj = media?.optJSONObject("title")
                    val eng = titleObj?.optString("english")?.takeIf { it.isNotBlank() && it != "null" }
                    val rom = titleObj?.optString("romaji")?.takeIf { it.isNotBlank() && it != "null" }
                    if (!eng.isNullOrBlank()) return@withContext eng
                    if (!rom.isNullOrBlank()) return@withContext rom
                }
                conn.disconnect()
            } catch (_: Exception) {
            }

            // 2차: 무료 번역 엔드포인트 (ko -> en)
            try {
                val encoded = URLEncoder.encode(koreanQuery, "UTF-8")
                val url = "https://translate.googleapis.com/translate_a/single?client=gtx&sl=ko&tl=en&dt=t&q=$encoded"
                val conn = (URL(url).openConnection() as HttpURLConnection).apply {
                    requestMethod = "GET"
                    connectTimeout = 5000
                    readTimeout = 5000
                    setRequestProperty("User-Agent", "Mozilla/5.0")
                }
                if (conn.responseCode in 200..299) {
                    val text = conn.inputStream.bufferedReader().use { it.readText() }
                    val arr = JSONArray(text)
                    val firstGroup = arr.optJSONArray(0)
                    if (firstGroup != null) {
                        val sb = StringBuilder()
                        for (i in 0 until firstGroup.length()) {
                            val item = firstGroup.optJSONArray(i)
                            val part = item?.optString(0)
                            if (!part.isNullOrBlank() && part != "null") {
                                sb.append(part)
                            }
                        }
                        val translated = sb.toString().trim()
                        if (translated.isNotBlank()) return@withContext translated
                    }
                }
                conn.disconnect()
            } catch (_: Exception) {
            }

            // 3차: Gemini API 키가 설정된 경우 fallback
            val apiKey = getGeminiApiKey()
            if (!apiKey.isNullOrBlank()) {
                val prompt = "Translate this Korean anime title into its official English or Romaji title. Return ONLY the title without quotes or extra text: $koreanQuery"
                val res = callGeminiGenerateContent(apiKey, "gemini-2.5-flash", prompt)
                if (!res.isNullOrBlank()) {
                    return@withContext res.trim().removeSurrounding("\"").removeSurrounding("'")
                }
            }

            null
        }
    }

    private fun loadSubtitleFromUri(uri: Uri) {
        val displayName = queryDisplayName(uri) ?: uri.lastPathSegment ?: "subtitle"
        val lowerName = displayName.lowercase(Locale.ROOT)

        lifecycleScope.launch(Dispatchers.IO) {
            try {
                val bytes = contentResolver.openInputStream(uri)?.use { it.readBytes() }
                    ?: throw IllegalStateException("파일 스트림을 열 수 없습니다.")

                if (lowerName.endsWith(".zip") || isZipBytes(bytes)) {
                    val extractedList = extractSubtitlesFromZip(bytes)
                    if (extractedList.isEmpty()) {
                        withContext(Dispatchers.Main) {
                            Toast.makeText(
                                this@MainActivity,
                                "ZIP 내부에 자막 파일(.ass, .srt, .smi, .vtt)이 없습니다.",
                                Toast.LENGTH_SHORT
                            ).show()
                        }
                        return@launch
                    }

                    withContext(Dispatchers.Main) {
                        if (extractedList.size == 1) {
                            val (entryName, entryContent) = extractedList.first()
                            applyLoadedSubtitleContent(
                                name = "$displayName ($entryName)",
                                rawContent = entryContent,
                                isTranslated = false,
                                saveToRecent = true
                            )
                        } else {
                            val labels = extractedList.map { it.first }.toTypedArray()
                            AlertDialog.Builder(this@MainActivity)
                                .setTitle("ZIP 자막 파일 선택")
                                .setItems(labels) { _, which ->
                                    val (entryName, entryContent) = extractedList[which]
                                    applyLoadedSubtitleContent(
                                        name = "$displayName ($entryName)",
                                        rawContent = entryContent,
                                        isTranslated = false,
                                        saveToRecent = true
                                    )
                                }
                                .setNegativeButton("취소", null)
                                .show()
                        }
                    }
                } else {
                    val decoded = decodeSubtitleBytes(bytes, lowerName)
                    withContext(Dispatchers.Main) {
                        applyLoadedSubtitleContent(
                            name = displayName,
                            rawContent = decoded,
                            isTranslated = false,
                            saveToRecent = true
                        )
                    }
                }
            } catch (e: Exception) {
                Log.e(TAG, "loadSubtitleFromUri failed", e)
                withContext(Dispatchers.Main) {
                    Toast.makeText(
                        this@MainActivity,
                        "자막 불러오기 실패: ${e.localizedMessage ?: e.javaClass.simpleName}",
                        Toast.LENGTH_SHORT
                    ).show()
                }
            }
        }
    }

    private fun queryDisplayName(uri: Uri): String? {
        return try {
            contentResolver.query(uri, arrayOf(OpenableColumns.DISPLAY_NAME), null, null, null)
                ?.use { cursor ->
                    if (cursor.moveToFirst()) {
                        val idx = cursor.getColumnIndex(OpenableColumns.DISPLAY_NAME)
                        if (idx >= 0) cursor.getString(idx) else null
                    } else null
                }
        } catch (_: Exception) {
            null
        }
    }

    private fun isZipBytes(bytes: ByteArray): Boolean {
        return bytes.size >= 4 &&
            bytes[0] == 0x50.toByte() &&
            bytes[1] == 0x4B.toByte() &&
            (bytes[2] == 0x03.toByte() || bytes[2] == 0x05.toByte())
    }

    private fun extractSubtitlesFromZip(zipBytes: ByteArray): List<Pair<String, String>> {
        val results = mutableListOf<Pair<String, String>>()
        val validExts = setOf(".ass", ".ssa", ".srt", ".smi", ".sami", ".vtt", ".txt")
        ZipInputStream(BufferedInputStream(zipBytes.inputStream())).use { zis ->
            var entry: ZipEntry? = zis.nextEntry
            while (entry != null) {
                val zipEntry = entry
                if (!zipEntry.isDirectory) {
                    val cleanName = File(zipEntry.name).name
                    val lower = cleanName.lowercase(Locale.ROOT)
                    if (validExts.any { lower.endsWith(it) }) {
                        val raw = zis.readBytes()
                        val text = decodeSubtitleBytes(raw, lower)
                        if (parseSubtitleContent(text, cleanName).isNotEmpty()) {
                            results.add(cleanName to text)
                        }
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return results
    }

    private fun decodeSubtitleBytes(bytes: ByteArray, lowerName: String): String {
        if (bytes.size >= 3 &&
            bytes[0] == 0xEF.toByte() &&
            bytes[1] == 0xBB.toByte() &&
            bytes[2] == 0xBF.toByte()
        ) {
            return String(bytes, 3, bytes.size - 3, StandardCharsets.UTF_8)
        }
        if (bytes.size >= 2 && bytes[0] == 0xFF.toByte() && bytes[1] == 0xFE.toByte()) {
            return String(bytes, 2, bytes.size - 2, StandardCharsets.UTF_16LE)
        }
        if (bytes.size >= 2 && bytes[0] == 0xFE.toByte() && bytes[1] == 0xFF.toByte()) {
            return String(bytes, 2, bytes.size - 2, StandardCharsets.UTF_16BE)
        }

        val utf8Text = String(bytes, StandardCharsets.UTF_8)
        val replacementCount = utf8Text.count { it == '\uFFFD' }
        if (replacementCount == 0) {
            return utf8Text
        }

        val fallbackCharsets = listOf("EUC-KR", "CP949", "Shift_JIS", "GB18030", "UTF-16LE")
        for (csName in fallbackCharsets) {
            try {
                val cs = Charset.forName(csName)
                val decoded = String(bytes, cs)
                val badChars = decoded.count { it == '\uFFFD' }
                if (badChars < replacementCount) {
                    return decoded
                }
            } catch (_: Exception) {
            }
        }
        return utf8Text
    }

    private fun applyLoadedSubtitleContent(
        name: String,
        rawContent: String,
        isTranslated: Boolean,
        saveToRecent: Boolean
    ) {
        val cues = parseSubtitleContent(rawContent, name).toMutableList()
        if (cues.isEmpty()) {
            Toast.makeText(this, "자막 대사를 파싱할 수 없습니다: $name", Toast.LENGTH_SHORT).show()
            return
        }

        cancelOngoingTranslation(restoreSnapshot = false)
        subtitleCues = cues
        activeSubtitleSourceName = name
        isCurrentSubtitleTranslated = isTranslated
        lastTranslationFailed = false
        untranslatedSnapshot = null
        btnRetryTranslate.visibility = View.GONE

        if (saveToRecent) {
            saveSubtitleToRecent(name, rawContent, isTranslated)
        }

        refreshStatusLabels()
        updateSubtitleDisplay()
        Toast.makeText(
            this,
            "자막 적용 완료 (${subtitleCues.size}줄): $name",
            Toast.LENGTH_SHORT
        ).show()
    }

    private fun turnOffSubtitleDisplayOnly() {
        tvNativeSubtitle.text = ""
        tvNativeSubtitle.visibility = View.GONE
        updateStatusBanner(
            if (subtitleCues.isNotEmpty()) {
                "자막 표시 끔 (${subtitleCues.size}줄 보관 중)"
            } else {
                "자막 표시 끔"
            }
        )
        Toast.makeText(this, "자막 표시를 껐습니다.", Toast.LENGTH_SHORT).show()
    }

    private fun parseSubtitleContent(raw: String, sourceHint: String): List<SubtitleCue> {
        val normalized = raw.replace("\r\n", "\n").replace("\r", "\n")
        val lowerHint = sourceHint.lowercase(Locale.ROOT)
        return when {
            normalized.contains("[Events]") && normalized.contains("Dialogue:") -> parseAss(normalized)
            lowerHint.endsWith(".smi") || lowerHint.endsWith(".sami") ||
                normalized.contains("<SAMI>", ignoreCase = true) ||
                normalized.contains("<SYNC ", ignoreCase = true) -> parseSmi(normalized)
            else -> parseSrtOrVtt(normalized)
        }
    }

    private fun parseAss(text: String): List<SubtitleCue> {
        val result = mutableListOf<SubtitleCue>()
        var inEvents = false
        var formatFields: List<String> = emptyList()

        for (line in text.lines()) {
            val trimmed = line.trim()
            if (trimmed.startsWith("[") && trimmed.endsWith("]")) {
                inEvents = trimmed.equals("[Events]", ignoreCase = true)
                continue
            }
            if (!inEvents) continue

            if (trimmed.startsWith("Format:", ignoreCase = true)) {
                formatFields = trimmed.substringAfter(":").split(",").map { it.trim() }
            } else if (trimmed.startsWith("Dialogue:", ignoreCase = true)) {
                val payload = trimmed.substringAfter(":")
                val fieldCount = max(10, formatFields.size)
                val parts = payload.split(",", limit = fieldCount)
                if (parts.size < 4) continue

                val startIdx = formatFields.indexOfFirst { it.equals("Start", ignoreCase = true) }.takeIf { it >= 0 } ?: 1
                val endIdx = formatFields.indexOfFirst { it.equals("End", ignoreCase = true) }.takeIf { it >= 0 } ?: 2
                val styleIdx = formatFields.indexOfFirst { it.equals("Style", ignoreCase = true) }.takeIf { it >= 0 } ?: 3
                val textIdx = parts.lastIndex

                if (startIdx >= parts.size || endIdx >= parts.size) continue
                val startMs = parseAssTimeMs(parts[startIdx].trim()) ?: continue
                val endMs = parseAssTimeMs(parts[endIdx].trim()) ?: continue
                val styleName = if (styleIdx < parts.size) parts[styleIdx].trim() else "Default"
                val rawDialogue = parts[textIdx]
                val cleanText = cleanAssDialogueText(rawDialogue)
                if (cleanText.isNotBlank()) {
                    result.add(
                        SubtitleCue(
                            startMs = startMs,
                            endMs = max(startMs + 500L, endMs),
                            text = cleanText,
                            rawPrefix = rawDialogue,
                            styleName = styleName
                        )
                    )
                }
            }
        }
        return result.sortedBy { it.startMs }
    }

    private fun parseAssTimeMs(timeStr: String): Long? {
        // H:MM:SS.cc or HH:MM:SS.cc
        val m = Regex("""(\d+):(\d{1,2}):(\d{1,2})[.:](\d{1,3})""").find(timeStr.trim()) ?: return null
        val h = m.groupValues[1].toLongOrNull() ?: return null
        val minVal = m.groupValues[2].toLongOrNull() ?: return null
        val sec = m.groupValues[3].toLongOrNull() ?: return null
        val fracRaw = m.groupValues[4]
        val ms = when (fracRaw.length) {
            1 -> (fracRaw.toLongOrNull() ?: 0L) * 100L
            2 -> (fracRaw.toLongOrNull() ?: 0L) * 10L
            else -> (fracRaw.take(3).toLongOrNull() ?: 0L)
        }
        return ((h * 3600L) + (minVal * 60L) + sec) * 1000L + ms
    }

    private fun cleanAssDialogueText(raw: String): String {
        return raw
            .replace(Regex("""\{[^}]*\}"""), "")
            .replace("\\N", "\n")
            .replace("\\n", "\n")
            .replace("\\h", " ")
            .trim()
    }

    private fun parseSrtOrVtt(text: String): List<SubtitleCue> {
        val cues = mutableListOf<SubtitleCue>()
        val blocks = text.split(Regex("""\n\s*\n+"""))
        val timePattern = Regex(
            """(\d{1,2}:)?(\d{2}):(\d{2})[,.](\d{1,3})\s*-->\s*(\d{1,2}:)?(\d{2}):(\d{2})[,.](\d{1,3})"""
        )

        for (block in blocks) {
            val lines = block.lines().map { it.trimEnd() }.filter { it.isNotEmpty() }
            if (lines.isEmpty()) continue
            if (lines.first().startsWith("WEBVTT", ignoreCase = true) || lines.first().startsWith("NOTE")) {
                continue
            }

            var timeLineIndex = -1
            var match: MatchResult? = null
            for (i in lines.indices) {
                val found = timePattern.find(lines[i])
                if (found != null) {
                    timeLineIndex = i
                    match = found
                    break
                }
            }
            if (timeLineIndex < 0 || match == null) continue

            val startMs = toMs(
                hStr = match.groupValues[1].removeSuffix(":"),
                mStr = match.groupValues[2],
                sStr = match.groupValues[3],
                msStr = match.groupValues[4]
            )
            val endMs = toMs(
                hStr = match.groupValues[5].removeSuffix(":"),
                mStr = match.groupValues[6],
                sStr = match.groupValues[7],
                msStr = match.groupValues[8]
            )

            val bodyLines = lines.drop(timeLineIndex + 1)
                .map { it.replace(Regex("""<[^>]+>"""), "").trim() }
                .filter { it.isNotEmpty() }
            if (bodyLines.isEmpty()) continue

            cues.add(
                SubtitleCue(
                    startMs = startMs,
                    endMs = max(startMs + 500L, endMs),
                    text = bodyLines.joinToString("\n")
                )
            )
        }
        return cues.sortedBy { it.startMs }
    }

    private fun parseSmi(text: String): List<SubtitleCue> {
        val syncMatches = Regex(
            """<SYNC\s+Start\s*=\s*(\d+)[^>]*>(.*?)(?=<SYNC\s+Start\s*=|</BODY>|</SAMI>|$)""",
            setOf(RegexOption.DOT_MATCHES_ALL, RegexOption.IGNORE_CASE)
        ).findAll(text).toList()

        if (syncMatches.isEmpty()) return emptyList()

        val cues = mutableListOf<SubtitleCue>()
        for (i in syncMatches.indices) {
            val current = syncMatches[i]
            val startMs = current.groupValues[1].toLongOrNull() ?: continue
            val nextStartMs = if (i + 1 < syncMatches.size) {
                syncMatches[i + 1].groupValues[1].toLongOrNull() ?: (startMs + 2500L)
            } else {
                startMs + 2500L
            }

            val htmlBody = current.groupValues[2]
                .replace(Regex("""<P[^>]*>""", RegexOption.IGNORE_CASE), "")
                .replace(Regex("""<br\s*/?>""", RegexOption.IGNORE_CASE), "\n")
                .replace(Regex("""&nbsp;""", RegexOption.IGNORE_CASE), " ")
                .replace(Regex("""&amp;""", RegexOption.IGNORE_CASE), "&")
                .replace(Regex("""&lt;""", RegexOption.IGNORE_CASE), "<")
                .replace(Regex("""&gt;""", RegexOption.IGNORE_CASE), ">")
                .replace(Regex("""<[^>]+>"""), "")

            val cleaned = htmlBody.lines()
                .map { it.trim() }
                .filter { it.isNotEmpty() }
                .joinToString("\n")
                .trim()

            if (cleaned.isNotBlank() && endMsValid(startMs, nextStartMs)) {
                cues.add(
                    SubtitleCue(
                        startMs = startMs,
                        endMs = nextStartMs,
                        text = cleaned
                    )
                )
            }
        }
        return cues.sortedBy { it.startMs }
    }

    private fun endMsValid(startMs: Long, endMs: Long): Boolean = endMs > startMs + 50L

    private fun toMs(hStr: String, mStr: String, sStr: String, msStr: String): Long {
        val h = hStr.toLongOrNull() ?: 0L
        val m = mStr.toLongOrNull() ?: 0L
        val s = sStr.toLongOrNull() ?: 0L
        val ms = when (msStr.length) {
            1 -> (msStr.toLongOrNull() ?: 0L) * 100L
            2 -> (msStr.toLongOrNull() ?: 0L) * 10L
            else -> (msStr.take(3).toLongOrNull() ?: 0L)
        }
        return ((h * 3600L) + (m * 60L) + s) * 1000L + ms
    }

    private fun updateSubtitleDisplay() {
        if (subtitleCues.isEmpty()) {
            if (tvNativeSubtitle.visibility != View.GONE) {
                tvNativeSubtitle.text = ""
                tvNativeSubtitle.visibility = View.GONE
            }
            return
        }

        val adjustedTimeMs = currentVideoTimeMs + syncOffsetMs
        val activeTexts = mutableListOf<String>()
        for (cue in subtitleCues) {
            if (adjustedTimeMs >= cue.startMs && adjustedTimeMs <= cue.endMs) {
                if (cue.text.isNotBlank() && !activeTexts.contains(cue.text)) {
                    activeTexts.add(cue.text)
                }
            }
        }

        val combined = activeTexts.joinToString("\n")
        if (combined.isBlank()) {
            if (tvNativeSubtitle.text.isNotEmpty()) {
                tvNativeSubtitle.text = ""
            }
            if (tvNativeSubtitle.visibility != View.GONE) {
                tvNativeSubtitle.visibility = View.GONE
            }
        } else {
            if (tvNativeSubtitle.visibility != View.VISIBLE) {
                tvNativeSubtitle.visibility = View.VISIBLE
            }
            if (tvNativeSubtitle.text.toString() != combined) {
                tvNativeSubtitle.text = combined
            }
        }
    }

    private fun adjustSyncOffset(deltaMs: Long) {
        bumpOverlayActivity()
        syncOffsetMs = (syncOffsetMs + deltaMs).coerceIn(-120_000L, 120_000L)
        prefs.edit().putLong(KEY_SUB_OFFSET_MS, syncOffsetMs).apply()
        refreshSyncAndStyleLabels()
    }

    private fun adjustFontSize(deltaSp: Float) {
        bumpOverlayActivity()
        subFontSp = (subFontSp + deltaSp).coerceIn(11f, 38f)
        prefs.edit().putFloat(KEY_SUB_FONT_SP, subFontSp).apply()
        applySubtitlePositionAndSize()
        refreshSyncAndStyleLabels()
    }

    private fun adjustSubPosition(deltaMarginDp: Int) {
        bumpOverlayActivity()
        subBottomMarginDp = (subBottomMarginDp + deltaMarginDp).coerceIn(8, 280)
        prefs.edit().putInt(KEY_SUB_BOTTOM_MARGIN_DP, subBottomMarginDp).apply()
        applySubtitlePositionAndSize()
        refreshSyncAndStyleLabels()
    }

    private fun applySubtitlePositionAndSize() {
        tvNativeSubtitle.textSize = subFontSp
        val lp = tvNativeSubtitle.layoutParams
        if (lp is FrameLayout.LayoutParams) {
            lp.gravity = Gravity.BOTTOM or Gravity.CENTER_HORIZONTAL
            lp.bottomMargin = dpToPx(subBottomMarginDp)
            lp.leftMargin = dpToPx(18)
            lp.rightMargin = dpToPx(18)
            tvNativeSubtitle.layoutParams = lp
        } else if (lp is ViewGroup.MarginLayoutParams) {
            lp.bottomMargin = dpToPx(subBottomMarginDp)
            tvNativeSubtitle.layoutParams = lp
        }
    }

    private fun refreshSyncAndStyleLabels() {
        val sign = if (syncOffsetMs > 0L) "+" else ""
        val secValue = syncOffsetMs / 1000.0
        if (tvSyncOffset is TextView) {
            (tvSyncOffset as TextView).text = String.format(Locale.US, "싱크: %s%.1fs", sign, secValue)
        }
        if (tvSubStyleInfo is TextView) {
            (tvSubStyleInfo as TextView).text =
                String.format(Locale.KOREA, "크기 %.1fsp / 하단 %ddp (터치 초기화)", subFontSp, subBottomMarginDp)
        }
    }

    private fun refreshStatusLabels() {
        if (tvLoadedSubInfo is TextView) {
            (tvLoadedSubInfo as TextView).text = if (subtitleCues.isEmpty()) {
                "로드된 자막: 없음"
            } else {
                val tag = if (isCurrentSubtitleTranslated) " [AI 번역됨]" else ""
                "자막: $activeSubtitleSourceName (${subtitleCues.size}줄)$tag"
            }
        }
        if (tvDetectedSubCount is TextView) {
            (tvDetectedSubCount as TextView).text =
                "감지된 웹 자막 스트림: ${capturedSubtitles.size}개"
        }
    }

    private fun updateStatusBanner(msg: String) {
        if (tvStatusBanner is TextView) {
            (tvStatusBanner as TextView).text = msg
        }
    }

    // ==================== Gemini AI Translation ====================

    private fun getGeminiApiKey(): String? {
        return prefs.getString(KEY_GEMINI_API_KEY, null)?.trim()?.takeIf { it.isNotEmpty() }
    }

    private fun showApiKeyDialog() {
        val currentKey = getGeminiApiKey() ?: ""
        val currentModel = prefs.getString(KEY_GEMINI_MODEL_OVERRIDE, "auto") ?: "auto"

        val container = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(dpToPx(20), dpToPx(14), dpToPx(20), dpToPx(8))
        }

        val input = EditText(this).apply {
            hint = "Gemini API 키 (AIza...)"
            setText(currentKey)
            inputType = InputType.TYPE_CLASS_TEXT or InputType.TYPE_TEXT_VARIATION_PASSWORD
            setSingleLine(true)
        }
        container.addView(input)

        val modelHint = TextView(this).apply {
            text = "기본 모델 우선순위: gemini-2.5-flash / gemini-3.0-flash → 한도/오류 시 gemini-3.1-flash-lite / gemini-2.5-flash-lite 자동 전환 (현재: $currentModel)"
            textSize = 12f
            setPadding(0, dpToPx(10), 0, 0)
        }
        container.addView(modelHint)

        AlertDialog.Builder(this)
            .setTitle("Gemini API 키 설정")
            .setView(container)
            .setPositiveButton("저장") { _, _ ->
                val entered = input.text.toString().trim()
                prefs.edit().putString(KEY_GEMINI_API_KEY, entered).apply()
                Toast.makeText(
                    this,
                    if (entered.isNotEmpty()) "Gemini API 키가 저장되었습니다." else "Gemini API 키가 삭제되었습니다.",
                    Toast.LENGTH_SHORT
                ).show()
            }
            .setNeutralButton("모델 초기화") { _, _ ->
                prefs.edit().putString(KEY_GEMINI_MODEL_OVERRIDE, "auto").apply()
                Toast.makeText(this, "모델 우선순위를 자동 모드로 초기화했습니다.", Toast.LENGTH_SHORT).show()
            }
            .setNegativeButton("취소", null)
            .show()
    }

    private fun startAiTranslation(retryFailedOnly: Boolean) {
        if (subtitleCues.isEmpty()) {
            Toast.makeText(this, "먼저 자막 파일을 불러오거나 애니시아에서 받아주세요.", Toast.LENGTH_SHORT).show()
            return
        }
        val apiKey = getGeminiApiKey()
        if (apiKey.isNullOrBlank()) {
            Toast.makeText(this, "API 탭에서 Gemini API 키를 먼저 입력해주세요.", Toast.LENGTH_SHORT).show()
            switchTab(2)
            showApiKeyDialog()
            return
        }
        if (isTranslating) {
            cancelOngoingTranslation(restoreSnapshot = false)
            Toast.makeText(this, "AI 번역을 중단했습니다.", Toast.LENGTH_SHORT).show()
            return
        }

        if (!retryFailedOnly) {
            untranslatedSnapshot = subtitleCues.map { it.copy() }
        }

        isTranslating = true
        lastTranslationFailed = false
        btnRetryTranslate.visibility = View.GONE
        layoutTranslateProgress.visibility = View.VISIBLE
        pbTranslateProgress.max = 100
        pbTranslateProgress.progress = 0
        tvTranslatePercent.text = "0%"
        updateStatusBanner("AI 번역 준비 중...")

        val workingCues = subtitleCues.toMutableList()
        val indicesToTranslate = workingCues.indices.filter { idx ->
            val cueText = workingCues[idx].text.trim()
            if (cueText.isEmpty()) return@filter false
            if (retryFailedOnly) {
                !containsKorean(cueText)
            } else {
                true
            }
        }

        if (indicesToTranslate.isEmpty()) {
            isTranslating = false
            layoutTranslateProgress.visibility = View.GONE
            Toast.makeText(this, "번역할 대상 대사가 없습니다.", Toast.LENGTH_SHORT).show()
            return
        }

        val batchSize = 22
        val batches = indicesToTranslate.chunked(batchSize)
        val totalTargets = indicesToTranslate.size
        var completedTargets = 0
        var failedTargets = 0
        val modelCandidates = listOf(
            "gemini-2.5-flash",
            "gemini-3.0-flash",
            "gemini-3.1-flash-lite",
            "gemini-2.5-flash-lite"
        )
        var activeModelIdx = 0

        translateJob = lifecycleScope.launch {
            try {
                for ((batchIdx, batchIndices) in batches.withIndex()) {
                    if (!isActive || !isTranslating) break

                    val sourceItems = JSONArray()
                    for (idx in batchIndices) {
                        sourceItems.put(
                            JSONObject().apply {
                                put("id", idx)
                                put("text", workingCues[idx].text)
                            }
                        )
                    }

                    val prompt = buildSubtitleTranslationPrompt(sourceItems.toString())
                    var translatedMap: Map<Int, String>? = null

                    var attempt = 0
                    while (attempt < modelCandidates.size && translatedMap == null && isActive) {
                        val modelName = modelCandidates[activeModelIdx % modelCandidates.size]
                        val rawResponse = withContext(Dispatchers.IO) {
                            callGeminiGenerateContent(apiKey, modelName, prompt)
                        }
                        if (!rawResponse.isNullOrBlank()) {
                            translatedMap = parseTranslatedBatchJson(rawResponse, batchIndices)
                        }
                        if (translatedMap == null) {
                            activeModelIdx = (activeModelIdx + 1) % modelCandidates.size
                            attempt++
                            if (attempt < modelCandidates.size) {
                                delay(450L)
                            }
                        }
                    }

                    if (translatedMap != null && translatedMap.isNotEmpty()) {
                        for (idx in batchIndices) {
                            val translatedText = translatedMap[idx]
                            if (!translatedText.isNullOrBlank()) {
                                workingCues[idx] = workingCues[idx].copy(text = translatedText.trim())
                                completedTargets++
                            } else {
                                failedTargets++
                            }
                        }
                    } else {
                        failedTargets += batchIndices.size
                    }

                    subtitleCues = workingCues.toMutableList()
                    val processed = (completedTargets + failedTargets).coerceAtMost(totalTargets)
                    val pct = ((processed * 100.0) / totalTargets).roundToInt().coerceIn(0, 100)

                    withContext(Dispatchers.Main) {
                        pbTranslateProgress.progress = pct
                        tvTranslatePercent.text = "$pct%"
                        updateStatusBanner(
                            "AI 번역 중 (${batchIdx + 1}/${batches.size} 묶음 · $pct%)"
                        )
                    }

                    if (batchIdx < batches.lastIndex && isActive) {
                        delay(180L)
                    }
                }

                withContext(Dispatchers.Main) {
                    isTranslating = false
                    isCurrentSubtitleTranslated = completedTargets > 0
                    lastTranslationFailed = failedTargets > 0
                    btnRetryTranslate.visibility = if (lastTranslationFailed) View.VISIBLE else View.GONE
                    pbTranslateProgress.progress = 100
                    tvTranslatePercent.text = "100%"
                    refreshStatusLabels()

                    if (failedTargets == 0) {
                        updateStatusBanner("AI 번역 완료 ($completedTargets/$totalTargets 줄)")
                        Toast.makeText(this@MainActivity, "AI 번역이 완료되었습니다.", Toast.LENGTH_SHORT).show()
                    } else {
                        updateStatusBanner("일부 미번역 ($failedTargets/${totalTargets}줄) — 재시도 가능")
                        Toast.makeText(
                            this@MainActivity,
                            "일부 줄($failedTargets)이 번역되지 않았습니다. '미번역 재시도'를 눌러 이어서 번역할 수 있습니다.",
                            Toast.LENGTH_LONG
                        ).show()
                    }

                    mainHandler.postDelayed({
                        if (!isTranslating) {
                            layoutTranslateProgress.visibility = View.GONE
                        }
                    }, 1800L)
                }
            } catch (e: Exception) {
                Log.e(TAG, "Translation failed", e)
                withContext(Dispatchers.Main) {
                    isTranslating = false
                    lastTranslationFailed = true
                    btnRetryTranslate.visibility = View.VISIBLE
                    layoutTranslateProgress.visibility = View.GONE
                    updateStatusBanner("번역 오류: ${e.localizedMessage ?: "네트워크/한도 확인"}")
                    Toast.makeText(
                        this@MainActivity,
                        "번역 중 오류가 발생했습니다. '미번역 재시도'를 눌러주세요.",
                        Toast.LENGTH_SHORT
                    ).show()
                }
            }
        }
    }

    private fun cancelOngoingTranslation(restoreSnapshot: Boolean) {
        translateJob?.cancel()
        translateJob = null
        isTranslating = false
        layoutTranslateProgress.visibility = View.GONE
        if (restoreSnapshot && untranslatedSnapshot != null) {
            subtitleCues = untranslatedSnapshot!!.map { it.copy() }.toMutableList()
            untranslatedSnapshot = null
            refreshStatusLabels()
        }
    }

    private fun buildSubtitleTranslationPrompt(jsonArrayStr: String): String {
        return """
            You are a professional Korean anime subtitle translator.
            Translate each item's "text" into natural, idiomatic Korean subtitles.
            Rules:
            1. Keep Japanese personal names in original [Surname GivenName] order (e.g., 우치하 이타치, 키리토, 렘).
            2. Preserve casual spoken tone between friends, character nuances, and line breaks (\n).
            3. Do NOT omit any item and do NOT add commentary outside JSON.
            4. Return strictly a JSON array of objects with keys "id" (integer) and "text" (translated Korean string).

            Input items:
            $jsonArrayStr
        """.trimIndent()
    }

    private fun parseTranslatedBatchJson(rawResponse: String, expectedIndices: List<Int>): Map<Int, String>? {
        val cleaned = rawResponse
            .replace(Regex("""^```(?:json)?\s*""", RegexOption.IGNORE_CASE), "")
            .replace(Regex("""\s*```$"""), "")
            .trim()

        val jsonStart = cleaned.indexOf('[')
        val jsonEnd = cleaned.lastIndexOf(']')
        if (jsonStart < 0 || jsonEnd <= jsonStart) return null

        val slice = cleaned.substring(jsonStart, jsonEnd + 1)
        return try {
            val arr = JSONArray(slice)
            val result = mutableMapOf<Int, String>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val id = if (obj.has("id")) obj.optInt("id", -1) else expectedIndices.getOrElse(i) { -1 }
                val text = obj.optString("text", "").trim()
                if (id >= 0 && text.isNotEmpty()) {
                    result[id] = text
                }
            }
            if (result.isEmpty()) null else result
        } catch (_: Exception) {
            null
        }
    }

    private fun callGeminiGenerateContent(apiKey: String, model: String, prompt: String): String? {
        return try {
            val endpoint =
                "https://generativelanguage.googleapis.com/v1beta/models/$model:generateContent?key=${URLEncoder.encode(apiKey, "UTF-8")}"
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
                put(
                    "generationConfig",
                    JSONObject().apply {
                        put("temperature", 0.3)
                        put("responseMimeType", "application/json")
                    }
                )
            }

            val conn = (URL(endpoint).openConnection() as HttpURLConnection).apply {
                requestMethod = "POST"
                connectTimeout = 15000
                readTimeout = 25000
                doOutput = true
                setRequestProperty("Content-Type", "application/json; charset=UTF-8")
                outputStream.use { it.write(payload.toString().toByteArray(Charsets.UTF_8)) }
            }

            val code = conn.responseCode
            val stream = if (code in 200..299) conn.inputStream else conn.errorStream
            val body = stream?.bufferedReader()?.use { it.readText() } ?: ""
            conn.disconnect()

            if (code !in 200..299) {
                Log.w(TAG, "Gemini HTTP $code on $model: ${body.take(240)}")
                return null
            }

            val respJson = JSONObject(body)
            val candidates = respJson.optJSONArray("candidates") ?: return null
            val first = candidates.optJSONObject(0) ?: return null
            val content = first.optJSONObject("content") ?: return null
            val parts = content.optJSONArray("parts") ?: return null
            val sb = StringBuilder()
            for (i in 0 until parts.length()) {
                val t = parts.optJSONObject(i)?.optString("text")
                if (!t.isNullOrBlank()) sb.append(t)
            }
            sb.toString().takeIf { it.isNotBlank() }
        } catch (e: Exception) {
            Log.w(TAG, "callGeminiGenerateContent error on $model", e)
            null
        }
    }

    private fun containsKorean(text: String): Boolean {
        return text.any { ch -> ch in '\uAC00'..'\uD7A3' }
    }

    // ==================== Anissia Integration ====================

    private fun handleAnissiaButtonClick() {
        val candidateQuery = extractAnimeSearchCandidate(lastPageTitle, lastPageUrl)
        updateStatusBanner("애니시아 자막 조회 중...")

        lifecycleScope.launch {
            val matchedSub = withContext(Dispatchers.IO) {
                queryAnissiaDirectMatch(candidateQuery)
            }
            withContext(Dispatchers.Main) {
                if (matchedSub != null) {
                    val (subTitle, content) = matchedSub
                    applyLoadedSubtitleContent(
                        name = "Anissia - $subTitle",
                        rawContent = content,
                        isTranslated = false,
                        saveToRecent = true
                    )
                } else {
                    openInAppAnissiaBrowser(candidateQuery)
                }
            }
        }
    }

    private fun extractAnimeSearchCandidate(title: String, url: String): String {
        var cleaned = title
            .replace(Regex("""reanime.*""", RegexOption.IGNORE_CASE), "")
            .replace(Regex("""\b(episode|ep\.?|화|자막|무료|시청|다시보기|1080p|720p|sub|dub)\b.*""", RegexOption.IGNORE_CASE), "")
            .replace(Regex("""\[[^\]]*\]|\([^)]*\)"""), " ")
            .replace(Regex("""[^\p{L}\p{N}\s:!?·-]"""), " ")
            .replace(Regex("""\s+"""), " ")
            .trim()

        if (cleaned.length < 2 && url.isNotBlank()) {
            val slug = Uri.parse(url).lastPathSegment.orEmpty()
                .replace("-", " ")
                .replace("_", " ")
                .trim()
            if (slug.length >= 2) cleaned = slug
        }
        return cleaned
    }

    private fun queryAnissiaDirectMatch(query: String): Pair<String, String>? {
        if (query.isBlank()) return null
        return try {
            val encoded = URLEncoder.encode(query, "UTF-8")
            val apiUrl = "https://anissia.net/api/anime/CAPTION/search?q=$encoded&page=0"
            val conn = (URL(apiUrl).openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 5000
                readTimeout = 6000
                setRequestProperty("User-Agent", "Mozilla/5.0")
                setRequestProperty("Referer", ANISSIA_HOME_URL)
            }
            if (conn.responseCode !in 200..299) {
                conn.disconnect()
                return null
            }
            val raw = conn.inputStream.bufferedReader().use { it.readText() }
            conn.disconnect()

            val json = JSONObject(raw)
            val list = json.optJSONArray("data") ?: json.optJSONArray("content") ?: return null
            if (list.length() == 0) return null

            val first = list.optJSONObject(0) ?: return null
            val title = first.optString("subject", first.optString("title", query))
            val subUrl = first.optString("url", first.optString("link", ""))
            if (subUrl.isBlank()) return null

            val fullSubUrl = if (subUrl.startsWith("http")) subUrl else "https://anissia.net$subUrl"
            val subBytes = downloadBinaryUrl(fullSubUrl, ANISSIA_HOME_URL) ?: return null
            val decoded = if (isZipBytes(subBytes)) {
                extractSubtitlesFromZip(subBytes).firstOrNull()?.second ?: return null
            } else {
                decodeSubtitleBytes(subBytes, fullSubUrl.lowercase(Locale.ROOT))
            }

            if (parseSubtitleContent(decoded, title).isEmpty()) return null
            title to decoded
        } catch (_: Exception) {
            null
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun openInAppAnissiaBrowser(initialQuery: String) {
        dismissAnissiaDialog()
        anissiaCurrentUrl = ANISSIA_HOME_URL

        val wrapper = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(Color.parseColor("#14171F"))
        }

        val header = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
            setPadding(dpToPx(12), dpToPx(8), dpToPx(12), dpToPx(8))
            setBackgroundColor(Color.parseColor("#1E2330"))
        }

        val tvInfo = TextView(this).apply {
            text = if (initialQuery.isNotBlank()) "애니시아 자막 선택 (추천 검색: $initialQuery)" else "애니시아 자막 선택"
            setTextColor(Color.WHITE)
            textSize = 14f
            layoutParams = LinearLayout.LayoutParams(0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f)
        }

        val btnClose = Button(this).apply {
            text = "닫기"
            setOnClickListener { dismissAnissiaDialog() }
        }

        header.addView(tvInfo)
        header.addView(btnClose)
        wrapper.addView(header)

        val innerWebView = WebView(this).apply {
            layoutParams = LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                0,
                1f
            )
            settings.javaScriptEnabled = true
            settings.domStorageEnabled = true
            settings.userAgentString = webView.settings.userAgentString
            CookieManager.getInstance().setAcceptThirdPartyCookies(this, true)

            setDownloadListener { url, _, contentDisposition, mimeType, _ ->
                lifecycleScope.launch(Dispatchers.IO) {
                    val bytes = downloadBinaryUrl(url, anissiaCurrentUrl)
                    withContext(Dispatchers.Main) {
                        if (bytes != null && bytes.isNotEmpty()) {
                            handleDownloadedSubtitleBytes(
                                fileName = extractFileName(contentDisposition, url, mimeType),
                                bytes = bytes
                            )
                            dismissAnissiaDialog()
                        } else {
                            Toast.makeText(
                                this@MainActivity,
                                "자막 파일을 내려받지 못했습니다.",
                                Toast.LENGTH_SHORT
                            ).show()
                        }
                    }
                }
            }

            webViewClient = object : WebViewClient() {
                override fun shouldOverrideUrlLoading(
                    view: WebView?,
                    request: WebResourceRequest?
                ): Boolean {
                    val target = request?.url?.toString() ?: return false
                    val lower = target.lowercase(Locale.ROOT)
                    if (lower.endsWith(".ass") || lower.endsWith(".srt") ||
                        lower.endsWith(".smi") || lower.endsWith(".vtt") || lower.endsWith(".zip") ||
                        lower.contains("download") || lower.contains("caption")
                    ) {
                        lifecycleScope.launch(Dispatchers.IO) {
                            val bytes = downloadBinaryUrl(target, anissiaCurrentUrl)
                            if (bytes != null && bytes.isNotEmpty() && isLikelySubtitleBytes(bytes, lower)) {
                                withContext(Dispatchers.Main) {
                                    handleDownloadedSubtitleBytes(
                                        fileName = extractFileName(null, target, null),
                                        bytes = bytes
                                    )
                                    dismissAnissiaDialog()
                                }
                            }
                        }
                    }
                    return false
                }

                override fun onPageFinished(view: WebView?, url: String?) {
                    super.onPageFinished(view, url)
                    if (!url.isNullOrBlank()) {
                        anissiaCurrentUrl = url
                    }
                }
            }

            loadUrl(ANISSIA_HOME_URL)
        }

        anissiaWebView = innerWebView
        wrapper.addView(innerWebView)

        val dialog = AlertDialog.Builder(this, android.R.style.Theme_DeviceDefault_NoActionBar_Fullscreen)
            .setView(wrapper)
            .create()

        dialog.setOnDismissListener {
            anissiaBackPressedCallback?.remove()
            anissiaBackPressedCallback = null
            anissiaWebView?.destroy()
            anissiaWebView = null
            anissiaDialog = null
            updateStatusBanner("준비 완료")
        }

        anissiaBackPressedCallback = object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                val wv = anissiaWebView
                if (wv != null && wv.canGoBack()) {
                    wv.goBack()
                } else {
                    dismissAnissiaDialog()
                }
            }
        }
        onBackPressedDispatcher.addCallback(this, anissiaBackPressedCallback!!)

        anissiaDialog = dialog
        dialog.show()
    }

    private fun dismissAnissiaDialog() {
        try {
            anissiaDialog?.dismiss()
        } catch (_: Exception) {
        }
    }

    private fun downloadBinaryUrl(targetUrl: String, referer: String): ByteArray? {
        return try {
            val conn = (URL(targetUrl).openConnection() as HttpURLConnection).apply {
                requestMethod = "GET"
                connectTimeout = 8000
                readTimeout = 12000
                instanceFollowRedirects = true
                setRequestProperty("User-Agent", webView.settings.userAgentString)
                if (referer.isNotBlank()) setRequestProperty("Referer", referer)
                val cookies = CookieManager.getInstance().getCookie(targetUrl)
                if (!cookies.isNullOrBlank()) setRequestProperty("Cookie", cookies)
            }
            if (conn.responseCode !in 200..299) {
                conn.disconnect()
                return null
            }
            val bytes = conn.inputStream.use { it.readBytes() }
            conn.disconnect()
            bytes
        } catch (_: Exception) {
            null
        }
    }

    private fun isLikelySubtitleBytes(bytes: ByteArray, lowerUrl: String): Boolean {
        if (isZipBytes(bytes)) return true
        if (lowerUrl.endsWith(".ass") || lowerUrl.endsWith(".srt") ||
            lowerUrl.endsWith(".smi") || lowerUrl.endsWith(".vtt")
        ) {
            return true
        }
        val sample = decodeSubtitleBytes(bytes.take(4096).toByteArray(), lowerUrl)
        return sample.contains("Dialogue:", ignoreCase = true) ||
            sample.contains("-->") ||
            sample.contains("<SYNC", ignoreCase = true)
    }

    private fun extractFileName(contentDisposition: String?, url: String, mimeType: String?): String {
        if (!contentDisposition.isNullOrBlank()) {
            val m = Regex("""filename\*?=(?:UTF-8''|")?([^";\r\n]+)""", RegexOption.IGNORE_CASE)
                .find(contentDisposition)
            if (m != null) {
                return Uri.decode(m.groupValues[1].trim().trim('"'))
            }
        }
        val seg = Uri.parse(url).lastPathSegment
        if (!seg.isNullOrBlank()) return Uri.decode(seg)
        return when {
            mimeType?.contains("zip", ignoreCase = true) == true -> "anissia_sub.zip"
            else -> "anissia_sub.ass"
        }
    }

    private fun handleDownloadedSubtitleBytes(fileName: String, bytes: ByteArray) {
        val lower = fileName.lowercase(Locale.ROOT)
        if (lower.endsWith(".zip") || isZipBytes(bytes)) {
            val list = extractSubtitlesFromZip(bytes)
            if (list.isNotEmpty()) {
                val (entryName, content) = list.first()
                applyLoadedSubtitleContent(
                    name = "$fileName ($entryName)",
                    rawContent = content,
                    isTranslated = false,
                    saveToRecent = true
                )
            } else {
                Toast.makeText(this, "ZIP 파일에서 자막을 찾지 못했습니다.", Toast.LENGTH_SHORT).show()
            }
        } else {
            val text = decodeSubtitleBytes(bytes, lower)
            applyLoadedSubtitleContent(
                name = fileName,
                rawContent = text,
                isTranslated = false,
                saveToRecent = true
            )
        }
    }

    // ==================== Recent Subtitles (Up to 10) ====================

    private fun saveSubtitleToRecent(name: String, rawContent: String, isTranslated: Boolean) {
        val list = getRecentSubtitles().toMutableList()
        list.removeAll { it.name == name }
        list.add(
            0,
            RecentSubtitleEntry(
                name = name,
                content = rawContent,
                isTranslated = isTranslated,
                savedAtMs = System.currentTimeMillis()
            )
        )
        while (list.size > MAX_RECENT_SUBS) {
            list.removeAt(list.lastIndex)
        }

        val arr = JSONArray()
        for (item in list) {
            arr.put(
                JSONObject().apply {
                    put("name", item.name)
                    put("contentB64", Base64.encodeToString(item.content.toByteArray(Charsets.UTF_8), Base64.NO_WRAP))
                    put("isTranslated", item.isTranslated)
                    put("savedAtMs", item.savedAtMs)
                }
            )
        }
        prefs.edit().putString(KEY_RECENT_SUBS_JSON, arr.toString()).apply()
    }

    private fun getRecentSubtitles(): List<RecentSubtitleEntry> {
        val rawJson = prefs.getString(KEY_RECENT_SUBS_JSON, null) ?: return emptyList()
        return try {
            val arr = JSONArray(rawJson)
            val result = mutableListOf<RecentSubtitleEntry>()
            for (i in 0 until arr.length()) {
                val obj = arr.optJSONObject(i) ?: continue
                val name = obj.optString("name", "").takeIf { it.isNotBlank() } ?: continue
                val b64 = obj.optString("contentB64", "")
                val content = if (b64.isNotBlank()) {
                    String(Base64.decode(b64, Base64.DEFAULT), Charsets.UTF_8)
                } else {
                    obj.optString("content", "")
                }
                if (content.isNotBlank()) {
                    result.add(
                        RecentSubtitleEntry(
                            name = name,
                            content = content,
                            isTranslated = obj.optBoolean("isTranslated", false),
                            savedAtMs = obj.optLong("savedAtMs", 0L)
                        )
                    )
                }
            }
            result.take(MAX_RECENT_SUBS)
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun showRecentSubtitlesDialog() {
        val recent = getRecentSubtitles()
        if (recent.isEmpty()) {
            Toast.makeText(this, "저장된 최근 자막 기록이 없습니다.", Toast.LENGTH_SHORT).show()
            return
        }

        val labels = recent.mapIndexed { idx, item ->
            val badge = if (item.isTranslated) " [AI 번역]" else ""
            "${idx + 1}. ${item.name}$badge"
        }.toTypedArray()

        AlertDialog.Builder(this)
            .setTitle("최근 자막 (최대 ${MAX_RECENT_SUBS}개)")
            .setItems(labels) { _, which ->
                val chosen = recent[which]
                applyLoadedSubtitleContent(
                    name = chosen.name,
                    rawContent = chosen.content,
                    isTranslated = chosen.isTranslated,
                    saveToRecent = true
                )
            }
            .setNegativeButton("닫기", null)
            .show()
    }

    // ==================== Lifecycle & Helpers ====================

    override fun onPause() {
        super.onPause()
        mainHandler.removeCallbacks(subtitleLoopRunnable)
        webView.onPause()
    }

    override fun onResume() {
        super.onResume()
        webView.onResume()
        mainHandler.removeCallbacks(subtitleLoopRunnable)
        mainHandler.post(subtitleLoopRunnable)
    }

    override fun onDestroy() {
        mainHandler.removeCallbacks(subtitleLoopRunnable)
        mainHandler.removeCallbacks(hideOverlayRunnable)
        cancelOngoingTranslation(restoreSnapshot = false)
        dismissAnissiaDialog()
        docStartScriptHandler?.remove()
        webView.stopLoading()
        webView.destroy()
        super.onDestroy()
    }

    private fun dpToPx(dp: Int): Int {
        return (dp * resources.displayMetrics.density).roundToInt()
    }
}
