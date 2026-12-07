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
import java.util.zip.ZipInputStream
import kotlin.math.roundToInt

data class SubtitleCue(
    val startMs: Long,
    val endMs: Long,
    val text: String
)

class MainActivity : AppCompatActivity() {

    private val baseUrl = "https://reanime.cz/"
    private val anissiaUrl = "https://anissia.net/"

    private lateinit var rootLayout: FrameLayout
    private lateinit var webView: WebView
    private lateinit var subtitleTextView: TextView
    private lateinit var panelScrollView: ScrollView
    private lateinit var statusTextView: TextView
    private lateinit var apiKeyInput: EditText

    private var customView: View? = null
    private var customViewCallback: WebChromeClient.CustomViewCallback? = null

    private var syncOffsetSec: Double = 0.0
    private var fontSizeSp: Float = 18f
    private var verticalMarginPx: Int = 120

    private var cues: List<SubtitleCue> = emptyList()
    private var currentTitle: String = ""
    private var translateJob: Job? = null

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

        val toggleBtn = Button(this).apply {
            text = "+"
            textSize = 16f
            setBackgroundColor(Color.parseColor("#CC1E1E1E"))
            setTextColor(Color.WHITE)
            setOnClickListener {
                panelScrollView.visibility =
                    if (panelScrollView.visibility == View.VISIBLE) View.GONE else View.VISIBLE
            }
        }
        rootLayout.addView(
            toggleBtn,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM or Gravity.END
            ).apply {
                bottomMargin = 36
                rightMargin = 24
            }
        )

        panelScrollView = ScrollView(this).apply {
            visibility = View.GONE
            setBackgroundColor(Color.parseColor("#E6141414"))
        }
        val panelBox = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setPadding(24, 24, 24, 24)
        }

        statusTextView = TextView(this).apply {
            text = "대기 중 (reanime.cz)"
            setTextColor(Color.LTGRAY)
            textSize = 12f
        }
        panelBox.addView(statusTextView)

        apiKeyInput = EditText(this).apply {
            hint = "Gemini API Key 입력"
            setText(prefs.getString("gemini_api_key", ""))
            setTextColor(Color.WHITE)
            setHintTextColor(Color.GRAY)
            textSize = 12f
        }
        panelBox.addView(apiKeyInput)

        val saveApiBtn = Button(this).apply {
            text = "API 키 저장"
            setOnClickListener {
                prefs.edit().putString("gemini_api_key", apiKeyInput.text.toString().trim()).apply()
                toast("Gemini API 키가 저장되었습니다.")
            }
        }
        panelBox.addView(saveApiBtn)

        val subActionRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
        }
        val pickFileBtn = Button(this).apply {
            text = "자막(.ass/.srt/.zip)"
            setOnClickListener {
                filePicker.launch(arrayOf("*/*"))
            }
        }
        val anissiaBtn = Button(this).apply {
            text = "애니시아 자막"
            setOnClickListener {
                fetchSubtitleFromAnissia()
            }
        }
        val clearSubBtn = Button(this).apply {
            text = "자막 끄기"
            setOnClickListener {
                cues = emptyList()
                subtitleTextView.text = ""
                subtitleTextView.visibility = View.GONE
                refreshStatusLabel()
            }
        }
        subActionRow.addView(pickFileBtn)
        subActionRow.addView(anissiaBtn)
        subActionRow.addView(clearSubBtn)
        panelBox.addView(subActionRow)

        val aiTranslateBtn = Button(this).apply {
            text = "AI 번역 (영/일 → 한)"
            setOnClickListener {
                startGeminiFallbackTranslation()
            }
        }
        panelBox.addView(aiTranslateBtn)

        panelBox.addView(sectionLabel("싱크 조절"))
        val syncRow = HorizontalScrollView(this)
        val syncInner = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        syncInner.addView(miniBtn("-1.0s") { adjustSync(-1.0) })
        syncInner.addView(miniBtn("-0.1s") { adjustSync(-0.1) })
        syncInner.addView(miniBtn("+0.1s") { adjustSync(0.1) })
        syncInner.addView(miniBtn("+1.0s") { adjustSync(1.0) })
        syncInner.addView(miniBtn("싱크 초기화") {
            syncOffsetSec = 0.0
            saveSettings()
            refreshStatusLabel()
        })
        syncRow.addView(syncInner)
        panelBox.addView(syncRow)

        panelBox.addView(sectionLabel("폰트 크기"))
        val fontRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        fontRow.addView(miniBtn("작게(-)") {
            fontSizeSp = (fontSizeSp - 2f).coerceAtLeast(10f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        fontRow.addView(miniBtn("크게(+)") {
            fontSizeSp = (fontSizeSp + 2f).coerceAtMost(42f)
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        fontRow.addView(miniBtn("폰트 초기화") {
            fontSizeSp = 18f
            subtitleTextView.textSize = fontSizeSp
            saveSettings()
            refreshStatusLabel()
        })
        panelBox.addView(fontRow)

        panelBox.addView(sectionLabel("자막 위치"))
        val posRow = LinearLayout(this).apply { orientation = LinearLayout.HORIZONTAL }
        posRow.addView(miniBtn("위로(▲)") {
            verticalMarginPx = (verticalMarginPx - 24).coerceAtLeast(16)
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        posRow.addView(miniBtn("아래로(▼)") {
            verticalMarginPx = (verticalMarginPx + 24).coerceAtMost(900)
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        posRow.addView(miniBtn("위치 초기화") {
            verticalMarginPx = 120
            applySubtitleMargin()
            saveSettings()
            refreshStatusLabel()
        })
        panelBox.addView(posRow)

        panelScrollView.addView(panelBox)
        rootLayout.addView(
            panelScrollView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM
            )
        )

        setContentView(rootLayout)
        refreshStatusLabel()
    }

    private fun sectionLabel(title: String): TextView = TextView(this).apply {
        text = title
        setTextColor(Color.WHITE)
        textSize = 12f
        setPadding(0, 12, 0, 4)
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
            "싱크 ${String.format("%+.1fs", syncOffsetSec)} | 크기 ${fontSizeSp.toInt()}sp | 위치 ${verticalMarginPx}px | 자막 ${cues.size}줄"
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

        webView.webViewClient = object : WebViewClient() {
            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                view?.evaluateJavascript("document.title") { title ->
                    currentTitle = title?.trim('"').orEmpty()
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
                val url = request?.url?.toString()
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

    private fun handlePickedSubtitleFile(uri: Uri) {
        CoroutineScope(Dispatchers.IO).launch {
            try {
                val inputStream = contentResolver.openInputStream(uri) ?: return@launch
                val name = uri.lastPathSegment?.lowercase().orEmpty()
                val parsed = when {
                    name.endsWith(".zip") -> parseZipStream(inputStream)
                    name.endsWith(".ass") -> parseAss(inputStream.bufferedReader().readText())
                    else -> parseSrt(inputStream.bufferedReader().readText())
                }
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

    private fun parseZipStream(rawStream: InputStream): List<SubtitleCue> {
        ZipInputStream(rawStream).use { zis ->
            var entry = zis.nextEntry
            while (entry != null) {
                if (!entry.isDirectory) {
                    val entryName = entry.name.lowercase()
                    if (entryName.endsWith(".srt") || entryName.endsWith(".ass")) {
                        val content = BufferedReader(InputStreamReader(zis)).readText()
                        return if (entryName.endsWith(".ass")) parseAss(content) else parseSrt(content)
                    }
                }
                zis.closeEntry()
                entry = zis.nextEntry
            }
        }
        return emptyList()
    }

    private fun parseSrt(raw: String): List<SubtitleCue> {
        val result = mutableListOf<SubtitleCue>()
        val blocks = raw.replace("\r\n", "\n").split("\n\n")
        val timeRegex = Regex("""(\d{2}):(\d{2}):(\d{2})[,.](\d{3})\s*-->\s*(\d{2}):(\d{2}):(\d{2})[,.](\d{3})""")
        for (block in blocks) {
            val lines = block.lines().filter { it.isNotBlank() }
            val match = lines.firstNotNullOfOrNull { timeRegex.find(it) } ?: continue
            val start = toMs(
                match.groupValues[1].toLong(),
                match.groupValues[2].toLong(),
                match.groupValues[3].toLong(),
                match.groupValues[4].toLong()
            )
            val end = toMs(
                match.groupValues[5].toLong(),
                match.groupValues[6].toLong(),
                match.groupValues[7].toLong(),
                match.groupValues[8].toLong()
            )
            val timeLineIdx = lines.indexOfFirst { timeRegex.containsMatchIn(it) }
            val text = lines.drop(timeLineIdx + 1).joinToString("\n").trim()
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

    private fun fetchSubtitleFromAnissia() {
        val queryTitle = currentTitle
            .replace(Regex("""(?i)\b(watch|free|anime|online|sub|dub|episode\s*\d+)\b"""), "")
            .replace("Re:Anime", "", ignoreCase = true)
            .trim()

        if (queryTitle.isBlank()) {
            toast("현재 페이지 제목을 찾지 못했습니다. 자막 파일을 직접 선택해 주세요.")
            return
        }

        CoroutineScope(Dispatchers.IO).launch {
            try {
                val encoded = URLEncoder.encode(queryTitle, "UTF-8")
                val conn = URL("$anissiaUrl?search=$encoded").openConnection() as HttpURLConnection
                conn.connectTimeout = 8000
                conn.readTimeout = 8000
                val html = conn.inputStream.bufferedReader().readText()
                conn.disconnect()

                val found = html.contains(queryTitle, ignoreCase = true)
                withContext(Dispatchers.Main) {
                    if (found) {
                        toast("애니시아에서 '$queryTitle' 항목을 확인했습니다.")
                    } else {
                        toast("애니시아 자동 매칭 자막이 없습니다. AI 번역을 실행해 주세요.")
                    }
                }
            } catch (e: Exception) {
                withContext(Dispatchers.Main) {
                    toast("애니시아 조회 실패: ${e.message}")
                }
            }
        }
    }

    private fun startGeminiFallbackTranslation() {
        val apiKey = prefs.getString("gemini_api_key", "").orEmpty().trim()
        if (apiKey.isBlank()) {
            toast("먼저 Gemini API 키를 입력하고 저장해 주세요.")
            return
        }

        translateJob?.cancel()
        translateJob = CoroutineScope(Dispatchers.Main).launch {
            toast("영상의 영어(메인)/일어(서브) 자막 추출 중...")
            val js = """
                (function() {
                    const tracks = Array.from(document.querySelectorAll('track'));
                    const preferred = tracks.find(t => /en/i.test(t.srclang || t.label || ''))
                        || tracks.find(t => /ja|jp/i.test(t.srclang || t.label || ''));
                    if (preferred && preferred.track && preferred.track.cues) {
                        return Array.from(preferred.track.cues).map(c => ({
                            startMs: Math.round((c.startTime || 0) * 1000),
                            endMs: Math.round((c.endTime || 0) * 1000),
                            text: (c.text || '').trim()
                        })).filter(x => x.text.length > 0);
                    }
                    return [];
                })();
            """.trimIndent()

            webView.evaluateJavascript(js) { rawJson ->
                val extracted = parseTrackJson(rawJson)
                if (extracted.isEmpty()) {
                    toast("웹 트랙에서 영/일 자막을 찾지 못했습니다. 자막 파일을 직접 업로드해 주세요.")
                    return@evaluateJavascript
                }
                translateCuesWithGemini(apiKey, extracted)
            }
        }
    }

    private fun parseTrackJson(rawJson: String?): List<SubtitleCue> {
        if (rawJson.isNullOrBlank() || rawJson == "null") return emptyList()
        return try {
            val arr = JSONArray(rawJson)
            (0 until arr.length()).mapNotNull { idx ->
                val obj = arr.getJSONObject(idx)
                val text = obj.optString("text").trim()
                if (text.isEmpty()) null
                else SubtitleCue(
                    startMs = obj.optLong("startMs", 0L),
                    endMs = obj.optLong("endMs", 0L),
                    text = text
                )
            }
        } catch (_: Exception) {
            emptyList()
        }
    }

    private fun translateCuesWithGemini(apiKey: String, sourceCues: List<SubtitleCue>) {
        CoroutineScope(Dispatchers.IO).launch {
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
                    반드시 입력된 번호(1|...) 형식을 유지하고, 설명 없이 번역된 줄만 출력하세요.
                    $linesPayload
                """.trimIndent()

                val translatedText = callGeminiWithFallback(apiKey, models, prompt)
                if (translatedText == null) {
                    withContext(Dispatchers.Main) {
                        toast("Gemini 번역 중 오류가 발생했습니다.")
                    }
                    return@launch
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

        val js = """
            (function() {
                const v = document.querySelector('video');
                return v ? Math.round((v.currentTime || 0) * 1000) : -1;
            })();
        """.trimIndent()

        webView.evaluateJavascript(js) { res ->
            val videoMs = res?.toLongOrNull() ?: -1L
            if (videoMs < 0L) return@evaluateJavascript

            val adjustedMs = videoMs + (syncOffsetSec * 1000.0).toLong()
            val active = cues.firstOrNull { adjustedMs in it.startMs..it.endMs }
            if (active != null) {
                subtitleTextView.text = active.text
                subtitleTextView.visibility = View.VISIBLE
            } else {
                subtitleTextView.visibility = View.GONE
            }
        }
    }

    private fun toast(msg: String) {
        Toast.makeText(this, msg, Toast.LENGTH_SHORT).show()
    }

    @Deprecated("Deprecated in Java")
    override fun onBackPressed() {
        if (panelScrollView.visibility == View.VISIBLE) {
            panelScrollView.visibility = View.GONE
        } else if (customView != null) {
            webView.webChromeClient?.onHideCustomView()
        } else if (webView.canGoBack()) {
            webView.goBack()
        } else {
            super.onBackPressed()
        }
    }
}
