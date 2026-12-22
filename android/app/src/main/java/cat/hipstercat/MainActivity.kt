package cat.hipstercat

import android.Manifest
import android.app.Activity
import android.content.pm.PackageManager
import android.graphics.Color
import android.graphics.Typeface
import android.graphics.drawable.GradientDrawable
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.os.Bundle
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.util.AtomicFile
import android.util.Log
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.webkit.WebChromeClient
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import android.widget.ImageView
import android.widget.LinearLayout
import android.widget.ScrollView
import android.widget.TextView
import androidx.core.content.res.ResourcesCompat
import androidx.core.view.ViewCompat
import androidx.core.view.WindowInsetsCompat
import com.google.zxing.BarcodeFormat
import com.google.zxing.DecodeHintType
import com.google.zxing.LuminanceSource
import com.google.zxing.MultiFormatReader
import com.google.zxing.Reader
import com.google.zxing.Result
import com.google.zxing.ResultPoint
import com.journeyapps.barcodescanner.BarcodeCallback
import com.journeyapps.barcodescanner.BarcodeResult
import com.journeyapps.barcodescanner.BarcodeView
import com.journeyapps.barcodescanner.CameraPreview
import com.journeyapps.barcodescanner.Decoder
import com.journeyapps.barcodescanner.DecoderFactory
import java.util.EnumMap
import org.json.JSONException
import org.json.JSONObject
import org.json.JSONTokener
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.FileNotFoundException
import java.io.IOException
import java.net.HttpURLConnection
import java.net.URL
import java.text.DateFormat
import java.util.Date
import java.util.concurrent.Executors

class MainActivity : Activity(), SensorEventListener {
    private enum class State { HOME, SCANNING, WAITING, LOADING, PLAYING, FINISHED }
    private enum class CatalogStatus { CHECKING, CURRENT, FAILED }

    companion object {
        private const val CATALOG_URL = "https://raw.githubusercontent.com/aniollidon/temacles/refs/heads/main/manager/catalog.json"
        private const val MAX_CATALOG_BYTES = 2 * 1024 * 1024
        private val catalogExecutor = Executors.newSingleThreadExecutor()
        private val catalogLock = Any()
    }

    // Vinil Mediterrani palette
    private val background = Color.parseColor("#1A1D24")
    private val backgroundBottom = Color.parseColor("#14171D")
    private val surface = Color.parseColor("#232732")
    private val surfaceBorder = Color.parseColor("#323846")
    private val secondaryButton = Color.parseColor("#272C38")
    private val cream = Color.parseColor("#FAF4E8")
    private val muted = Color.parseColor("#B4AEA2")
    private val terracotta = Color.parseColor("#D1493B")
    private val gold = Color.parseColor("#E5A93B")
    private val goldBg = Color.parseColor("#2E281E")
    private val tealText = Color.parseColor("#7EC7C3")
    private val tealBg = Color.parseColor("#1D3436")
    private val noticeBg = Color.parseColor("#342122")
    private val noticeBorder = Color.parseColor("#7A352E")

    private val fontRegular by lazy { ResourcesCompat.getFont(this, R.font.plus_jakarta_sans_regular) ?: Typeface.SANS_SERIF }
    private val fontMedium by lazy { ResourcesCompat.getFont(this, R.font.plus_jakarta_sans_medium) ?: Typeface.SANS_SERIF }
    private val fontBold by lazy { ResourcesCompat.getFont(this, R.font.plus_jakarta_sans_bold) ?: Typeface.DEFAULT_BOLD }
    private val fontExtraBold by lazy { ResourcesCompat.getFont(this, R.font.plus_jakarta_sans_extrabold) ?: Typeface.DEFAULT_BOLD }

    private lateinit var sensors: SensorManager
    private val handler = Handler(Looper.getMainLooper())
    private val catalogFile by lazy { AtomicFile(File(filesDir, "catalog.json")) }
    private var catalog: Map<String, Song> = emptyMap()
    private var catalogFingerprint: String? = null
    private var catalogError: String? = null
    private var catalogStatus = CatalogStatus.CHECKING
    private var catalogCheckRunning = false
    private var catalogUpdateError: String? = null
    private var lastCatalogCheck = 0L
    private var developerMode = false
    private var logoTaps = 0
    private var sensorAvailable = true
    private var message: String? = null
    private var song: Song? = null
    private var state = State.HOME
    private var scanner: BarcodeView? = null
    private var web: WebView? = null
    private var resumed = false
    private var generation = 0
    private var downSince = 0L
    private var upSince = 0L
    private var faceDown = false
    private var loadStarted = 0L

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        window.statusBarColor = background
        window.navigationBarColor = backgroundBottom
        @Suppress("DEPRECATION")
        window.decorView.systemUiVisibility = window.decorView.systemUiVisibility and
            (View.SYSTEM_UI_FLAG_LIGHT_STATUS_BAR or View.SYSTEM_UI_FLAG_LIGHT_NAVIGATION_BAR).inv()
        sensors = getSystemService(SENSOR_SERVICE) as SensorManager
        sensorAvailable = sensors.getDefaultSensor(Sensor.TYPE_ACCELEROMETER) != null
        developerMode = savedInstanceState?.getBoolean("developerMode") ?: false
        lastCatalogCheck = getSharedPreferences("catalog_status", MODE_PRIVATE).getLong("last_check", 0L)
        val cached = try {
            readCachedCatalog(catalogFile)
        } catch (error: IOException) {
            Log.w("Catalog", "No es pot llegir el catàleg desat.", error)
            null
        }
        var cachedValid = false
        if (cached != null) {
            try {
                val snapshot = Catalog.snapshot(cached)
                catalog = snapshot.songs
                catalogFingerprint = snapshot.fingerprint
                cachedValid = true
            } catch (error: JSONException) {
                Log.w("Catalog", "El catàleg desat no és vàlid; s'utilitzarà el catàleg inclòs.", error)
            } catch (error: IllegalArgumentException) {
                Log.w("Catalog", "El catàleg desat no és vàlid; s'utilitzarà el catàleg inclòs.", error)
            }
        }
        try {
            if (!cachedValid) {
                val snapshot = Catalog.snapshot(assets.open("catalog.json").bufferedReader(Charsets.UTF_8).use { it.readText() })
                catalog = snapshot.songs
                catalogFingerprint = snapshot.fingerprint
            }
            if (catalog.isEmpty()) catalogError = "El catàleg és buit."
        } catch (error: IOException) {
            catalogError = "No es pot llegir el catàleg: ${error.message}"
        } catch (error: JSONException) {
            catalogError = "El catàleg no és un JSON vàlid: ${error.message}"
        } catch (error: IllegalArgumentException) {
            catalogError = "Catàleg invàlid: ${error.message}"
        }
        render()
        checkCatalog()
    }

    override fun onSaveInstanceState(outState: Bundle) {
        outState.putBoolean("developerMode", developerMode)
        super.onSaveInstanceState(outState)
    }

    private fun checkCatalog() {
        if (catalogCheckRunning) return
        catalogCheckRunning = true
        catalogStatus = CatalogStatus.CHECKING
        catalogUpdateError = null
        if (state == State.HOME && developerMode) render()
        val updater = CatalogUpdater(
            load = { readCachedCatalog(catalogFile) },
            save = { text -> saveCachedCatalog(catalogFile, text) },
            download = { downloadCatalog() }
        )
        catalogExecutor.execute {
            try {
                val updated = updater.update()
                handler.post {
                    if (!isDestroyed) {
                        catalog = updated.songs
                        catalogFingerprint = updated.fingerprint
                        catalogError = if (catalog.isEmpty()) "El catàleg és buit." else null
                        catalogCheckRunning = false
                        catalogStatus = CatalogStatus.CURRENT
                        lastCatalogCheck = System.currentTimeMillis()
                        getSharedPreferences("catalog_status", MODE_PRIVATE).edit()
                            .putLong("last_check", lastCatalogCheck).apply()
                        if (state == State.HOME) render()
                    }
                }
            } catch (error: IOException) {
                reportCatalogUpdateError(error)
            } catch (error: JSONException) {
                reportCatalogUpdateError(error)
            } catch (error: IllegalArgumentException) {
                reportCatalogUpdateError(error)
            }
        }
    }

    private fun readCachedCatalog(file: AtomicFile): String? = synchronized(catalogLock) {
        try {
            file.openRead().bufferedReader(Charsets.UTF_8).use { it.readText() }
        } catch (error: FileNotFoundException) {
            if (file.baseFile.exists()) throw error
            null
        }
    }

    private fun saveCachedCatalog(file: AtomicFile, text: String) = synchronized(catalogLock) {
        val output = file.startWrite()
        try {
            output.write(text.toByteArray(Charsets.UTF_8))
            file.finishWrite(output)
        } catch (error: IOException) {
            file.failWrite(output)
            throw error
        }
    }

    private fun downloadCatalog(): String {
        val connection = URL(CATALOG_URL).openConnection() as HttpURLConnection
        try {
            connection.connectTimeout = 5000
            connection.readTimeout = 10000
            connection.useCaches = false
            val status = connection.responseCode
            if (status != HttpURLConnection.HTTP_OK) throw IOException("HTTP $status")
            return connection.inputStream.use { input ->
                val output = ByteArrayOutputStream()
                val buffer = ByteArray(8192)
                while (true) {
                    val count = input.read(buffer)
                    if (count == -1) break
                    if (output.size() + count > MAX_CATALOG_BYTES) throw IOException("El catàleg és massa gran.")
                    output.write(buffer, 0, count)
                }
                output.toString(Charsets.UTF_8.name())
            }
        } finally {
            connection.disconnect()
        }
    }

    private fun reportCatalogUpdateError(error: Exception) {
        Log.w("Catalog", "No s'ha pogut actualitzar el catàleg.", error)
        handler.post {
            if (!isDestroyed) {
                catalogCheckRunning = false
                catalogStatus = CatalogStatus.FAILED
                catalogUpdateError = error.message
                if (state == State.HOME && developerMode) render()
            }
        }
    }

    override fun onResume() {
        super.onResume()
        resumed = true
        sensors.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)?.let {
            sensors.registerListener(this, it, SensorManager.SENSOR_DELAY_NORMAL)
        }
        if (state == State.SCANNING && hasCameraPermission()) scanner?.resume()
    }

    override fun onPause() {
        resumed = false
        scanner?.pause()
        sensors.unregisterListener(this)
        if (state == State.LOADING || state == State.PLAYING || state == State.WAITING) {
            resetPlayer()
            message = "Reproducció interrompuda. Torna a començar."
            render()
        }
        super.onPause()
    }

    private fun hasCameraPermission() = checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED

    private fun startScan() {
        resetPlayer()
        message = null
        state = State.SCANNING
        render()
        if (hasCameraPermission()) {
            if (resumed) scanner?.resume()
        } else {
            requestPermissions(arrayOf(Manifest.permission.CAMERA), 1)
        }
    }

    override fun onRequestPermissionsResult(requestCode: Int, permissions: Array<out String>, grantResults: IntArray) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults)
        if (requestCode != 1 || state != State.SCANNING) return
        if (grantResults.firstOrNull() == PackageManager.PERMISSION_GRANTED) {
            if (resumed) scanner?.resume()
        } else {
            showHome("Cal el permís de càmera per escanejar. Activa'l a la configuració del dispositiu.")
        }
    }

    private class DualCodeDecoder(
        reader: Reader,
        private val validPrefixes: Set<String>
    ) : Decoder(reader) {
        override fun decode(source: LuminanceSource): Result? {
            val circular = RingCodeDecoder.decode(
                source.matrix,
                source.width,
                source.height,
                validPrefixes
            )
            if (circular != null) {
                return Result(
                    "hipsterCAT:c1:${circular.tokenHex}",
                    null,
                    emptyArray(),
                    BarcodeFormat.DATA_MATRIX
                )
            }
            return super.decode(source)
        }
    }

    private fun scanResult(contents: String) {
        if (state != State.SCANNING) return
        scanner?.pause()
        scanner = null
        val found = Catalog.findSong(contents, catalog)
        if (found == null) {
            showHome("Codi invàlid o targeta no inclosa en aquest catàleg.")
            return
        }
        song = found
        downSince = 0
        upSince = 0
        faceDown = false
        state = State.WAITING
        render()
    }

    override fun onSensorChanged(event: SensorEvent) {
        val now = SystemClock.elapsedRealtime()
        val z = event.values[2]
        if (z < -7f) {
            upSince = 0
            if (downSince == 0L) downSince = now
            if (now - downSince >= 500) faceDown = true
        } else if (z > -3f) {
            downSince = 0
            if (upSince == 0L) upSince = now
            if (now - upSince >= 250) faceDown = false
        }
        if (state == State.LOADING && !faceDown) {
            closeWeb()
            state = State.WAITING
            message = "La càrrega s'ha interromput. Torna-ho a provar."
            render()
        } else if (state == State.WAITING && faceDown) {
            loadPlayer()
        }
    }

    override fun onAccuracyChanged(sensor: Sensor?, accuracy: Int) = Unit

    private fun loadPlayer() {
        val selected = song ?: return
        state = State.LOADING
        message = null
        loadStarted = SystemClock.elapsedRealtime()
        val token = ++generation
        val player = WebView(this)
        web = player
        player.settings.javaScriptEnabled = true
        player.settings.mediaPlaybackRequiresUserGesture = false
        player.webViewClient = WebViewClient()
        player.webChromeClient = WebChromeClient()
        render()
        val fragment = if (selected.start == null) "" else
            ",startSeconds:${selected.start},endSeconds:${selected.end}"
        val origin = "https://$packageName"
        val html = """
            <!doctype html><html><head><meta name="viewport" content="width=device-width, initial-scale=1">
            <meta name="referrer" content="strict-origin-when-cross-origin"></head><body style="margin:0;background:#1A1D24">
            <div id="player"></div>
            <script src="https://www.youtube.com/iframe_api"></script>
            <script>
            let state = -2, error = null, blocked = false;
            function onYouTubeIframeAPIReady() {
              new YT.Player('player', {width:'100%', height:'270',
                playerVars:{origin:'$origin'},
                events:{
                  onReady:e=>e.target.loadVideoById({videoId:'${selected.videoId}'$fragment}),
                  onStateChange:e=>state=e.data,
                  onError:e=>error=e.data,
                  onAutoplayBlocked:()=>blocked=true
                }
              });
            }
            function readStatus() { return JSON.stringify({state, error, blocked}); }
            </script></body></html>
        """.trimIndent()
        player.loadDataWithBaseURL("$origin/", html, "text/html", "UTF-8", null)
        pollPlayer(player, token)
    }

    private fun pollPlayer(player: WebView, token: Int) {
        handler.postDelayed({
            if (token != generation || web !== player) return@postDelayed
            if (state == State.LOADING && SystemClock.elapsedRealtime() - loadStarted > 30000) {
                showHome("El vídeo ha trigat massa a carregar. Comprova la connexió.")
                return@postDelayed
            }
            player.evaluateJavascript("typeof readStatus === 'function' ? readStatus() : null") { value ->
                if (token != generation || web !== player) return@evaluateJavascript
                try {
                    val decoded = JSONTokener(value).nextValue()
                    if (decoded is String) {
                        val result = JSONObject(decoded)
                        when {
                            !result.isNull("error") -> {
                                showHome("No es pot reproduir el vídeo (error ${result.getInt("error")}).")
                                return@evaluateJavascript
                            }
                            result.getBoolean("blocked") -> {
                                showHome("YouTube ha bloquejat la reproducció automàtica.")
                                return@evaluateJavascript
                            }
                            result.getInt("state") == 1 && state == State.LOADING -> {
                                if (!faceDown) {
                                    closeWeb()
                                    state = State.WAITING
                                    message = "Torna-ho a provar."
                                } else {
                                    state = State.PLAYING
                                }
                                render()
                            }
                            result.getInt("state") == 0 && state == State.PLAYING -> {
                                closeWeb()
                                state = State.FINISHED
                                render()
                                return@evaluateJavascript
                            }
                        }
                    }
                    if (state == State.LOADING || state == State.PLAYING) pollPlayer(player, token)
                } catch (error: JSONException) {
                    showHome("Error llegint l'estat del reproductor: ${error.message}")
                }
            }
        }, 200)
    }

    private fun render() {
        (web?.parent as? ViewGroup)?.removeView(web)
        val scroll = ScrollView(this).apply {
            isFillViewport = true
            background = GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM,
                intArrayOf(this@MainActivity.background, backgroundBottom)
            )
        }
        ViewCompat.setOnApplyWindowInsetsListener(scroll) { view, windowInsets ->
            val insets = windowInsets.getInsets(WindowInsetsCompat.Type.systemBars() or WindowInsetsCompat.Type.displayCutout())
            view.setPadding(insets.left, insets.top, insets.right, insets.bottom)
            windowInsets
        }
        val column = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            setPadding(dp(12), dp(14), dp(12), dp(14))
        }
        scroll.addView(column, FrameLayout.LayoutParams(
            ViewGroup.LayoutParams.MATCH_PARENT,
            ViewGroup.LayoutParams.MATCH_PARENT
        ))
        setContentView(scroll)

        val contentWidth = minOf(resources.displayMetrics.widthPixels - dp(24), dp(420))

        // Always render split-color TEM + ACLES wordmark matching the physical cards
        val brand = LinearLayout(this).apply {
            gravity = Gravity.CENTER
            orientation = LinearLayout.HORIZONTAL
            setPadding(dp(12), dp(4), dp(12), dp(6))
            setOnClickListener { tapLogo() }
        }
        brand.addView(label("TEM", 18f, cream, fontExtraBold).apply { letterSpacing = 0.14f })
        brand.addView(label("ACLES", 18f, gold, fontExtraBold).apply { letterSpacing = 0.14f })
        column.addView(brand)

        when (state) {
            State.HOME -> {
                flexSpace(column, 24)
                val hero = LinearLayout(this).apply {
                    orientation = LinearLayout.VERTICAL
                    gravity = Gravity.CENTER_HORIZONTAL
                }
                hero.addView(ImageView(this).apply {
                    setImageResource(R.drawable.vinyl_disc)
                    contentDescription = "Disc de vinil Temacles"
                    setOnClickListener { tapLogo() }
                }, LinearLayout.LayoutParams(dp(184), dp(184)))
                space(hero, 28)
                hero.addView(label("Que soni\nla música!", 34f, cream, fontExtraBold).apply {
                    setLineSpacing(0f, 1.06f)
                })
                space(hero, 10)
                hero.addView(label("Una targeta, una cançó.", 15f, muted, fontRegular))
                notice(hero, catalogError ?: if (!sensorAvailable) "Aquest dispositiu no té acceleròmetre." else message)
                if (developerMode) {
                    val status = when (catalogStatus) {
                        CatalogStatus.CHECKING -> "Comprovant..."
                        CatalogStatus.CURRENT -> "Actualitzat en la darrera comprovació"
                        CatalogStatus.FAILED -> "No s'ha pogut comprovar" +
                            (catalogUpdateError?.let { ": $it" } ?: ".")
                    }
                    val checked = if (lastCatalogCheck == 0L) "Mai" else
                        DateFormat.getDateTimeInstance(DateFormat.SHORT, DateFormat.SHORT).format(Date(lastCatalogCheck))
                    devPanel(
                        hero,
                        "Mode desenvolupador\nEstat: $status\n" +
                            "Catàleg SHA-256: ${catalogFingerprint?.take(12) ?: "no disponible"}\n" +
                            "Última comprovació correcta: $checked"
                    )
                    space(hero, 12)
                    hero.addView(
                        action("Comprova ara", primary = false, enabled = !catalogCheckRunning) { checkCatalog() },
                        fullWidth()
                    )
                }
                column.addView(hero, LinearLayout.LayoutParams(contentWidth, ViewGroup.LayoutParams.WRAP_CONTENT))
                flexSpace(column, 32)
                column.addView(
                    action(
                        "Escaneja targeta",
                        primary = true,
                        iconRes = R.drawable.ic_qr_scan,
                        enabled = catalogError == null && sensorAvailable
                    ) { startScan() },
                    LinearLayout.LayoutParams(contentWidth, ViewGroup.LayoutParams.WRAP_CONTENT)
                )
            }
            State.SCANNING -> {
                space(column, 10)
                val card = surfaceCard(column)
                badge(card, "01  ·  TARGETA")
                space(card, 12)
                card.addView(label("Enquadra el codi", 26f, cream, fontExtraBold))
                space(card, 4)
                card.addView(label("Apunta al cercle del revers de la targeta.", 14f, muted, fontRegular))
                space(card, 14)
                val frame = FrameLayout(this).apply {
                    background = rounded(Color.BLACK, 20)
                    clipToOutline = true
                    minimumHeight = dp(260)
                }
                val validPrefixes = catalog.keys.mapTo(HashSet()) { it.take(11) }
                val preview = BarcodeView(this).apply {
                    setUseTextureView(true)
                    decoderFactory = DecoderFactory { hints ->
                        val qrHints = EnumMap<DecodeHintType, Any>(DecodeHintType::class.java)
                        if (hints != null) qrHints.putAll(hints)
                        qrHints[DecodeHintType.POSSIBLE_FORMATS] = listOf(BarcodeFormat.QR_CODE)
                        val reader = MultiFormatReader().apply { setHints(qrHints) }
                        DualCodeDecoder(reader, validPrefixes)
                    }
                    addStateListener(object : CameraPreview.StateListener {
                        override fun previewSized() = Unit
                        override fun previewStarted() = Unit
                        override fun previewStopped() = Unit
                        override fun cameraClosed() = Unit
                        override fun cameraError(error: Exception) {
                            if (state == State.SCANNING) showHome("No es pot obrir la càmera: ${error.message}")
                        }
                    })
                    decodeSingle(object : BarcodeCallback {
                        override fun barcodeResult(result: BarcodeResult) = scanResult(result.text)
                        override fun possibleResultPoints(resultPoints: List<ResultPoint>) = Unit
                    })
                }
                scanner = preview
                frame.addView(preview, FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT,
                    ViewGroup.LayoutParams.MATCH_PARENT
                ))
                // Border overlay rendered explicitly on top of the live camera video
                frame.addView(View(this).apply {
                    background = rounded(Color.TRANSPARENT, 20, gold, strokeWidthDp = 3)
                    isClickable = false
                    isFocusable = false
                }, FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT,
                    ViewGroup.LayoutParams.MATCH_PARENT
                ))
                card.addView(frame, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))
                space(card, 16)
                card.addView(action("Torna", primary = false) { showHome() }, fullWidth())
            }
            State.WAITING -> {
                space(column, 10)
                val card = surfaceCard(column)
                badge(card, "02  ·  TOT A PUNT")
                flexSpace(card, 16)
                card.addView(ImageView(this).apply {
                    setImageResource(R.drawable.flip_phone)
                    contentDescription = null
                }, LinearLayout.LayoutParams(dp(156), dp(156)))
                space(card, 22)
                card.addView(label("Gira el mòbil", 30f, cream, fontExtraBold))
                space(card, 10)
                card.addView(label(
                    "Posa'l amb la pantalla cap avall i mantén-lo així fins que comenci la música.",
                    15f, muted, fontRegular
                ))
                notice(card, message)
                flexSpace(card, 20)
                card.addView(action("Torna a començar", primary = false) { showHome() }, fullWidth())
            }
            State.LOADING, State.PLAYING -> {
                space(column, 10)
                val card = surfaceCard(column)
                val playing = state == State.PLAYING
                badge(
                    card,
                    if (playing) "03  ·  A SONAR" else "03  ·  PREPARANT",
                    textColor = if (playing) tealText else gold,
                    bgColor = if (playing) tealBg else goldBg
                )
                flexSpace(card, 12)
                card.addView(label(if (playing) "Que soni!" else "Ja gairebé!", 29f, cream, fontExtraBold))
                space(card, 8)
                card.addView(label(
                    if (playing) "Ja pots tornar a girar el mòbil." else "Mantén el mòbil cap per avall.",
                    15f, muted, fontRegular
                ))
                space(card, 20)
                web?.let {
                    val webFrame = FrameLayout(this).apply {
                        background = rounded(this@MainActivity.background, 16, surfaceBorder)
                        clipToOutline = true
                    }
                    webFrame.addView(it, FrameLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, dp(270)))
                    card.addView(webFrame, fullWidth())
                }
                flexSpace(card, 16)
                card.addView(action("Torna a començar", primary = false) { showHome() }, fullWidth())
            }
            State.FINISHED -> {
                flexSpace(column, 24)
                val container = LinearLayout(this).apply {
                    orientation = LinearLayout.VERTICAL
                    gravity = Gravity.CENTER_HORIZONTAL
                }
                badge(container, "CANÇÓ ACABADA")
                space(container, 24)
                container.addView(ImageView(this).apply {
                    setImageResource(R.drawable.vinyl_disc)
                    contentDescription = null
                }, LinearLayout.LayoutParams(dp(136), dp(136)))
                space(container, 22)
                container.addView(label("Una altra ronda?", 30f, cream, fontExtraBold))
                space(container, 8)
                container.addView(label("Col·loca la targeta i prepara la següent.", 15f, muted, fontRegular))
                column.addView(container, LinearLayout.LayoutParams(contentWidth, ViewGroup.LayoutParams.WRAP_CONTENT))
                flexSpace(column, 32)
                val buttons = LinearLayout(this).apply {
                    orientation = LinearLayout.VERTICAL
                }
                buttons.addView(
                    action("Escaneja targeta", primary = true, iconRes = R.drawable.ic_qr_scan) { startScan() },
                    fullWidth()
                )
                space(buttons, 10)
                buttons.addView(action("Torna a l'inici", primary = false) { showHome() }, fullWidth())
                column.addView(buttons, LinearLayout.LayoutParams(contentWidth, ViewGroup.LayoutParams.WRAP_CONTENT))
            }
        }
    }

    private fun surfaceCard(parent: LinearLayout): LinearLayout {
        val card = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER_HORIZONTAL
            setPadding(dp(18), dp(20), dp(18), dp(18))
            background = rounded(surface, 26, surfaceBorder)
        }
        parent.addView(card, LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f))
        return card
    }

    private fun tapLogo() {
        if (state != State.HOME) return
        logoTaps++
        if (logoTaps == 7) {
            logoTaps = 0
            developerMode = !developerMode
            render()
        }
    }

    private fun badge(parent: LinearLayout, text: String, textColor: Int = gold, bgColor: Int = goldBg) {
        parent.addView(label(text, 11f, textColor, fontBold).apply {
            letterSpacing = 0.13f
            setPadding(dp(14), dp(7), dp(14), dp(7))
            background = rounded(bgColor, 50)
        })
    }

    private fun notice(parent: LinearLayout, text: String?) {
        if (text == null) return
        space(parent, 18)
        parent.addView(label(text, 14f, cream, fontMedium).apply {
            setPadding(dp(16), dp(12), dp(16), dp(12))
            background = rounded(noticeBg, 14, noticeBorder)
        }, fullWidth())
    }

    private fun devPanel(parent: LinearLayout, text: String) {
        space(parent, 16)
        parent.addView(label(text, 13f, muted, fontRegular).apply {
            setPadding(dp(16), dp(12), dp(16), dp(12))
            background = rounded(surface, 14, surfaceBorder)
        }, fullWidth())
    }

    private fun label(text: String, size: Float, color: Int, font: Typeface = fontRegular) = TextView(this).apply {
        this.text = text
        textSize = size
        setTextColor(color)
        gravity = Gravity.CENTER
        typeface = font
    }

    private fun action(
        text: String,
        primary: Boolean,
        iconRes: Int? = null,
        enabled: Boolean = true,
        click: () -> Unit
    ): View {
        val pill = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER
            setPadding(dp(20), dp(15), dp(20), dp(15))
            minimumHeight = dp(56)
            background = if (primary) {
                rounded(terracotta, 28)
            } else {
                rounded(secondaryButton, 28, surfaceBorder)
            }
            isClickable = enabled
            isFocusable = enabled
            isEnabled = enabled
            alpha = if (enabled) 1f else 0.45f
            if (enabled) setOnClickListener { click() }
        }
        if (iconRes != null) {
            pill.addView(ImageView(this).apply {
                setImageResource(iconRes)
                contentDescription = null
            }, LinearLayout.LayoutParams(dp(20), dp(20)).apply {
                marginEnd = dp(10)
            })
        }
        pill.addView(TextView(this).apply {
            this.text = text
            textSize = 16f
            setTextColor(cream)
            typeface = fontBold
            gravity = Gravity.CENTER
        })
        return pill
    }

    private fun rounded(color: Int, radius: Int, stroke: Int? = null, strokeWidthDp: Int = 1) = GradientDrawable().apply {
        setColor(color)
        cornerRadius = dp(radius).toFloat()
        if (stroke != null) setStroke(dp(strokeWidthDp), stroke)
    }

    private fun fullWidth() = LinearLayout.LayoutParams(ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT)
    private fun space(parent: LinearLayout, height: Int) {
        parent.addView(View(this), LinearLayout.LayoutParams(1, dp(height)))
    }
    private fun flexSpace(parent: LinearLayout, minHeightDp: Int) {
        parent.addView(View(this), LinearLayout.LayoutParams(1, dp(minHeightDp), 1f))
    }
    private fun dp(value: Int) = (value * resources.displayMetrics.density + 0.5f).toInt()

    private fun showHome(text: String? = null) {
        scanner?.pause()
        scanner = null
        resetPlayer()
        message = text
        render()
    }

    private fun closeWeb() {
        generation++
        web?.let {
            it.stopLoading()
            it.loadUrl("about:blank")
            (it.parent as? ViewGroup)?.removeView(it)
            it.destroy()
        }
        web = null
    }

    private fun resetPlayer() {
        closeWeb()
        state = State.HOME
        song = null
        downSince = 0
        upSince = 0
        faceDown = false
    }

    @Deprecated("Retained for Android versions before predictive back")
    override fun onBackPressed() {
        if (state == State.HOME) super.onBackPressed() else showHome()
    }
}
