package cat.hipstercat

import java.security.MessageDigest
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.hypot
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt
import kotlin.math.sin
import kotlin.math.sqrt

/**
 * Pure-Kotlin detector and Reed-Solomon RS(24,8) decoder for the Temacles
 * Gold-Center Vinyl Circular Code ("annular4"). Zero Android UI dependencies.
 */
object RingCodeDecoder {
    data class DecodeResult(
        val tokenHex: String,
        val correctedSymbols: Int,
        val erasuresUsed: Int,
        val rotationDeg: Double,
        val syncSnr: Double
    )

    private data class RingSpec(val radius: Double, val slots: Int, val strokeWidth: Double)

    private data class Conic(
        val a: Double, val b: Double, val c: Double,
        val d: Double, val e: Double, val f: Double
    ) {
        fun eval(x: Double, y: Double): Double = a * x * x + b * x * y + c * y * y + d * x + e * y + f
        fun gradNorm(x: Double, y: Double): Double {
            val gx = 2.0 * a * x + b * y + d
            val gy = b * x + 2.0 * c * y + e
            return max(1e-6, hypot(gx, gy))
        }
        fun toMatrix(): Array<DoubleArray> = arrayOf(
            doubleArrayOf(a, b * 0.5, d * 0.5),
            doubleArrayOf(b * 0.5, c, e * 0.5),
            doubleArrayOf(d * 0.5, e * 0.5, f)
        )
    }

    private data class Candidate(
        val score: Double,
        val cx: Double,
        val cy: Double,
        val m00: Double,
        val m01: Double,
        val m11: Double,
        val meanRadius: Double
    )

    // Protocol & geometry constants matching manager/ringcode.py exactly
    const val PROTOCOL_VERSION = 2
    private const val PRIM_POLY = 0x11D
    const val MSG_BYTES = 8
    const val PARITY_BYTES = 16
    const val TOTAL_RS_BYTES = MSG_BYTES + PARITY_BYTES
    private const val WHITEN_DOMAIN = "TemaclesRing:annular4:v2"

    private const val SPINDLE_R = 0.088
    private const val GOLD_LABEL_R = 0.388
    private const val GOLD_SAMPLE_R = 0.240
    private const val OUTER_RING_INNER_R = 0.925
    private const val OUTER_RING_OUTER_R = 1.000
    private const val OUTER_RING_MID_R = 0.5 * (OUTER_RING_INNER_R + OUTER_RING_OUTER_R) // 0.9625

    private val SYNC_RING = RingSpec(0.485, 43, 0.058)
    private val DATA_RINGS = arrayOf(
        RingSpec(0.600, 56, 0.060),
        RingSpec(0.715, 64, 0.060),
        RingSpec(0.830, 72, 0.060)
    )
    private val ALL_RINGS = arrayOf(SYNC_RING, DATA_RINGS[0], DATA_RINGS[1], DATA_RINGS[2])
    private val QUIET_RADII = doubleArrayOf(0.422, 0.5425, 0.6575, 0.7725, 0.8925)

    private val GF_EXP = IntArray(512)
    private val GF_LOG = IntArray(256)
    val LEGENDRE_43 = IntArray(43)
    private val LEGENDRE_43_PM = FloatArray(43)
    private val WHITEN_MASK: ByteArray
    private val TEMPLATE_360 = FloatArray(360)
    private val COS_360 = DoubleArray(360)
    private val SIN_360 = DoubleArray(360)
    private val SUB_OFFSETS = doubleArrayOf(0.24, 0.37, 0.50, 0.63, 0.76)
    private val ERASURE_SCHEDULE = intArrayOf(0, 4, 6, 8, 10, 12, 14)
    private val FINE_PHASE_OFFSETS = doubleArrayOf(0.0, -0.45, 0.45, -0.95, 0.95)

    init {
        var x = 1
        for (i in 0 until 255) {
            GF_EXP[i] = x
            GF_LOG[x] = i
            x = x shl 1
            if ((x and 0x100) != 0) x = x xor PRIM_POLY
        }
        for (i in 255 until 512) GF_EXP[i] = GF_EXP[i - 255]

        val qr = BooleanArray(43)
        for (i in 1 until 43) qr[(i * i) % 43] = true
        for (i in 0 until 43) {
            LEGENDRE_43[i] = if (qr[i]) 1 else 0
            LEGENDRE_43_PM[i] = if (qr[i]) 1f else -1f
        }

        val md = MessageDigest.getInstance("SHA-256")
        WHITEN_MASK = md.digest("$WHITEN_DOMAIN:0".toByteArray(Charsets.US_ASCII)).copyOf(TOTAL_RS_BYTES)

        for (a in 0 until 360) {
            val rad = a * (2.0 * PI / 360.0)
            COS_360[a] = cos(rad)
            SIN_360[a] = sin(rad)
            val slot = (a * 43) / 360
            TEMPLATE_360[a] = LEGENDRE_43_PM[slot % 43]
        }
    }

    // --- GF(2^8) & Reed-Solomon RS(24,8) ---

    private fun gfMul(a: Int, b: Int): Int {
        if (a == 0 || b == 0) return 0
        return GF_EXP[GF_LOG[a] + GF_LOG[b]]
    }

    private fun gfDiv(a: Int, b: Int): Int {
        require(b != 0) { "GF(256) division by zero" }
        if (a == 0) return 0
        return GF_EXP[(GF_LOG[a] - GF_LOG[b] + 255) % 255]
    }

    private fun gfInv(a: Int): Int {
        require(a != 0) { "GF(256) inverse of zero" }
        return GF_EXP[255 - GF_LOG[a]]
    }

    private fun gfPow(a: Int, power: Int): Int = GF_EXP[(GF_LOG[a] * power) % 255]

    private fun polyScale(p: IntArray, s: Int): IntArray = IntArray(p.size) { gfMul(p[it], s) }

    private fun polyAdd(p: IntArray, q: IntArray): IntArray {
        val len = max(p.size, q.size)
        val out = IntArray(len)
        for (i in p.indices) out[i + len - p.size] = out[i + len - p.size] xor p[i]
        for (i in q.indices) out[i + len - q.size] = out[i + len - q.size] xor q[i]
        return out
    }

    private fun polyMul(p: IntArray, q: IntArray): IntArray {
        val out = IntArray(p.size + q.size - 1)
        for (j in q.indices) {
            val cq = q[j]
            if (cq != 0) {
                val lq = GF_LOG[cq]
                for (i in p.indices) {
                    val cp = p[i]
                    if (cp != 0) out[i + j] = out[i + j] xor GF_EXP[GF_LOG[cp] + lq]
                }
            }
        }
        return out
    }

    private fun polyEval(p: IntArray, x: Int): Int {
        var y = p[0]
        for (i in 1 until p.size) y = gfMul(y, x) xor p[i]
        return y
    }

    private fun polyMod(dividend: IntArray, divisor: IntArray): IntArray {
        val out = dividend.copyOf()
        val norm = divisor[0]
        for (i in 0 until dividend.size - (divisor.size - 1)) {
            out[i] = gfDiv(out[i], norm)
            val coef = out[i]
            if (coef != 0) {
                for (j in 1 until divisor.size) {
                    if (divisor[j] != 0) out[i + j] = out[i + j] xor gfMul(divisor[j], coef)
                }
            }
        }
        val sep = dividend.size - (divisor.size - 1)
        return out.copyOfRange(sep, out.size)
    }

    private fun calcSyndromes(msg: IntArray, nsym: Int): IntArray {
        val synd = IntArray(nsym + 1)
        for (i in 0 until nsym) synd[i + 1] = polyEval(msg, GF_EXP[i])
        return synd
    }

    internal fun rsDecode(codeword: IntArray, nsym: Int = PARITY_BYTES, erasePos: IntArray = IntArray(0)): Pair<IntArray, Int>? {
        val uniqueErase = erasePos.distinct().toIntArray()
        if (uniqueErase.size > nsym) return null

        val synd = calcSyndromes(codeword, nsym)
        if (synd.all { it == 0 }) {
            return codeword.copyOfRange(0, codeword.size - nsym) to 0
        }

        val nmess = codeword.size
        // Forney syndromes
        val fsynd = synd.copyOfRange(1, synd.size)
        for (pos in uniqueErase) {
            val x = GF_EXP[nmess - 1 - pos]
            for (j in 0 until fsynd.size - 1) {
                fsynd[j] = gfMul(fsynd[j], x) xor fsynd[j + 1]
            }
        }

        // Berlekamp-Massey error locator
        var errLoc = intArrayOf(1)
        var oldLoc = intArrayOf(1)
        val syndShift = if (fsynd.size > nsym) fsynd.size - nsym else 0
        for (i in 0 until nsym - uniqueErase.size) {
            val k = i + syndShift
            var delta = fsynd[k]
            for (j in 1 until errLoc.size) {
                delta = delta xor gfMul(errLoc[errLoc.size - 1 - j], fsynd[k - j])
            }
            oldLoc = oldLoc + 0
            if (delta != 0) {
                if (oldLoc.size > errLoc.size) {
                    val newLoc = polyScale(oldLoc, delta)
                    oldLoc = polyScale(errLoc, gfInv(delta))
                    errLoc = newLoc
                }
                errLoc = polyAdd(errLoc, polyScale(oldLoc, delta))
            }
        }
        var leadZeros = 0
        while (leadZeros < errLoc.size && errLoc[leadZeros] == 0) leadZeros++
        errLoc = errLoc.copyOfRange(leadZeros, errLoc.size)
        val errs = errLoc.size - 1
        if (errs < 0 || (errs - uniqueErase.size) * 2 + uniqueErase.size > nsym) return null

        // Chien root search
        val errLocRev = errLoc.reversedArray()
        val foundErrPos = mutableListOf<Int>()
        for (i in 0 until nmess) {
            if (polyEval(errLocRev, GF_EXP[i]) == 0) foundErrPos.add(nmess - 1 - i)
        }
        if (foundErrPos.size != errs) return null

        val allPos = mutableListOf<Int>()
        allPos.addAll(uniqueErase.toList())
        for (p in foundErrPos) if (p !in allPos) allPos.add(p)

        // Forney errata correction
        val coefPos = IntArray(allPos.size) { nmess - 1 - allPos[it] }
        var eLoc = intArrayOf(1)
        for (cp in coefPos) eLoc = polyMul(eLoc, polyAdd(intArrayOf(1), intArrayOf(GF_EXP[cp], 0)))
        val divisor = IntArray(eLoc.size + 1)
        divisor[0] = 1
        val errEval = polyMod(polyMul(synd.reversedArray(), eLoc), divisor).reversedArray()

        val e = IntArray(nmess)
        for (i in coefPos.indices) {
            val xi = GF_EXP[coefPos[i]]
            val xiInv = gfInv(xi)
            var prime = 1
            for (j in coefPos.indices) {
                if (j != i) prime = gfMul(prime, 1 xor gfMul(xiInv, GF_EXP[coefPos[j]]))
            }
            if (prime == 0) return null
            val y = gfMul(gfPow(xi, 1), polyEval(errEval.reversedArray(), xiInv))
            e[allPos[i]] = gfDiv(y, prime)
        }

        val corrected = IntArray(nmess) { codeword[it] xor e[it] }
        if (calcSyndromes(corrected, nsym).any { it != 0 }) return null
        val diff = codeword.indices.count { codeword[it] != corrected[it] }
        return corrected.copyOfRange(0, nmess - nsym) to diff
    }

    internal fun crc16Ccitt(data: ByteArray, length: Int = data.size): Int {
        var crc = 0xFFFF
        for (idx in 0 until length) {
            crc = crc xor ((data[idx].toInt() and 0xFF) shl 8)
            for (bit in 0 until 8) {
                crc = if ((crc and 0x8000) != 0) ((crc shl 1) xor 0x1021) and 0xFFFF
                else (crc shl 1) and 0xFFFF
            }
        }
        return crc
    }

    internal fun decodeRingBits(
        dataRingBits: Array<IntArray>,
        symbolConfidences: DoubleArray? = null,
        validPrefixes: Set<String>? = null
    ): Pair<String, Pair<Int, Int>>? {
        if (dataRingBits.size != DATA_RINGS.size) return null
        val physicalBytes = IntArray(TOTAL_RS_BYTES)
        var byteIdx = 0
        for (rIdx in DATA_RINGS.indices) {
            val bits = dataRingBits[rIdx]
            if (bits.size != DATA_RINGS[rIdx].slots) return null
            var off = 0
            while (off < bits.size) {
                var v = 0
                for (b in 0 until 8) v = (v shl 1) or (if (bits[off + b] != 0) 1 else 0)
                physicalBytes[byteIdx++] = v
                off += 8
            }
        }

        val cw = IntArray(TOTAL_RS_BYTES) { cwIdx ->
            val physIdx = (cwIdx * 7) % TOTAL_RS_BYTES
            physicalBytes[physIdx] xor (WHITEN_MASK[cwIdx].toInt() and 0xFF)
        }

        val cwConf = if (symbolConfidences != null && symbolConfidences.size == TOTAL_RS_BYTES) {
            DoubleArray(TOTAL_RS_BYTES) { cwIdx -> symbolConfidences[(cwIdx * 7) % TOTAL_RS_BYTES] }
        } else null
        val ranked = cwConf?.let { c -> (0 until TOTAL_RS_BYTES).sortedBy { c[it] }.toIntArray() }

        for (nErase in ERASURE_SCHEDULE) {
            if (nErase > 0 && ranked == null) continue
            val eraseArr = if (nErase > 0 && ranked != null) ranked.copyOfRange(0, nErase) else IntArray(0)
            val decoded = rsDecode(cw, PARITY_BYTES, eraseArr) ?: continue
            val (payload, corrected) = decoded
            val body = ByteArray(6) { payload[it].toByte() }
            val expectedCrc = ((payload[6] and 0xFF) shl 8) or (payload[7] and 0xFF)
            if (crc16Ccitt(body) != expectedCrc) continue
            var val48 = 0L
            for (i in 0 until 6) val48 = (val48 shl 8) or (payload[i].toLong() and 0xFFL)
            val version = ((val48 ushr 44) and 0xFL).toInt()
            if (version != PROTOCOL_VERSION) continue
            val prefixHex = "%011x".format(val48 and ((1L shl 44) - 1L))
            if (validPrefixes != null && nErase > 0 && prefixHex !in validPrefixes) continue
            return prefixHex to (corrected to nErase)
        }
        return null
    }

    // --- Public Vision Entry Point ---

    fun decode(gray: ByteArray, width: Int, height: Int, validPrefixes: Set<String>? = null): DecodeResult? {
        if (width < 48 || height < 48 || gray.size < width * height) return null
        val candidates = discoverGoldDiscCandidates(gray, width, height)
        for (cand in candidates) {
            val refined = refineCenterAndOuterRing(gray, width, height, cand) ?: continue
            val (centerX, centerY, outerConic) = refined
            val hMat = computeProjectiveHomography(outerConic, centerX, centerY, OUTER_RING_MID_R) ?: continue
            val res = demodulateWithHomography(gray, width, height, hMat, validPrefixes)
            if (res != null) return res
        }
        return null
    }

    private fun bilinearSample(gray: ByteArray, width: Int, height: Int, x: Double, y: Double): Double {
        val x0 = floor(x).toInt()
        val y0 = floor(y).toInt()
        val dx = x - x0
        val dy = y - y0
        val x0c = x0.coerceIn(0, width - 1)
        val x1c = (x0 + 1).coerceIn(0, width - 1)
        val y0c = y0.coerceIn(0, height - 1)
        val y1c = (y0 + 1).coerceIn(0, height - 1)
        val i00 = gray[y0c * width + x0c].toInt() and 0xFF
        val i10 = gray[y0c * width + x1c].toInt() and 0xFF
        val i01 = gray[y1c * width + x0c].toInt() and 0xFF
        val i11 = gray[y1c * width + x1c].toInt() and 0xFF
        val top = i00 + dx * (i10 - i00)
        val bot = i01 + dx * (i11 - i01)
        return top + dy * (bot - top)
    }

    private fun discoverGoldDiscCandidates(gray: ByteArray, width: Int, height: Int): List<Candidate> {
        val maxDim = max(width, height)
        val workScale = if (maxDim > 480) 480.0 / maxDim else 1.0
        val sw = max(32, (width * workScale).roundToInt())
        val sh = max(32, (height * workScale).roundToInt())
        val invSx = width.toDouble() / sw
        val invSy = height.toDouble() / sh

        val small = if (workScale < 1.0) {
            IntArray(sw * sh) { idx ->
                val sy = idx / sw
                val sx = idx % sw
                val x0 = (sx * width) / sw
                val x1 = max(x0 + 1, ((sx + 1) * width) / sw)
                val y0 = (sy * height) / sh
                val y1 = max(y0 + 1, ((sy + 1) * height) / sh)
                var sum = 0
                var cnt = 0
                for (yy in y0 until min(height, y1)) {
                    val row = yy * width
                    for (xx in x0 until min(width, x1)) {
                        sum += gray[row + xx].toInt() and 0xFF
                        cnt++
                    }
                }
                sum / cnt
            }
        } else {
            IntArray(sw * sh) { gray[it].toInt() and 0xFF }
        }

        // Integral image for fast Bradley-Roth adaptive threshold (bright gold disc over dark vinyl)
        val iw = sw + 1
        val integral = LongArray(iw * (sh + 1))
        for (y in 0 until sh) {
            var rowSum = 0L
            val srcRow = y * sw
            val dstRow = (y + 1) * iw
            val prevRow = y * iw
            for (x in 0 until sw) {
                rowSum += small[srcRow + x]
                integral[dstRow + x + 1] = integral[prevRow + x + 1] + rowSum
            }
        }

        val halfWin = max(14, min(sw, sh) / 11)
        val binary = BooleanArray(sw * sh)
        for (y in 0 until sh) {
            val y0 = max(0, y - halfWin)
            val y1 = min(sh - 1, y + halfWin)
            val r0 = y0 * iw
            val r1 = (y1 + 1) * iw
            for (x in 0 until sw) {
                val x0 = max(0, x - halfWin)
                val x1 = min(sw - 1, x + halfWin)
                val count = (x1 - x0 + 1) * (y1 - y0 + 1)
                val sum = integral[r1 + x1 + 1] - integral[r1 + x0] - integral[r0 + x1 + 1] + integral[r0 + x0]
                val mean = sum.toDouble() / count
                binary[y * sw + x] = small[y * sw + x] > mean + 10.0
            }
        }

        val visited = BooleanArray(sw * sh)
        val queue = IntArray(sw * sh)
        val raw = mutableListOf<Candidate>()
        val minArea = 64
        val maxArea = (0.35 * sw * sh).toInt()

        for (start in binary.indices) {
            if (!binary[start] || visited[start]) continue
            var head = 0
            var tail = 0
            queue[tail++] = start
            visited[start] = true

            var sumX = 0.0
            var sumY = 0.0
            var sumXX = 0.0
            var sumYY = 0.0
            var sumXY = 0.0
            var touchBorder = false

            while (head < tail) {
                val p = queue[head++]
                val py = p / sw
                val px = p % sw
                if (px == 0 || py == 0 || px == sw - 1 || py == sh - 1) touchBorder = true
                sumX += px
                sumY += py
                sumXX += px.toDouble() * px
                sumYY += py.toDouble() * py
                sumXY += px.toDouble() * py

                if (px > 0) { val n = p - 1; if (binary[n] && !visited[n]) { visited[n] = true; queue[tail++] = n } }
                if (px < sw - 1) { val n = p + 1; if (binary[n] && !visited[n]) { visited[n] = true; queue[tail++] = n } }
                if (py > 0) { val n = p - sw; if (binary[n] && !visited[n]) { visited[n] = true; queue[tail++] = n } }
                if (py < sh - 1) { val n = p + sw; if (binary[n] && !visited[n]) { visited[n] = true; queue[tail++] = n } }
            }

            if (touchBorder || tail < minArea || tail > maxArea) continue
            val area = tail.toDouble()
            val mx = sumX / area
            val my = sumY / area
            // Note: the gold disc contains the small dark spindle hole (area ~ (0.088/0.388)^2 = 5.1% of disc).
            // Compensate slightly in covariance estimate (uniform annulus factor 1/(1 - 0.05) ~ 1.05).
            val holeAreaEst = 0.051 * area
            val effArea = area + holeAreaEst
            val mu20 = ((sumXX - area * mx * mx) / effArea).coerceAtLeast(1e-3)
            val mu02 = ((sumYY - area * my * my) / effArea).coerceAtLeast(1e-3)
            val mu11 = (sumXY - area * mx * my) / effArea

            val trace = mu20 + mu02
            val detCov = mu20 * mu02 - mu11 * mu11
            if (detCov <= 1e-4) continue
            val disc = sqrt(max(0.0, (mu20 - mu02) * (mu20 - mu02) + 4.0 * mu11 * mu11))
            val l1 = 0.5 * (trace + disc)
            val l2 = 0.5 * (trace - disc)
            if (l2 <= 1e-3) continue
            val a = 2.0 * sqrt(l1)
            val b = 2.0 * sqrt(l2)
            if (b < 6.0 || b / a < 0.28) continue
            val ellArea = PI * a * b
            val fillRatio = area / ellArea
            if (fillRatio < 0.65 || fillRatio > 1.25) continue

            // Scale center & covariance matrix back to full-res image coordinates
            val cxFull = (mx + 0.5) * invSx
            val cyFull = (my + 0.5) * invSy
            val c00 = 4.0 * mu20 * invSx * invSx
            val c01 = 4.0 * mu11 * invSx * invSy
            val c11 = 4.0 * mu02 * invSy * invSy
            val detC = c00 * c11 - c01 * c01
            if (detC <= 1e-6) continue
            // M = C^-1 satisfies d^T M d = 1 on the gold disc outer boundary
            val m00 = c11 / detC
            val m01 = -c01 / detC
            val m11 = c00 / detC
            val meanR = 0.5 * (a * invSx + b * invSy)

            // Verify bright gold ring surrounded by darker quiet gap and darker center spindle hole
            val midGoldVals = DoubleArray(8)
            val quietOutVals = DoubleArray(16)
            var okBounds = true
            for (k in 0 until 8) {
                val ang = k * (2.0 * PI / 8.0)
                val dx = cos(ang)
                val dy = sin(ang)
                val rDir = 1.0 / sqrt(max(1e-9, m00 * dx * dx + 2.0 * m01 * dx * dy + m11 * dy * dy))
                val gx = cxFull + dx * (0.58 * rDir)
                val gy = cyFull + dy * (0.58 * rDir)
                if (gx < 1 || gx >= width - 1 || gy < 1 || gy >= height - 1) { okBounds = false; break }
                midGoldVals[k] = bilinearSample(gray, width, height, gx, gy)
            }
            if (!okBounds) continue
            for (k in 0 until 16) {
                val ang = k * (2.0 * PI / 16.0)
                val dx = cos(ang)
                val dy = sin(ang)
                val rDir = 1.0 / sqrt(max(1e-9, m00 * dx * dx + 2.0 * m01 * dx * dy + m11 * dy * dy))
                val qx = cxFull + dx * (1.11 * rDir)
                val qy = cyFull + dy * (1.11 * rDir)
                if (qx < 1 || qx >= width - 1 || qy < 1 || qy >= height - 1) { okBounds = false; break }
                quietOutVals[k] = bilinearSample(gray, width, height, qx, qy)
            }
            if (!okBounds) continue

            val goldMed = median(midGoldVals)
            val quietMed = median(quietOutVals)
            val centerVal = bilinearSample(gray, width, height, cxFull, cyFull)
            val outerContrast = goldMed - quietMed
            val spindleContrast = goldMed - centerVal
            if (outerContrast < 12.0 || spindleContrast < 8.0) continue

            val score = (outerContrast * 0.6 + spindleContrast * 0.8) * (1.0 - abs(fillRatio - 0.94))
            raw.add(Candidate(score, cxFull, cyFull, m00, m01, m11, meanR))
        }

        raw.sortByDescending { it.score }
        val dedup = mutableListOf<Candidate>()
        for (c in raw) {
            val dup = dedup.any { hypot(c.cx - it.cx, c.cy - it.cy) < 0.5 * max(c.meanRadius, it.meanRadius) }
            if (!dup) dedup.add(c)
            if (dedup.size >= 6) break
        }
        return dedup
    }

    private fun refineCenterAndOuterRing(
        gray: ByteArray,
        width: Int,
        height: Int,
        cand: Candidate
    ): Triple<Double, Double, Conic>? {
        var cx = cand.cx
        var cy = cand.cy
        var m00 = cand.m00
        var m01 = cand.m01
        var m11 = cand.m11

        // 1. Refine gold disc outer edge (36 rays, falling bright->dark edge) to get crisp radius & center fallback
        val nGoldRays = 36
        val goldPtsX = mutableListOf<Double>()
        val goldPtsY = mutableListOf<Double>()
        val gSteps = 25
        val gMin = 0.72
        val gMax = 1.28
        val gStep = (gMax - gMin) / (gSteps - 1)
        val gProf = DoubleArray(gSteps)
        val gGrad = DoubleArray(gSteps - 2)

        for (k in 0 until nGoldRays) {
            val ang = k * (2.0 * PI / nGoldRays)
            val dx = cos(ang)
            val dy = sin(ang)
            val rDir = 1.0 / sqrt(max(1e-9, m00 * dx * dx + 2.0 * m01 * dx * dy + m11 * dy * dy))
            var valid = true
            for (s in 0 until gSteps) {
                val r = rDir * (gMin + s * gStep)
                val px = cx + dx * r
                val py = cy + dy * r
                if (px < 1 || px >= width - 1 || py < 1 || py >= height - 1) { valid = false; break }
                gProf[s] = bilinearSample(gray, width, height, px, py)
            }
            if (!valid) continue
            var bestI = 0
            var bestG = -1e9
            for (s in 0 until gSteps - 2) {
                // Falling edge (bright gold -> dark quiet gap): prof[s] - prof[s+2] > 0
                val g = gProf[s] - gProf[s + 2]
                gGrad[s] = g
                if (g > bestG) { bestG = g; bestI = s }
            }
            if (bestG < 6.0) continue
            val delta = parabolicDelta(gGrad, bestI)
            val rSub = rDir * (gMin + (bestI + 1 + delta) * gStep)
            goldPtsX.add(cx + dx * rSub)
            goldPtsY.add(cy + dy * rSub)
        }
        val goldConic = if (goldPtsX.size >= 18) {
            fitConicIrls(goldPtsX.toDoubleArray(), goldPtsY.toDoubleArray(), null, 3)
        } else null
        if (goldConic != null) {
            val gCenter = conicCenter(goldConic)
            if (gCenter != null) {
                val (gcx, gcy) = gCenter
                val valC = -goldConic.eval(gcx, gcy)
                if (valC > 1e-6) {
                    cx = gcx
                    cy = gcy
                    m00 = goldConic.a / valC
                    m01 = (goldConic.b * 0.5) / valC
                    m11 = goldConic.c / valC
                }
            }
        }

        // 2. Refine true projected center p_c using the small dark spindle hole (r = 0.088/0.388 = 0.227)
        val nSpRays = 36
        val spPtsX = mutableListOf<Double>()
        val spPtsY = mutableListOf<Double>()
        val spSteps = 21
        val spMin = 0.07
        val spMax = 0.43
        val spStep = (spMax - spMin) / (spSteps - 1)
        val spProf = DoubleArray(spSteps)
        val spGrad = DoubleArray(spSteps - 2)
        if (cand.meanRadius >= 14.0) {
            for (k in 0 until nSpRays) {
                val ang = k * (2.0 * PI / nSpRays)
                val dx = cos(ang)
                val dy = sin(ang)
                val rDir = 1.0 / sqrt(max(1e-9, m00 * dx * dx + 2.0 * m01 * dx * dy + m11 * dy * dy))
                for (s in 0 until spSteps) {
                    val r = rDir * (spMin + s * spStep)
                    spProf[s] = bilinearSample(gray, width, height, cx + dx * r, cy + dy * r)
                }
                var bestI = 0
                var bestG = -1e9
                for (s in 0 until spSteps - 2) {
                    // Rising edge (dark spindle -> bright gold): prof[s+2] - prof[s] > 0
                    val g = spProf[s + 2] - spProf[s]
                    spGrad[s] = g
                    if (g > bestG) { bestG = g; bestI = s }
                }
                if (bestG < 8.0) continue
                val delta = parabolicDelta(spGrad, bestI)
                val rSub = rDir * (spMin + (bestI + 1 + delta) * spStep)
                spPtsX.add(cx + dx * rSub)
                spPtsY.add(cy + dy * rSub)
            }
            if (spPtsX.size >= 16) {
                val spConic = fitConicIrls(spPtsX.toDoubleArray(), spPtsY.toDoubleArray(), null, 3)
                if (spConic != null) {
                    conicCenter(spConic)?.let { (scx, scy) ->
                        val rMean = cand.meanRadius
                        if (hypot(scx - cx, scy - cy) < 0.25 * rMean) {
                            cx = scx
                            cy = scy
                        }
                    }
                }
            }
        }

        // 3. 72-ray guided top-hat matched filter for Outer Cream Finder Ring (r = 0.9625)
        val expectedMult = OUTER_RING_MID_R / GOLD_LABEL_R // 2.48067
        val halfWMult = (0.5 * (OUTER_RING_OUTER_R - OUTER_RING_INNER_R)) / GOLD_LABEL_R // 0.09665
        val nSteps = 75
        val mMin = 0.76 * expectedMult
        val mMax = 1.26 * expectedMult
        val dm = (mMax - mMin) / (nSteps - 1)
        val hwBins = max(1, (halfWMult / dm).roundToInt())
        val flankBins = max(2, (2.1 * halfWMult / dm).roundToInt())
        val outLen = nSteps - 2 * flankBins
        if (outLen < 6) return null

        val outPtsX = mutableListOf<Double>()
        val outPtsY = mutableListOf<Double>()
        val outWeights = mutableListOf<Double>()
        val rawSig = DoubleArray(nSteps)
        val smoothSig = DoubleArray(nSteps)
        val tophat = DoubleArray(outLen)
        val prior = DoubleArray(outLen) { idx ->
            val m = mMin + (idx + flankBins) * dm
            val z = (m - expectedMult) / (0.14 * expectedMult)
            exp(-0.5 * z * z)
        }

        val nRays = 72
        for (k in 0 until nRays) {
            val ang = k * (2.0 * PI / nRays)
            val dx = cos(ang)
            val dy = sin(ang)
            val rDir = 1.0 / sqrt(max(1e-9, m00 * dx * dx + 2.0 * m01 * dx * dy + m11 * dy * dy))
            var inBounds = true
            for (s in 0 until nSteps) {
                val r = rDir * (mMin + s * dm)
                val px = cx + dx * r
                val py = cy + dy * r
                if (px < 1 || px >= width - 2 || py < 1 || py >= height - 2) { inBounds = false; break }
                rawSig[s] = bilinearSample(gray, width, height, px, py)
            }
            if (!inBounds) continue

            // Box-smooth along radius
            for (s in 0 until nSteps) {
                val a = max(0, s - hwBins)
                val b = min(nSteps - 1, s + hwBins)
                var sum = 0.0
                for (j in a..b) sum += rawSig[j]
                smoothSig[s] = sum / (b - a + 1)
            }

            var bestIdx = 0
            var bestScore = -1e9
            for (i in 0 until outLen) {
                val inner = smoothSig[i]
                val mid = smoothSig[i + flankBins]
                val outer = smoothSig[i + 2 * flankBins]
                val th = mid - (0.62 * inner + 0.38 * outer)
                tophat[i] = th
                val sc = th * prior[i]
                if (sc > bestScore) { bestScore = sc; bestIdx = i }
            }
            val peakVal = tophat[bestIdx]
            if (peakVal < 7.0) continue
            val delta = parabolicDelta(tophat, bestIdx)
            val mSub = mMin + (bestIdx + flankBins + delta) * dm
            val rPx = rDir * mSub
            outPtsX.add(cx + dx * rPx)
            outPtsY.add(cy + dy * rPx)
            outWeights.add(peakVal)
        }

        if (outPtsX.size < 22) return null
        val outerConic = fitConicIrls(
            outPtsX.toDoubleArray(),
            outPtsY.toDoubleArray(),
            outWeights.toDoubleArray(),
            5
        ) ?: return null

        // Sanity-check ellipse aspect & size
        val oc = conicCenter(outerConic) ?: return null
        if (outerConic.eval(oc.first, oc.second) >= -1e-6) return null
        if (outerConic.eval(cx, cy) >= -1e-6) return null
        return Triple(cx, cy, outerConic)
    }

    private fun parabolicDelta(arr: DoubleArray, idx: Int): Double {
        if (idx <= 0 || idx >= arr.size - 1) return 0.0
        val l = arr[idx - 1]
        val c = arr[idx]
        val r = arr[idx + 1]
        val denom = l - 2.0 * c + r
        if (abs(denom) < 1e-6) return 0.0
        return (0.5 * (l - r) / denom).coerceIn(-0.5, 0.5)
    }

    private fun conicCenter(q: Conic): Pair<Double, Double>? {
        val det = 4.0 * q.a * q.c - q.b * q.b
        if (det <= 1e-12) return null
        val cx = (q.b * q.e - 2.0 * q.c * q.d) / det
        val cy = (q.b * q.d - 2.0 * q.a * q.e) / det
        return cx to cy
    }

    /**
     * Normalized 5-parameter weighted linear least squares conic fit (a x^2 + b xy + c y^2 + d x + e y = 1)
     * with Tukey-biweight IRLS using Sampson radial distance.
     */
    private fun fitConicIrls(xs: DoubleArray, ys: DoubleArray, baseWeights: DoubleArray?, iters: Int): Conic? {
        val n = xs.size
        if (n < 12) return null
        val w = DoubleArray(n) { baseWeights?.get(it) ?: 1.0 }
        var best: Conic? = null

        for (it in 0 until iters) {
            val maxW = w.maxOrNull() ?: 0.0
            if (maxW <= 0.0) break
            val thresh = 0.15 * maxW

            // Compute weighted centroid & RMS scale of active points
            var sw = 0.0
            var mx = 0.0
            var my = 0.0
            var activeCount = 0
            for (i in 0 until n) {
                if (w[i] > thresh) {
                    sw += w[i]
                    mx += w[i] * xs[i]
                    my += w[i] * ys[i]
                    activeCount++
                }
            }
            if (activeCount < 12 || sw <= 1e-9) break
            mx /= sw
            my /= sw
            var varSum = 0.0
            for (i in 0 until n) {
                if (w[i] > thresh) {
                    val dx = xs[i] - mx
                    val dy = ys[i] - my
                    varSum += w[i] * (dx * dx + dy * dy)
                }
            }
            val scale = sqrt(varSum / sw).coerceAtLeast(1e-3)
            val invS = 1.0 / scale

            // Build normal equations A^T W A p = A^T W 1 (5x5)
            val ata = Array(5) { DoubleArray(5) }
            val atb = DoubleArray(5)
            val row = DoubleArray(5)
            for (i in 0 until n) {
                if (w[i] <= thresh) continue
                val ux = (xs[i] - mx) * invS
                val uy = (ys[i] - my) * invS
                row[0] = ux * ux
                row[1] = ux * uy
                row[2] = uy * uy
                row[3] = ux
                row[4] = uy
                val wi = w[i]
                for (r in 0 until 5) {
                    atb[r] += wi * row[r]
                    for (c in 0 until 5) ata[r][c] += wi * row[r] * row[c]
                }
            }
            val p = solveLinear5x5(ata, atb) ?: break
            val detE = 4.0 * p[0] * p[2] - p[1] * p[1]
            if (detE <= 1e-8) break

            // Un-normalize conic back to image coords and normalize so Q(center) = -1
            val aImg = p[0] * invS * invS
            val bImg = p[1] * invS * invS
            val cImg = p[2] * invS * invS
            val dImg = p[3] * invS - 2.0 * aImg * mx - bImg * my
            val eImg = p[4] * invS - 2.0 * cImg * my - bImg * mx
            val fImg = aImg * mx * mx + bImg * mx * my + cImg * my * my - p[3] * invS * mx - p[4] * invS * my - 1.0
            var cand = Conic(aImg, bImg, cImg, dImg, eImg, fImg)

            val center = conicCenter(cand) ?: break
            val cVal = cand.eval(center.first, center.second)
            if (cVal >= -1e-9) {
                cand = Conic(-aImg, -bImg, -cImg, -dImg, -eImg, -fImg)
            }
            val normVal = -cand.eval(center.first, center.second)
            if (normVal <= 1e-9) break
            cand = Conic(
                cand.a / normVal, cand.b / normVal, cand.c / normVal,
                cand.d / normVal, cand.e / normVal, cand.f / normVal
            )
            // Verify aspect ratio <= 3.6
            val tr = cand.a + cand.c
            val di = sqrt(max(0.0, (cand.a - cand.c) * (cand.a - cand.c) + cand.b * cand.b))
            val lMax = 0.5 * (tr + di)
            val lMin = 0.5 * (tr - di)
            if (lMin <= 1e-10 || sqrt(lMax / lMin) > 3.6) break
            best = cand

            if (it == iters - 1) break
            // Tukey biweight update from Sampson radial distances
            val dists = DoubleArray(n) { i -> abs(cand.eval(xs[i], ys[i])) / cand.gradNorm(xs[i], ys[i]) }
            val mad = max(0.6, 1.4826 * median(dists))
            for (i in 0 until n) {
                val u = dists[i] / (3.2 * mad)
                val tukey = if (u < 1.0) (1.0 - u * u) * (1.0 - u * u) else 0.0
                w[i] = (baseWeights?.get(i) ?: 1.0) * tukey
            }
        }
        return best
    }

    private fun solveLinear5x5(a: Array<DoubleArray>, b: DoubleArray): DoubleArray? {
        val m = Array(5) { r -> DoubleArray(6) { c -> if (c < 5) a[r][c] else b[r] } }
        for (col in 0 until 5) {
            var pivot = col
            var maxAbs = abs(m[col][col])
            for (r in col + 1 until 5) {
                val v = abs(m[r][col])
                if (v > maxAbs) { maxAbs = v; pivot = r }
            }
            if (maxAbs < 1e-12) return null
            if (pivot != col) { val tmp = m[col]; m[col] = m[pivot]; m[pivot] = tmp }
            val div = m[col][col]
            for (c in col..5) m[col][c] /= div
            for (r in 0 until 5) {
                if (r == col) continue
                val f = m[r][col]
                for (c in col..5) m[r][c] -= f * m[col][c]
            }
        }
        return DoubleArray(5) { m[it][5] }
    }

    /**
     * Exact closed-form planar projective homography H (card -> image) from
     * outer circle conic Q_out and true projected center (uc, vc).
     */
    private fun computeProjectiveHomography(
        outer: Conic,
        uc: Double,
        vc: Double,
        canonicalRadius: Double
    ): DoubleArray? {
        val cVal = outer.eval(uc, vc)
        if (cVal >= -0.08) return null
        val q = outer.toMatrix()
        val tInv = arrayOf(
            doubleArrayOf(1.0, 0.0, uc),
            doubleArrayOf(0.0, 1.0, vc),
            doubleArrayOf(0.0, 0.0, 1.0)
        )
        val tInvT = mat3Transpose(tInv)
        val qp = mat3Mul(mat3Mul(tInvT, q), tInv)
        val invNegC = -1.0 / cVal
        for (r in 0..2) for (c in 0..2) qp[r][c] *= invNegC

        val b0 = qp[0][2]
        val b1 = qp[1][2]
        val s00 = qp[0][0] + b0 * b0
        val s01 = qp[0][1] + b0 * b1
        val s11 = qp[1][1] + b1 * b1

        // Closed-form 2x2 symmetric eigendecomposition for S^{-1/2}
        val tr = s00 + s11
        val diff = s00 - s11
        val disc = sqrt(max(0.0, diff * diff + 4.0 * s01 * s01))
        val l1 = 0.5 * (tr + disc)
        val l2 = 0.5 * (tr - disc)
        if (l1 <= 1e-10 || l2 <= 1e-10) return null

        val v1x: Double
        val v1y: Double
        if (abs(s01) > 1e-12) {
            val len = hypot(l1 - s11, s01)
            v1x = (l1 - s11) / len
            v1y = s01 / len
        } else if (s00 >= s11) {
            v1x = 1.0; v1y = 0.0
        } else {
            v1x = 0.0; v1y = 1.0
        }
        val v2x = -v1y
        val v2y = v1x

        val il1 = 1.0 / sqrt(l1)
        val il2 = 1.0 / sqrt(l2)
        val invR = 1.0 / canonicalRadius
        val r00 = (v1x * v1x * il1 + v2x * v2x * il2) * invR
        val r01 = (v1x * v1y * il1 + v2x * v2y * il2) * invR
        val r11 = (v1y * v1y * il1 + v2y * v2y * il2) * invR

        val pInv = arrayOf(
            doubleArrayOf(1.0, 0.0, 0.0),
            doubleArrayOf(0.0, 1.0, 0.0),
            doubleArrayOf(b0, b1, 1.0)
        )
        val scaleInv = arrayOf(
            doubleArrayOf(r00, r01, 0.0),
            doubleArrayOf(r01, r11, 0.0),
            doubleArrayOf(0.0, 0.0, 1.0)
        )
        val h = mat3Mul(mat3Mul(tInv, pInv), scaleInv)
        return doubleArrayOf(
            h[0][0], h[0][1], h[0][2],
            h[1][0], h[1][1], h[1][2],
            h[2][0], h[2][1], h[2][2]
        )
    }

    private fun mat3Mul(a: Array<DoubleArray>, b: Array<DoubleArray>): Array<DoubleArray> {
        val out = Array(3) { DoubleArray(3) }
        for (r in 0..2) for (c in 0..2) out[r][c] = a[r][0] * b[0][c] + a[r][1] * b[1][c] + a[r][2] * b[2][c]
        return out
    }

    private fun mat3Transpose(a: Array<DoubleArray>): Array<DoubleArray> =
        Array(3) { r -> DoubleArray(3) { c -> a[c][r] } }

    private fun demodulateWithHomography(
        gray: ByteArray,
        width: Int,
        height: Int,
        h: DoubleArray,
        validPrefixes: Set<String>?
    ): DecodeResult? {
        val nRings = ALL_RINGS.size
        val nQuiet = QUIET_RADII.size
        val ringRaw = Array(nRings) { DoubleArray(360) }
        val quietRaw = Array(nQuiet) { DoubleArray(360) }
        val goldRaw = DoubleArray(360)
        val outRaw = DoubleArray(360)

        var inBoundsCount = 0
        val totalPts = (nRings * 3 + nQuiet + 2) * 360

        fun sampleAt(r: Double, a: Int): Double {
            val xc = r * COS_360[a]
            val yc = r * SIN_360[a]
            val w = h[6] * xc + h[7] * yc + h[8]
            val iw = if (abs(w) < 1e-8) 1e8 else 1.0 / w
            val u = (h[0] * xc + h[1] * yc + h[2]) * iw
            val v = (h[3] * xc + h[4] * yc + h[5]) * iw
            if (u >= 0.0 && u < width - 1.0 && v >= 0.0 && v < height - 1.0) inBoundsCount++
            return bilinearSample(gray, width, height, u, v)
        }

        for (k in 0 until nRings) {
            val spec = ALL_RINGS[k]
            val rIn = spec.radius - 0.18 * spec.strokeWidth
            val rMid = spec.radius
            val rOut = spec.radius + 0.18 * spec.strokeWidth
            for (a in 0 until 360) {
                ringRaw[k][a] = 0.25 * sampleAt(rIn, a) + 0.50 * sampleAt(rMid, a) + 0.25 * sampleAt(rOut, a)
            }
        }
        for (q in 0 until nQuiet) {
            val rq = QUIET_RADII[q]
            for (a in 0 until 360) quietRaw[q][a] = sampleAt(rq, a)
        }
        for (a in 0 until 360) {
            goldRaw[a] = sampleAt(GOLD_SAMPLE_R, a)
            outRaw[a] = sampleAt(OUTER_RING_MID_R, a)
        }

        if (inBoundsCount < (0.80 * totalPts).toInt()) return null

        val quietSmooth = Array(nQuiet) { q -> circularSmooth(quietRaw[q], 17) }
        val bgLocal = Array(nRings) { k -> DoubleArray(360) { a -> 0.5 * (quietSmooth[k][a] + quietSmooth[k + 1][a]) } }
        // LIGHT_ON_DARK polarity: mark is brighter than quiet background
        val deltaSig = Array(nRings) { k -> DoubleArray(360) { a -> ringRaw[k][a] - bgLocal[k][a] } }

        val refGold = circularSmooth(DoubleArray(360) { a -> goldRaw[a] - quietSmooth[0][a] }, 29)
        val refOut = circularSmooth(DoubleArray(360) { a -> outRaw[a] - quietSmooth[nQuiet - 1][a] }, 29)
        val medOut = max(8.0, median(refOut))
        val outerVis = DoubleArray(360) { a -> (refOut[a] / (0.55 * medOut)).coerceIn(0.05, 1.0) }
        val ampEnv = Array(nRings) { k ->
            val tRad = ((ALL_RINGS[k].radius - GOLD_SAMPLE_R) / (OUTER_RING_MID_R - GOLD_SAMPLE_R)).coerceIn(0.0, 1.0)
            DoubleArray(360) { a ->
                val ampGoldEq = max(8.0, refGold[a] * 1.40)
                val ampOut = if (refOut[a] > 0.45 * ampGoldEq) refOut[a] else ampGoldEq
                max(8.0, (1.0 - tRad) * ampGoldEq + tRad * ampOut)
            }
        }
        val visEnv = Array(nRings) { k ->
            val tRad = ((ALL_RINGS[k].radius - GOLD_SAMPLE_R) / (OUTER_RING_MID_R - GOLD_SAMPLE_R)).coerceIn(0.0, 1.0)
            val qMed = median(bgLocal[k])
            val ampMed = max(20.0, median(ampEnv[k]))
            DoubleArray(360) { a ->
                val qDev = abs(bgLocal[k][a] - qMed) / ampMed
                val qVis = (1.25 - 0.9 * qDev).coerceIn(0.05, 1.0)
                qVis * ((1.0 - tRad) + tRad * outerVis[a])
            }
        }

        val normSig = Array(nRings) { k -> DoubleArray(360) { a -> deltaSig[k][a] / ampEnv[k][a] } }

        // Ring 0 zero-mean circular cross-correlation against LEGENDRE_43 (coarse 2 deg + fine 0.5 deg)
        val r0Mean = normSig[0].average()
        val r0Zm = FloatArray(360) { (normSig[0][it] - r0Mean).toFloat() }
        val corrCoarse = DoubleArray(180)
        var bestCoarseIdx = 0
        var bestCoarseVal = -1e9
        for (si in 0 until 180) {
            val shift = si * 2
            var sum = 0.0
            for (j in 0 until 360 step 2) {
                sum += r0Zm[(j + shift) % 360] * TEMPLATE_360[j]
            }
            corrCoarse[si] = sum
            if (sum > bestCoarseVal) { bestCoarseVal = sum; bestCoarseIdx = si }
        }
        // SNR excluding +-12 deg around peak
        var sqSum = 0.0
        var offMean = 0.0
        var offCnt = 0
        for (si in 0 until 180) {
            val d = abs(si - bestCoarseIdx)
            if (min(d, 180 - d) > 6) {
                offMean += corrCoarse[si]
                offCnt++
            }
        }
        offMean /= max(1, offCnt)
        for (si in 0 until 180) {
            val d = abs(si - bestCoarseIdx)
            if (min(d, 180 - d) > 6) {
                val dv = corrCoarse[si] - offMean
                sqSum += dv * dv
            }
        }
        val std = max(1e-3, sqrt(sqSum / max(1, offCnt)))
        val syncSnr = (bestCoarseVal - offMean) / std
        if (syncSnr < 2.6) return null

        // Fine 1-degree search in +-5 deg window around coarse peak for sub-degree parabolic fit
        val centerDeg = bestCoarseIdx * 2
        val fineVals = DoubleArray(11)
        var bestF = 5
        var bestFVal = -1e9
        for (fi in 0..10) {
            val shift = (centerDeg + fi - 5 + 360) % 360
            var sum = 0.0
            for (j in 0 until 360) sum += r0Zm[(j + shift) % 360] * TEMPLATE_360[j]
            fineVals[fi] = sum
            if (sum > bestFVal) { bestFVal = sum; bestF = fi }
        }
        val theta0Deg = ((centerDeg + bestF - 5 + parabolicDelta(fineVals, bestF)) % 360.0 + 360.0) % 360.0

        // Live MTF & printer dot-gain calibration directly from Ring 0's 43 pilot chips
        val syncOnes = mutableListOf<Double>()
        val syncZeros = mutableListOf<Double>()
        val dtheta0 = 360.0 / SYNC_RING.slots
        for (s in 0 until SYNC_RING.slots) {
            val pos = ((theta0Deg + (s + 0.5) * dtheta0) % 360.0 + 360.0) % 360.0
            val v = interpCircular(normSig[0], pos)
            if (LEGENDRE_43[s] == 1) syncOnes.add(v) else syncZeros.add(v)
        }
        val mu1 = median(syncOnes.toDoubleArray())
        val mu0 = median(syncZeros.toDoubleArray())
        if (mu1 - mu0 < 0.14) return null
        val tau = (0.5 * (mu1 + mu0)).coerceIn(0.18, 0.82)
        val halfGap = max(0.10, 0.5 * (mu1 - mu0))
        val bipolar = Array(nRings) { k -> DoubleArray(360) { a -> (normSig[k][a] - tau) / halfGap } }

        // Decode data rings across small phase offsets
        for (dDeg in FINE_PHASE_OFFSETS) {
            val rotDeg = theta0Deg + dDeg
            val dataBits = Array(DATA_RINGS.size) { r -> IntArray(DATA_RINGS[r].slots) }
            val symConfs = DoubleArray(TOTAL_RS_BYTES)
            var symCursor = 0

            for (rIdx in DATA_RINGS.indices) {
                val nSlots = DATA_RINGS[rIdx].slots
                val dtheta = 360.0 / nSlots
                val slotSoft = DoubleArray(nSlots)
                for (s in 0 until nSlots) {
                    var sumVal = 0.0
                    var sumAmp = 0.0
                    var sumVis = 0.0
                    for (sub in SUB_OFFSETS) {
                        val pos = ((rotDeg + (s + sub) * dtheta) % 360.0 + 360.0) % 360.0
                        sumVal += interpCircular(bipolar[rIdx + 1], pos)
                        sumAmp += interpCircular(ampEnv[rIdx + 1], pos)
                        sumVis += interpCircular(visEnv[rIdx + 1], pos)
                    }
                    val llr = sumVal / SUB_OFFSETS.size
                    val amp = sumAmp / SUB_OFFSETS.size
                    val vis = sumVis / SUB_OFFSETS.size
                    dataBits[rIdx][s] = if (llr >= 0.0) 1 else 0
                    slotSoft[s] = abs(llr) * min(1.0, amp / 28.0) * vis
                }
                var off = 0
                while (off < nSlots) {
                    var mn = Double.MAX_VALUE
                    var sum = 0.0
                    for (b in 0 until 8) {
                        val v = slotSoft[off + b]
                        if (v < mn) mn = v
                        sum += v
                    }
                    symConfs[symCursor++] = 0.55 * mn + 0.45 * (sum / 8.0)
                    off += 8
                }
            }

            val hit = decodeRingBits(dataBits, symConfs, validPrefixes)
            if (hit != null) {
                val (tokenHex, stats) = hit
                return DecodeResult(
                    tokenHex = tokenHex,
                    correctedSymbols = stats.first,
                    erasuresUsed = stats.second,
                    rotationDeg = (rotDeg % 360.0 + 360.0) % 360.0,
                    syncSnr = syncSnr
                )
            }
        }
        return null
    }

    private fun circularSmooth(arr: DoubleArray, kWin: Int): DoubleArray {
        val n = arr.size
        val half = kWin / 2
        val out = DoubleArray(n)
        var sum = 0.0
        for (i in -half..half) sum += arr[(i + n) % n]
        for (i in 0 until n) {
            out[i] = sum / (2 * half + 1)
            sum -= arr[(i - half + n) % n]
            sum += arr[(i + half + 1) % n]
        }
        return out
    }

    private fun interpCircular(arr: DoubleArray, pos: Double): Double {
        val i0 = floor(pos).toInt() % 360
        val i1 = (i0 + 1) % 360
        val frac = pos - floor(pos)
        return arr[i0] + frac * (arr[i1] - arr[i0])
    }

    private fun median(arr: DoubleArray): Double {
        if (arr.isEmpty()) return 0.0
        val copy = arr.copyOf()
        copy.sort()
        val m = copy.size / 2
        return if (copy.size % 2 == 1) copy[m] else 0.5 * (copy[m - 1] + copy[m])
    }
}
