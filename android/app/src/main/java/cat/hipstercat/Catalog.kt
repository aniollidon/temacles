package cat.hipstercat

import org.json.JSONObject
import java.security.MessageDigest

data class Song(val id: String, val videoId: String, val start: Int?, val end: Int?)
data class CatalogSnapshot(val songs: Map<String, Song>, val fingerprint: String)

object Catalog {
    private val idPattern = Regex("^[0-9a-f]{32}$")
    private val videoPattern = Regex("^[A-Za-z0-9_-]{11}$")
    private val qrPattern = Regex("^hipsterCAT:v1:([0-9a-f]{32})$")
    private val circularPattern = Regex("^hipsterCAT:c1:([0-9a-f]{11})$")

    fun parse(text: String): Map<String, Song> {
        val root = JSONObject(text)
        require(root.opt("version") == 1) { "Versió del catàleg no admesa." }
        val songs = root.getJSONArray("songs")
        require(songs.length() <= 1000) { "Massa cançons al catàleg." }
        val result = mutableMapOf<String, Song>()
        for (i in 0 until songs.length()) {
            val item = songs.getJSONObject(i)
            val id = item.getString("id")
            val videoId = item.getString("videoId")
            require(idPattern.matches(id) && videoPattern.matches(videoId)) { "Identificador de cançó invàlid." }
            require(item.getString("artist").isNotBlank() && item.getString("title").isNotBlank()) { "Cançó incompleta." }
            val year = item.opt("year")
            require(year is Int && year in 1000..9999) { "Any invàlid." }
            require(item.has("start") && item.has("end")) { "Falta el fragment." }
            val startValue = item.get("start")
            val endValue = item.get("end")
            require((startValue == JSONObject.NULL || startValue is Int) &&
                (endValue == JSONObject.NULL || endValue is Int)) { "Temps invàlids." }
            val start = startValue as? Int
            val end = endValue as? Int
            require((start == null && end == null) || (start != null && end != null && start >= 0 && end > start)) {
                "Fragment invàlid."
            }
            require(result.put(id, Song(id, videoId, start, end)) == null) { "ID de targeta duplicat." }
        }
        return result
    }

    fun cardId(qr: String): String? = qrPattern.matchEntire(qr)?.groupValues?.get(1)

    fun circularPrefix(code: String): String? = circularPattern.matchEntire(code)?.groupValues?.get(1)

    fun findSong(scanned: String, catalog: Map<String, Song>): Song? {
        cardId(scanned)?.let { return catalog[it] }
        val prefix = circularPrefix(scanned) ?: return null
        val matches = catalog.values.filter { it.id.startsWith(prefix) }
        return if (matches.size == 1) matches[0] else null
    }

    fun snapshot(text: String): CatalogSnapshot {
        val songs = parse(text)
        val hash = MessageDigest.getInstance("SHA-256").digest(text.toByteArray(Charsets.UTF_8))
            .joinToString("") { "%02x".format(it.toInt() and 0xff) }
        return CatalogSnapshot(songs, hash)
    }
}

class CatalogUpdater(
    private val load: () -> String?,
    private val save: (String) -> Unit,
    private val download: () -> String
) {
    fun update(): CatalogSnapshot {
        val text = download()
        val snapshot = Catalog.snapshot(text)
        if (text != load()) save(text)
        return snapshot
    }
}
