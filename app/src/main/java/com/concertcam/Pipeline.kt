package com.concertcam

import android.app.Activity
import android.content.ContentValues
import android.hardware.camera2.CameraCharacteristics
import android.hardware.camera2.CameraManager
import android.hardware.camera2.CameraMetadata
import android.media.MediaRecorder
import android.net.Uri
import android.os.Handler
import android.os.Looper
import android.os.ParcelFileDescriptor
import android.provider.MediaStore
import android.util.Size
import android.view.Surface
import android.view.TextureView
import java.text.SimpleDateFormat
import java.util.Date
import java.util.Locale

/**
 * 录制管线：相机 → OpenGL 合成器 → MediaRecorder(单一编码器)。
 * 因为编码器只认合成器，所以录制中可以随意：后置↔前置 切换、开关前摄小窗、移动小窗，录制不会中断。
 * 画面模式 mode：0 后置  1 前置  2 后置大+前置小窗  3 前置大+后置小窗
 */
class Pipeline(
    private val act: Activity,
    private val cm: CameraManager,
    private val tv: TextureView,
    private val backId: String,
    private val backPhys: String?,
    private val backNz: Float,
    private val backSoft: Boolean,
    private val frontId: String?,
    private val concurrent: Boolean,          // 本机是否支持前后摄同时打开
    private val stab: Int,
    private val mainEx: Expo,
    private val mainWant: Size,
    private val camsOut: MutableList<Cam>,    // 给界面用：第一个永远是当前主画面的相机
    private val info: (String) -> Unit,
    private val fatal: (String) -> Unit,
    private val modeChanged: (Int) -> Unit,
    private val noConcurrent: () -> Unit
) {
    private class Slot(val cam: Cam, val inp: GlInput, val front: Boolean)

    private val ui = Handler(Looper.getMainLooper())
    private var composer: GlComposer? = null
    private var backSlot: Slot? = null
    private var frontSlot: Slot? = null
    private val zombies = mutableListOf<GlInput>()
    private var previewSurface: Surface? = null
    private var mr: MediaRecorder? = null
    private var pfd: ParcelFileDescriptor? = null
    private var uri: Uri? = null
    private var encSurface: Surface? = null
    private var outW = 0; private var outH = 0; private var rot = 0
    @Volatile var started = false
    private var stopped = false
    private var mode = 0
    private var prevMode = 0
    private var concur = concurrent         // 实测不能同时开两颗时会改成 false
    private var failCount = 0
    private var standby = false            // 前后摄一直同时开着：切换/小窗只是换布局，真正无缝
    private var holdCount = 0
    private var lastMainFront: Boolean? = null
    private var corner = 2
    private val secEx = Expo().apply { ev = 0f; spot = false; protect = false }

    private fun isFrontMain(n: Int) = n == 1 || n == 3

    fun start(mode0: Int, corner0: Int, rot0: Int, standby0: Boolean) {
        mode = mode0; corner = corner0; rot = rot0
        standby = standby0 && frontId != null && concur
        val st = tv.surfaceTexture ?: throw IllegalStateException("预览尚未就绪")
        // 预览缓冲必须与 TextureView 同比例，否则会被拉伸（之前残留的是相机的横向 1920x1080）
        val pw = minOf(tv.width, 1080).coerceAtLeast(2)
        val ph = (pw.toLong() * tv.height / maxOf(1, tv.width)).toInt().coerceAtLeast(2)
        st.setDefaultBufferSize(pw, ph)
        val ps = Surface(st); previewSurface = ps
        val c = GlComposer { ui.post { onApplied() } }
        composer = c
        c.init(ps)
        c.previewRot = rot; c.corner = corner
        val shortS = minOf(mainWant.width, mainWant.height); val longS = maxOf(mainWant.width, mainWant.height)
        if (rot % 2 == 0) { outW = shortS; outH = longS } else { outW = longS; outH = shortS }
        prepareRecorder()
        setMode(mode)
    }

    private fun prepareRecorder() {
        val ts = SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(Date())
        val v = ContentValues().apply {
            put(MediaStore.Video.Media.DISPLAY_NAME, "Concert_$ts.mp4")
            put(MediaStore.Video.Media.MIME_TYPE, "video/mp4")
            put(MediaStore.Video.Media.RELATIVE_PATH, "Movies/ConcertCam")
            put(MediaStore.Video.Media.IS_PENDING, 1)
        }
        uri = act.contentResolver.insert(MediaStore.Video.Media.EXTERNAL_CONTENT_URI, v)!!
        pfd = act.contentResolver.openFileDescriptor(uri!!, "rw")
        val r = MediaRecorder(act)
        r.setAudioSource(MediaRecorder.AudioSource.MIC)
        r.setVideoSource(MediaRecorder.VideoSource.SURFACE)
        r.setOutputFormat(MediaRecorder.OutputFormat.MPEG_4)
        r.setOutputFile(pfd!!.fileDescriptor)
        val shortS = minOf(outW, outH)
        r.setVideoEncodingBitRate(if (shortS >= 2160) 50_000_000 else if (shortS >= 1080) 24_000_000 else 10_000_000)
        r.setVideoFrameRate(30)
        r.setVideoSize(outW, outH)
        r.setVideoEncoder(MediaRecorder.VideoEncoder.H264)
        r.setAudioEncoder(MediaRecorder.AudioEncoder.AAC)
        r.setAudioEncodingBitRate(192_000)
        r.setAudioSamplingRate(48_000)
        r.prepare()
        encSurface = r.surface       // 必须在 start() 之前取
        mr = r
    }

    private fun wantFor(isMain: Boolean, dual: Boolean): Size =
        if (!isMain) Size(1280, 720) else if (dual && mainWant.width > 1920) Size(1920, 1080) else mainWant

    private fun openSlot(front: Boolean, isMain: Boolean, dual: Boolean, hold: Boolean = false): Slot? {
        val id = if (front) (frontId ?: return null) else backId
        val phys = if (front || dual) null else backPhys
        val nz = if (front || dual) 1f else backNz
        val soft = if (front) false else if (dual) true else backSoft
        val w = wantFor(isMain, dual)
        val ch = cm.getCameraCharacteristics(id)
        val sz = Cam.pickSize(ch, w)
        val sensor = ch.get(CameraCharacteristics.SENSOR_ORIENTATION) ?: 90
        val swap = sensor % 180 == 90                      // 传感器缓冲是横向的：自然竖屏下宽高互换
        val rt = ch.get(CameraCharacteristics.SENSOR_INFO_TIMESTAMP_SOURCE) ==
            CameraMetadata.SENSOR_INFO_TIMESTAMP_SOURCE_REALTIME
        val inp = composer!!.addInput(sz.width, sz.height, if (swap) sz.height else sz.width, if (swap) sz.width else sz.height, rt)
        val cam = Cam(act, cm, tv, id, phys, w, false, if (front) "front" else "back", nz, soft, stab,
            if (isMain) mainEx else secEx,
            { msg -> info(msg) },
            { msg -> ui.post { camError(front, msg) } },
            sink = inp.surface)
        cam.hold = hold
        if (hold) cam.onOpened = { ui.post { slotOpened() } }
        cam.start(false)
        return Slot(cam, inp, front)
    }

    private fun needs(n: Int): Pair<Boolean, Boolean> {
        val mf = isFrontMain(n); val pip = n >= 2
        return Pair(standby || !mf || pip, standby || mf || pip)     // (需要后置, 需要前置)
    }

    private fun slotOpened() {
        if (holdCount > 0 && --holdCount == 0) startHeld()
    }

    private fun startHeld() { for (sl in listOfNotNull(backSlot, frontSlot)) sl.cam.beginSession() }

    /** 切换画面模式（录制中随时可调用，不会中断录制） */
    fun setMode(n: Int) {
        if (stopped) return
        if (n != mode) prevMode = mode
        mode = n
        val (needBack, needFront) = needs(n)
        var closedOne = false
        if (!concur && needBack != needFront) {      // 本机不能同时开两颗：先关旧的再开新的，画面会短暂定格，但录制不中断
            if (needBack) { frontSlot?.let { closeSlot(it); closedOne = true }; frontSlot = null }
            else { backSlot?.let { closeSlot(it); closedOne = true }; backSlot = null }
        }
        if (closedOne) ui.postDelayed({ if (!stopped) openMissing() }, 300)   // 等旧相机完全释放
        else openMissing()
    }

    private fun openMissing() {
        val n = mode
        val mf = isFrontMain(n)
        val (needBack, needFront) = needs(n)
        val dual = standby || n >= 2
        // 前后摄第一次一起打开：先都打开设备，再同时建立会话（有的机型必须这样才允许两颗同时工作）
        val both = needBack && needFront && backSlot == null && frontSlot == null
        if (both) holdCount = 2
        if (needBack && backSlot == null) backSlot = openSlot(false, !mf, dual, both)
        if (needFront && frontSlot == null) frontSlot = openSlot(true, mf, dual, both)
        applyLayout()
        modeChanged(mode)
    }

    private fun applyLayout() {
        val mf = isFrontMain(mode)
        val mainSlot = if (mf) frontSlot else backSlot
        val pipSlot = if (mode >= 2) (if (mf) backSlot else frontSlot) else null
        if (mainSlot != null) {
            if (lastMainFront != null && lastMainFront != mf) { mainEx.mode = 0; mainEx.off = 0f }   // 换了相机，手动曝光值不再适用
            lastMainFront = mf
        }
        mainSlot?.cam?.setExpo(mainEx); pipSlot?.cam?.setExpo(secEx)
        camsOut.clear()
        mainSlot?.let { camsOut += it.cam }
        pipSlot?.let { camsOut += it.cam }
        composer?.setLayout(mainSlot?.inp, pipSlot?.inp, corner)
    }

    fun setCorner(c: Int) { corner = c; composer?.corner = c; applyLayout() }
    fun setPreviewRot(r: Int) { composer?.previewRot = r }

    private fun closeSlot(s: Slot) {
        camsOut.remove(s.cam)
        try { s.cam.close() } catch (_: Exception) {}
        zombies += s.inp
    }

    /** 合成器报告“画面已切换”：第一次=可以开始录制；之后=关闭不再需要的相机 */
    private fun onApplied() {
        val c = composer ?: return
        if (stopped) return
        if (!started) {
            started = true
            try { mr!!.start(); c.setEncoder(encSurface, outW, outH, rot) }
            catch (e: Exception) { fatal("录制启动失败: ${e.message}"); return }
        }
        val (needBack, needFront) = needs(mode)
        backSlot?.let { if (!needBack && c.curMain !== it.inp && c.curPip !== it.inp) { closeSlot(it); backSlot = null } }
        frontSlot?.let { if (!needFront && c.curMain !== it.inp && c.curPip !== it.inp) { closeSlot(it); frontSlot = null } }
        failCount = 0
        val iter = zombies.iterator()
        while (iter.hasNext()) {
            val z = iter.next()
            if (z !== c.curMain && z !== c.curPip) { ui.postDelayed({ composer?.removeInput(z) }, 400); iter.remove() }
        }
    }

    private fun camError(front: Boolean, msg: String) {
        if (stopped) return
        val code = Regex("相机错误码 (\\d+)").find(msg)?.groupValues?.get(1)?.toIntOrNull()
        val both = backSlot != null && frontSlot != null
        if (both && (code == 1 || code == 2) && concur) {
            // 本机其实不允许同时打开前后摄：改成“先关旧的、再开新的”，画面会定格一小会儿，但录制不中断
            concur = false; standby = false; holdCount = 0
            noConcurrent()
            if (front) { frontSlot?.let { closeSlot(it) }; frontSlot = null }
            else { backSlot?.let { closeSlot(it) }; backSlot = null }
            startHeld()
            if (mode >= 2) {          // 小窗必须同时开两颗，做不到：退回单画面
                mode = if (isFrontMain(mode)) 1 else 0
                info("本机不支持前后摄同时开启，无法使用小窗，已改为单画面")
            } else info("本机不能同时开前后摄，切换时画面会短暂定格（录制不中断）")
            setMode(mode)
            return
        }
        if (both) {                   // 两颗里有一颗出问题：丢掉它，回到另一颗，录制继续
            info("$msg（已恢复原画面，录制继续）")
            if (front) { frontSlot?.let { closeSlot(it) }; frontSlot = null; mode = 0 }
            else { backSlot?.let { closeSlot(it) }; backSlot = null; mode = 1 }
            holdCount = 0; startHeld()
            applyLayout()
            modeChanged(mode)
        } else if (started && failCount++ < 2 && prevMode != mode) {   // 只剩新相机且打不开：重新打开原来的，录制继续
            info("切换失败，正在恢复原画面（录制继续）")
            for (sl in listOfNotNull(backSlot, frontSlot)) closeSlot(sl)
            backSlot = null; frontSlot = null
            setMode(prevMode)
        } else fatal(msg)
    }

    /** 停止录制并保存；返回视频的 Uri */
    fun stop(): Uri? {
        if (stopped) return null
        stopped = true
        ui.removeCallbacksAndMessages(null)
        try { composer?.setEncoder(null, 0, 0, 0) } catch (_: Exception) {}
        mr?.let {
            if (started) { try { it.stop() } catch (_: Exception) {} }
            try { it.release() } catch (_: Exception) {}
        }
        mr = null
        try { pfd?.close() } catch (_: Exception) {}
        pfd = null
        var saved: Uri? = null
        uri?.let {
            try {
                if (started) {
                    act.contentResolver.update(it, ContentValues().apply { put(MediaStore.Video.Media.IS_PENDING, 0) }, null, null)
                    saved = it
                } else act.contentResolver.delete(it, null, null)
            } catch (_: Exception) {}
        }
        uri = null
        for (s in listOfNotNull(backSlot, frontSlot)) { camsOut.remove(s.cam); try { s.cam.close() } catch (_: Exception) {} }
        backSlot = null; frontSlot = null
        try { composer?.release() } catch (_: Exception) {}
        composer = null
        try { previewSurface?.release() } catch (_: Exception) {}
        previewSurface = null
        return saved
    }
}
