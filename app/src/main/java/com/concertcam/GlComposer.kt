package com.concertcam

import android.graphics.SurfaceTexture
import android.opengl.EGL14
import android.opengl.EGLConfig
import android.opengl.EGLContext
import android.opengl.EGLDisplay
import android.opengl.EGLExt
import android.opengl.EGLSurface
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.Matrix
import android.os.Handler
import android.os.HandlerThread
import android.os.SystemClock
import android.view.Surface
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.util.concurrent.CountDownLatch

/** 一路相机输入：相机把画面写进 surface，合成器当作 OES 纹理读取 */
class GlInput(val w: Int, val h: Int, val uw: Int, val uh: Int, val realtime: Boolean) {
    var tex = 0
    lateinit var st: SurfaceTexture
    lateinit var surface: Surface
    val tm = FloatArray(16)
    @Volatile var dirty = false
    @Volatile var hasFrame = false
    var ts = 0L
}

/**
 * OpenGL 合成器：把 1~2 路相机合成为一幅画面（大画面 + 可选小窗），
 * 同时输出到预览(TextureView)和编码器(MediaRecorder)。录制过程中随时可以换主画面/开关小窗，编码器不受影响。
 */
class GlComposer(private val onApplied: () -> Unit) {
    private val ht = HandlerThread("gl-composer").also { it.start() }
    private val h = Handler(ht.looper)
    private var dpy: EGLDisplay = EGL14.EGL_NO_DISPLAY
    private var ctx: EGLContext = EGL14.EGL_NO_CONTEXT
    private var cfg: EGLConfig? = null
    private var pbuf: EGLSurface = EGL14.EGL_NO_SURFACE
    private var prevSurf: EGLSurface = EGL14.EGL_NO_SURFACE
    private var encSurf: EGLSurface = EGL14.EGL_NO_SURFACE
    private var progOes = 0; private var progCol = 0
    private var oPos = 0; private var oTc = 0; private var oMvp = 0; private var oTex = 0; private var oSamp = 0
    private var cPos = 0; private var cMvp = 0; private var cColor = 0
    private val inputs = mutableListOf<GlInput>()
    private var main: GlInput? = null; private var pip: GlInput? = null
    private var pendMain: GlInput? = null; private var pendPip: GlInput? = null
    @Volatile var curMain: GlInput? = null
    @Volatile var curPip: GlInput? = null
    @Volatile var corner = 2          // 0左上 1右上 2左下 3右下
    @Volatile var previewRot = 0      // Surface.ROTATION_*
    private var encW = 0; private var encH = 0; private var encRot = 0
    @Volatile private var released = false

    private val vb = ByteBuffer.allocateDirect(32).order(ByteOrder.nativeOrder()).asFloatBuffer()
        .apply { put(floatArrayOf(-1f, -1f, 1f, -1f, -1f, 1f, 1f, 1f)); position(0) }
    private val tb = ByteBuffer.allocateDirect(32).order(ByteOrder.nativeOrder()).asFloatBuffer()
        .apply { put(floatArrayOf(0f, 0f, 1f, 0f, 0f, 1f, 1f, 1f)); position(0) }

    private fun <T> sync(f: () -> T): T {
        val latch = CountDownLatch(1)
        var r: Any? = null
        var err: Throwable? = null
        h.post { try { r = f() } catch (t: Throwable) { err = t }; latch.countDown() }
        latch.await()
        err?.let { throw it }
        @Suppress("UNCHECKED_CAST") return r as T
    }

    private fun makeCurrent(s: EGLSurface) { EGL14.eglMakeCurrent(dpy, s, s, ctx) }

    fun init(preview: Surface) { sync {
        dpy = EGL14.eglGetDisplay(EGL14.EGL_DEFAULT_DISPLAY)
        val v = IntArray(2)
        if (!EGL14.eglInitialize(dpy, v, 0, v, 1)) throw RuntimeException("eglInitialize failed")
        val attrs = intArrayOf(
            EGL14.EGL_RED_SIZE, 8, EGL14.EGL_GREEN_SIZE, 8, EGL14.EGL_BLUE_SIZE, 8, EGL14.EGL_ALPHA_SIZE, 8,
            EGL14.EGL_RENDERABLE_TYPE, EGL14.EGL_OPENGL_ES2_BIT,
            EGL14.EGL_SURFACE_TYPE, EGL14.EGL_WINDOW_BIT or EGL14.EGL_PBUFFER_BIT,
            EGLExt.EGL_RECORDABLE_ANDROID, 1, EGL14.EGL_NONE)
        val cfgs = arrayOfNulls<EGLConfig>(1); val n = IntArray(1)
        if (!EGL14.eglChooseConfig(dpy, attrs, 0, cfgs, 0, 1, n, 0) || n[0] == 0) throw RuntimeException("no EGL config")
        cfg = cfgs[0]
        ctx = EGL14.eglCreateContext(dpy, cfg, EGL14.EGL_NO_CONTEXT, intArrayOf(EGL14.EGL_CONTEXT_CLIENT_VERSION, 2, EGL14.EGL_NONE), 0)
        pbuf = EGL14.eglCreatePbufferSurface(dpy, cfg, intArrayOf(EGL14.EGL_WIDTH, 1, EGL14.EGL_HEIGHT, 1, EGL14.EGL_NONE), 0)
        makeCurrent(pbuf)
        progOes = link(VS_OES, FS_OES)
        oPos = GLES20.glGetAttribLocation(progOes, "aPos"); oTc = GLES20.glGetAttribLocation(progOes, "aTc")
        oMvp = GLES20.glGetUniformLocation(progOes, "uMvp"); oTex = GLES20.glGetUniformLocation(progOes, "uTex")
        oSamp = GLES20.glGetUniformLocation(progOes, "sTex")
        progCol = link(VS_COL, FS_COL)
        cPos = GLES20.glGetAttribLocation(progCol, "aPos"); cMvp = GLES20.glGetUniformLocation(progCol, "uMvp")
        cColor = GLES20.glGetUniformLocation(progCol, "uColor")
        prevSurf = EGL14.eglCreateWindowSurface(dpy, cfg, preview, intArrayOf(EGL14.EGL_NONE), 0)
        makeCurrent(prevSurf)
        EGL14.eglSwapInterval(dpy, 0)
    } }

    private fun compile(type: Int, src: String): Int {
        val s = GLES20.glCreateShader(type)
        GLES20.glShaderSource(s, src); GLES20.glCompileShader(s)
        val ok = IntArray(1); GLES20.glGetShaderiv(s, GLES20.GL_COMPILE_STATUS, ok, 0)
        if (ok[0] == 0) { val log = GLES20.glGetShaderInfoLog(s); GLES20.glDeleteShader(s); throw RuntimeException("shader: $log") }
        return s
    }

    private fun link(vs: String, fs: String): Int {
        val p = GLES20.glCreateProgram()
        GLES20.glAttachShader(p, compile(GLES20.GL_VERTEX_SHADER, vs))
        GLES20.glAttachShader(p, compile(GLES20.GL_FRAGMENT_SHADER, fs))
        GLES20.glLinkProgram(p)
        val ok = IntArray(1); GLES20.glGetProgramiv(p, GLES20.GL_LINK_STATUS, ok, 0)
        if (ok[0] == 0) throw RuntimeException("link: " + GLES20.glGetProgramInfoLog(p))
        return p
    }

    fun addInput(w: Int, hh: Int, uw: Int, uh: Int, realtime: Boolean): GlInput = sync {
        val inp = GlInput(w, hh, uw, uh, realtime)
        val t = IntArray(1); GLES20.glGenTextures(1, t, 0); inp.tex = t[0]
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, inp.tex)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_WRAP_S, GLES20.GL_CLAMP_TO_EDGE)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_WRAP_T, GLES20.GL_CLAMP_TO_EDGE)
        inp.st = SurfaceTexture(inp.tex)
        inp.st.setDefaultBufferSize(w, hh)
        inp.surface = Surface(inp.st)
        Matrix.setIdentityM(inp.tm, 0)
        inp.st.setOnFrameAvailableListener({ inp.dirty = true; onFrame(inp) }, h)
        inputs += inp
        inp
    }

    fun removeInput(inp: GlInput) { h.post {
        if (released || inp === main || inp === pip || inp === pendMain || inp === pendPip) return@post
        try {
            makeCurrent(if (prevSurf != EGL14.EGL_NO_SURFACE) prevSurf else pbuf)
            inputs.remove(inp)
            inp.st.setOnFrameAvailableListener(null)
            inp.st.release()
            GLES20.glDeleteTextures(1, intArrayOf(inp.tex), 0)
            inp.surface.release()
        } catch (_: Throwable) {}
    } }

    /** 编码器输出开关：传 null 即停止向编码器送帧 */
    fun setEncoder(s: Surface?, w: Int, hh: Int, rot: Int) { sync {
        makeCurrent(pbuf)
        if (encSurf != EGL14.EGL_NO_SURFACE) { EGL14.eglDestroySurface(dpy, encSurf); encSurf = EGL14.EGL_NO_SURFACE }
        if (s != null) {
            encSurf = EGL14.eglCreateWindowSurface(dpy, cfg, s, intArrayOf(EGL14.EGL_NONE), 0)
            encW = w; encH = hh; encRot = rot
        }
    } }

    /** 设置主画面/小窗；新相机还没出第一帧时，继续显示旧画面，出帧后无缝切换 */
    fun setLayout(m: GlInput?, p: GlInput?, c: Int) { h.post {
        corner = c
        if (m != null) { if (m.hasFrame || main == null) { main = m; pendMain = null } else pendMain = m }
        if (p == null) { pip = null; pendPip = null }
        else if (p.hasFrame) { pip = p; pendPip = null } else pendPip = p
        if (main?.hasFrame == true) render()
    } }

    fun release() {
        released = true
        try { sync {
            try { makeCurrent(pbuf) } catch (_: Throwable) {}
            for (i in inputs) try { i.st.setOnFrameAvailableListener(null); i.st.release(); i.surface.release() } catch (_: Throwable) {}
            inputs.clear()
            EGL14.eglMakeCurrent(dpy, EGL14.EGL_NO_SURFACE, EGL14.EGL_NO_SURFACE, EGL14.EGL_NO_CONTEXT)
            if (encSurf != EGL14.EGL_NO_SURFACE) EGL14.eglDestroySurface(dpy, encSurf)
            if (prevSurf != EGL14.EGL_NO_SURFACE) EGL14.eglDestroySurface(dpy, prevSurf)
            if (pbuf != EGL14.EGL_NO_SURFACE) EGL14.eglDestroySurface(dpy, pbuf)
            if (ctx != EGL14.EGL_NO_CONTEXT) EGL14.eglDestroyContext(dpy, ctx)
            EGL14.eglTerminate(dpy)
            encSurf = EGL14.EGL_NO_SURFACE; prevSurf = EGL14.EGL_NO_SURFACE
        } } catch (_: Throwable) {}
        ht.quitSafely()
    }

    private fun onFrame(inp: GlInput) {
        if (released) return
        if (inp === main || inp === pendMain || main == null) render()
    }

    private fun render() {
        if (released) return
        try {
            makeCurrent(if (prevSurf != EGL14.EGL_NO_SURFACE) prevSurf else pbuf)
            for (i in inputs) if (i.dirty) {
                i.dirty = false
                i.st.updateTexImage(); i.st.getTransformMatrix(i.tm); i.ts = i.st.timestamp; i.hasFrame = true
            }
            pendMain?.let { if (it.hasFrame) { main = it; pendMain = null } }
            pendPip?.let { if (it.hasFrame) { pip = it; pendPip = null } }
            val m = main ?: return
            if (!m.hasFrame) return
            if (curMain !== m || curPip !== pip) { curMain = m; curPip = pip; onApplied() }
            if (encSurf != EGL14.EGL_NO_SURFACE) {
                makeCurrent(encSurf)
                drawScene(encW, encH, encRot)
                var ts = m.ts
                if (m.realtime) ts -= SystemClock.elapsedRealtimeNanos() - System.nanoTime()
                EGLExt.eglPresentationTimeANDROID(dpy, encSurf, ts)
                EGL14.eglSwapBuffers(dpy, encSurf)
            }
            if (prevSurf != EGL14.EGL_NO_SURFACE) {
                makeCurrent(prevSurf)
                val ww = IntArray(1); val hh = IntArray(1)
                EGL14.eglQuerySurface(dpy, prevSurf, EGL14.EGL_WIDTH, ww, 0)
                EGL14.eglQuerySurface(dpy, prevSurf, EGL14.EGL_HEIGHT, hh, 0)
                drawScene(ww[0], hh[0], previewRot)
                EGL14.eglSwapBuffers(dpy, prevSurf)
            }
        } catch (_: Throwable) {}
    }

    // ---------- 绘制 ----------
    /** 相机画面(自然竖屏朝向)需要再转多少度才与显示方向一致（OpenGL 逆时针为正） */
    private fun theta(rot: Int) = when (rot) { 1 -> 90f; 2 -> 180f; 3 -> -90f; else -> 0f }

    private fun drawScene(ow: Int, oh: Int, rot: Int) {
        if (ow <= 0 || oh <= 0) return
        GLES20.glViewport(0, 0, ow, oh)
        GLES20.glClearColor(0f, 0f, 0f, 1f); GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT)
        val m = main
        if (m != null && m.hasFrame) {
            val odd = rot == 1 || rot == 3
            val dw = (if (odd) m.uh else m.uw).toFloat(); val dh = (if (odd) m.uw else m.uh).toFloat()
            val s = maxOf(ow / dw, oh / dh)                       // 铺满(居中裁切)
            val mvp = FloatArray(16); Matrix.setIdentityM(mvp, 0)
            Matrix.scaleM(mvp, 0, 2f / ow, 2f / oh, 1f)
            Matrix.scaleM(mvp, 0, s, s, 1f)
            Matrix.rotateM(mvp, 0, theta(rot), 0f, 0f, 1f)
            Matrix.scaleM(mvp, 0, m.uw / 2f, m.uh / 2f, 1f)
            drawOes(m, mvp)
        }
        val p = pip
        if (p != null && p.hasFrame) drawPip(p, ow, oh, rot)
    }

    private fun drawPip(p: GlInput, ow: Int, oh: Int, rot: Int) {
        val odd = rot == 1 || rot == 3
        val dw = (if (odd) p.uh else p.uw).toFloat(); val dh = (if (odd) p.uw else p.uh).toFloat()
        val pw = (if (ow >= oh) 0.24f else 0.30f) * ow
        val ph = pw * dh / dw
        val mg = 0.04f * minOf(ow, oh)
        val c = corner
        val cx = if (c == 1 || c == 3) ow / 2f - mg - pw / 2f else -ow / 2f + mg + pw / 2f
        val cy = if (c == 0 || c == 1) oh / 2f - mg - ph / 2f else -oh / 2f + mg + ph / 2f
        val bw = 0.005f * minOf(ow, oh) + 2f
        val mb = FloatArray(16); Matrix.setIdentityM(mb, 0)
        Matrix.scaleM(mb, 0, 2f / ow, 2f / oh, 1f)
        Matrix.translateM(mb, 0, cx, cy, 0f)
        Matrix.scaleM(mb, 0, pw / 2f + bw, ph / 2f + bw, 1f)
        drawColor(mb, 1f, 1f, 1f, 1f)
        val m = FloatArray(16); Matrix.setIdentityM(m, 0)
        Matrix.scaleM(m, 0, 2f / ow, 2f / oh, 1f)
        Matrix.translateM(m, 0, cx, cy, 0f)
        Matrix.scaleM(m, 0, pw / dw, pw / dw, 1f)
        Matrix.rotateM(m, 0, theta(rot), 0f, 0f, 1f)
        Matrix.scaleM(m, 0, p.uw / 2f, p.uh / 2f, 1f)
        drawOes(p, m)
    }

    private fun drawOes(inp: GlInput, mvp: FloatArray) {
        GLES20.glUseProgram(progOes)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, inp.tex)
        GLES20.glUniform1i(oSamp, 0)
        GLES20.glUniformMatrix4fv(oMvp, 1, false, mvp, 0)
        GLES20.glUniformMatrix4fv(oTex, 1, false, inp.tm, 0)
        GLES20.glEnableVertexAttribArray(oPos); GLES20.glVertexAttribPointer(oPos, 2, GLES20.GL_FLOAT, false, 0, vb)
        GLES20.glEnableVertexAttribArray(oTc); GLES20.glVertexAttribPointer(oTc, 2, GLES20.GL_FLOAT, false, 0, tb)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)
        GLES20.glDisableVertexAttribArray(oPos); GLES20.glDisableVertexAttribArray(oTc)
    }

    private fun drawColor(mvp: FloatArray, r: Float, g: Float, b: Float, a: Float) {
        GLES20.glUseProgram(progCol)
        GLES20.glUniformMatrix4fv(cMvp, 1, false, mvp, 0)
        GLES20.glUniform4f(cColor, r, g, b, a)
        GLES20.glEnableVertexAttribArray(cPos); GLES20.glVertexAttribPointer(cPos, 2, GLES20.GL_FLOAT, false, 0, vb)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)
        GLES20.glDisableVertexAttribArray(cPos)
    }

    companion object {
        private const val VS_OES = "uniform mat4 uMvp; uniform mat4 uTex; attribute vec4 aPos; attribute vec4 aTc; varying vec2 vTc;" +
            "void main(){ gl_Position = uMvp * aPos; vTc = (uTex * aTc).xy; }"
        private const val FS_OES = "#extension GL_OES_EGL_image_external : require\n" +
            "precision mediump float; varying vec2 vTc; uniform samplerExternalOES sTex;" +
            "void main(){ gl_FragColor = texture2D(sTex, vTc); }"
        private const val VS_COL = "uniform mat4 uMvp; attribute vec4 aPos; void main(){ gl_Position = uMvp * aPos; }"
        private const val FS_COL = "precision mediump float; uniform vec4 uColor; void main(){ gl_FragColor = uColor; }"
    }
}
