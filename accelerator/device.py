"""In-memory CUDA support for local bounded unary TM enumeration.
No downloads, cache writes or temporary files. Each kernel launch
is synchronised explicitly before its counters are copied back."""

import ctypes as c
import os

if not __debug__:
    raise RuntimeError("Use Python without -O")
os.environ["CUDA_CACHE_DISABLE"] = "1"
if os.name != "nt" or not os.getenv("CUDA_PATH"):
    raise SystemExit("This optional demo needs CUDA Toolkit 12 on Windows.")
binpath = os.path.join(os.environ["CUDA_PATH"], "bin")
dlldir = os.add_dll_directory(binpath)
nv = c.WinDLL(os.path.join(binpath, "nvrtc64_120_0.dll"))
cu = c.WinDLL("nvcuda.dll")
Int32 = c.c_int
U = c.c_uint
P = c.c_void_p
S = c.c_size_t
Z = c.c_uint64
B = c.byref


def checked(f, *args):
    t = f(*args)
    if t:
        if f.__name__.startswith("cu"):
            text = c.c_char_p()
            cu.cuGetErrorString(t, B(text))
            raise RuntimeError(f.__name__, t, text.value)
        raise RuntimeError(f.__name__, t)


def ptx(s):
    ctx = P()
    checked(nv.nvrtcCreateProgram, B(ctx), s.encode(), b"local.cu", 0, None, None)
    try:
        opt = [b"--std=c++14", b"-arch=compute_89"]
        status = nv.nvrtcCompileProgram(ctx, len(opt), (c.c_char_p * len(opt))(*opt))
        n = S()
        checked(nv.nvrtcGetProgramLogSize, ctx, B(n))
        if n.value > 1:
            b = c.create_string_buffer(n.value)
            checked(nv.nvrtcGetProgramLog, ctx, b)
            print(b.value.decode(errors="replace")[:1000], flush=True)
        if status:
            raise RuntimeError("PTX generation failed", status)
        checked(nv.nvrtcGetPTXSize, ctx, B(n))
        b = c.create_string_buffer(n.value)
        checked(nv.nvrtcGetPTX, ctx, b)
        return b.raw
    finally:
        checked(nv.nvrtcDestroyProgram, B(ctx))


class Device:
    def __init__(self, program):
        self.dead = False
        self.mem = []
        self.fun = {}
        checked(cu.cuInit, 0)
        self.ctx = P()
        self.mod = P()
        # Yield host scheduling while a kernel is executing.
        checked(cu.cuCtxCreate_v2, B(self.ctx), 4, 0)
        checked(cu.cuModuleLoadData, B(self.mod), ptx(program))

    def available(self):
        x = S()
        y = S()
        checked(cu.cuMemGetInfo_v2, B(x), B(y))
        return x.value, y.value

    def alloc(self, size):
        assert 0 < size < 256 << 20
        z = Z()
        checked(cu.cuMemAlloc_v2, B(z), S(size))
        self.mem.append(z)
        return z

    def up(self, d, x, n=None, off=0):
        checked(
            cu.cuMemcpyHtoD_v2,
            Z(d.value + off),
            B(x),
            S(c.sizeof(x) if n is None else n),
        )

    def down(self, x, d, n=None, off=0):
        checked(
            cu.cuMemcpyDtoH_v2,
            B(x),
            Z(d.value + off),
            S(c.sizeof(x) if n is None else n),
        )

    def clear(self, d, n):
        checked(cu.cuMemsetD8_v2, d, 0, S(n))

    def call(self, name, blocks, threads, args):
        if name not in self.fun:
            f = self.fun[name] = P()
            checked(cu.cuModuleGetFunction, B(f), self.mod, name.encode())
        arr = (P * len(args))(*(c.addressof(a) for a in args))
        checked(
            cu.cuLaunchKernel,
            self.fun[name],
            blocks,
            1,
            1,
            threads,
            1,
            1,
            0,
            None,
            arr,
            None,
        )
        checked(cu.cuCtxSynchronize)

    def close(self):
        if self.dead:
            return
        for d in self.mem:
            checked(cu.cuMemFree_v2, d)
        checked(cu.cuModuleUnload, self.mod)
        checked(cu.cuCtxDestroy_v2, self.ctx)
        self.dead = True

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.close()
