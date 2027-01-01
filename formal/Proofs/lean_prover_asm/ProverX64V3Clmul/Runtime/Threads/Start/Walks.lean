module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# The walks of a worker's loop head, from its entry to the first generation load (threads, a thread's start)

The worker's loop (`Closure0Closure1Closure12.code`, asm lines 233734-234067) starts with its head: directive 0 is the
function's label, 1-7 the pushes and `subq $72, %rsp`, so its frame is 128 bytes, the return address at 120. The head
stores `WORKER_ID` and `IN_TASK` (12, 13), reads the workers' array (14, 21), takes a reference to the current
`Thread` (24, 27), checks its record's `Once` word (31), drops the reference (39, 41), loads the GOT slots of
`syscall` and `__errno_location` (48, 49) and reaches the first generation load (51).

The walks run the code between the accesses that are not the worker's frame or the pool's words: the call of
`__tls_get_addr` (11), the thread-local stores and load (12, 13, 24), the `lock` steps (27, 39), the `Once` word (31),
the call of `drop_slow` (41), the GOT loads (48, 49), the end (51) and the cold paths (240 `init_current`, 247
`OnceLock::initialize`, 252 the bounds panic, 282 the refcount overflow). The pool's words (region 1, read only) are
read only in `sArr`. So no step of a walk reads or writes any byte but the worker's frame and the pool's two words of
the workers' array.

The leaves:
- `sHead`: from the entry to the call of `__tls_get_addr` (11);
- `sArr`: after the stores, the array's bounds check and the record's address, to `CURRENT`'s load (24) or the panic;
- `sCur`: after it, to the `lock incq` (27) or `init_current` (240);
- `sInc`: after it, to the `Once` word (31) or the overflow (282);
- `sOnce`: after it, to `OnceLock::initialize` (247), the `lock decq` (39) or the GOT load (48);
- `sDec`: after the `lock decq`, to `drop_slow` (41) or the GOT load (48);
- `sDrop`: after `drop_slow` returns, to the GOT load (48);
- `sGot`: after the GOT loads, to the generation load (51).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- At the entry: region 0 the 120 bytes below RSP and the return address. -/
def hEntry : SState := init [128] [(.rsp, .ptr 0 120)]

/-- After the pushes: the frame alone, RSP at its base. -/
def hFrame : SState := init [128] [(.rsp, .ptr 0 0)]

/-- The frame, and the pool's words up to the workers' array (region 1, read only), R14 at the pool. -/
def hPool : SState := { init [128, 592] [(.rsp, .ptr 0 0), (.r14, .ptr 1 0)] with roRegions := [1] }

/-- The cuts. -/
def hCuts : List Nat := [11, 12, 13, 24, 27, 31, 39, 41, 48, 49, 51, 240, 247, 252, 282]

end

set_option Elab.async false

sym_walk sHead := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 0 hEntry
sym_walk sArr := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 14 hPool
sym_walk sCur := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 25 hFrame
sym_walk sInc := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 28 hFrame
sym_walk sOnce := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 32 hFrame
sym_walk sDec := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 40 hFrame
sym_walk sDrop := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 42 hFrame
sym_walk sGot := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 50 hFrame

end ProverAsm.Threads.Start
