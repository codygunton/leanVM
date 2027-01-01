module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverAsm.Statement.Runtime

/-!
# The walks of `thread_start` (threads, a thread's start)

`thread_start` (`ThreadStart.code`, std's `Thread::new::thread_start`) is the function `pthread_create` starts a
worker at, RDI the `Box<ThreadInit>` (its `Thread` handle at 0, the closure's data at 8, its vtable at 16). Directive 0
is its label, 1-7 the prologue (`pushq %rbp`, `movq %rsp, %rbp`, four pushes, `subq $32, %rsp`): the frame is 80 bytes
below the return address, RBP 8 below it. It takes a reference to the handle (`lock incq`, 9), sets `CURRENT` (15, 35)
and the thread's id (18, 85) in its thread-local storage, registers `DTORS` (24, 86; `LazyKey::lazy_init` at 90 where
it is not set yet; `pthread_setspecific` at 29, 93), names the thread (the name at `24(%r15)`, `memcpy`, `pthread_self`
and `pthread_setname_np`: 37 to 56), drops the reference (60, `drop_slow` at 63), frees the box (66), calls the
closure through its vtable (68), frees the closure's data when its size is not zero (69, 72), drops the
stack-overflow handler (74) and returns (82). The stops: a bad reference count (`ud2`, 99), a `CURRENT` already set or
another id (104, `write_all` then `abort`), `pthread_setspecific`'s failure (97, `key::unix::fail`).

The walks run the code between the accesses that are not the frame (the box, the handle's words, the thread-local
words, `DTORS`, the vtable) and the calls; each of those accesses is stepped alone, its bytes the only region. No walk
is stuck, so no other instruction reaches memory outside the frame. The call through the vtable is stepped alone too
(`call68`): its `call_once` slot is taken to hold the shim (`Closure0Closure1Shim`), which `Start/Call68.lean` takes
from the image (`ThreadImage`).
-/

namespace ProverAsm.Threads.Start.ThreadStart

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Runtime

@[expose] public section

/-- At the entry: region 0 the 80 bytes below RSP and the return address. -/
def tEntry : SState := init [88] [(.rsp, .ptr 0 80)]

/-- After the prologue: the frame, RSP 8 into it and RBP 72. -/
def tFr : SState := init [88] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72)]

/-- The frame with its 16-byte aligned words at 8 and 24 (`-64(%rbp)`, `-48(%rbp)`, which `vmovaps` reads and writes): at the
entry RSP is 8 modulo 16 (System V), so the return address is at an offset 8 modulo 16 and the frame's base too. -/
def tFrA : SState := init [88] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72)] [] [alignFactAt 0 8 16, alignFactAt 0 24 16]

/-- At a read of the box through `r`: its 24 bytes alone. -/
def tBox (r : Reg64) : SState := { init [24] [(r, .ptr 0 0)] with roRegions := [0] }

/-- At an access of the handle's `ArcInner` through R15: its count, weak count and the `Thread`'s id, name and
length (40 bytes). -/
def tArc : SState := init [40] [(.r15, .ptr 0 0)]

/-- At a read of the handle's `Thread` words that never change (its id, name and the name's length, the 24 bytes
16 past R15), read only: R15 is the region's base less 16. -/
def tArcRo : SState := { init [24] [(.r15, .ptr 0 (-16))] with roRegions := [0] }

/-- At a thread-local access: the `n` bytes at RAX plus the `@DTPOFF` operand `l` alone. -/
def tTls (l : Label) (n : Nat) : SState := init [n] [] [] [] [(.bin .add .W64 (.reg .rax) (.label l), 0, 0)]

/-- At a store through RAX, its address computed before (a thread-local word): the word alone. -/
def tAt : SState := init [8] [(.rax, .ptr 0 0)]

/-- The `@DTPOFF` operand of std's thread id `ID`. -/
def idDtpoffLabel : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@DTPOFF"

/-- std's static `DTORS` key. -/
def dtorsLabel : Label := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

/-- At the load of `DTORS`: its word alone, read only. -/
def tDtors : SState := { init [8] [] [(dtorsLabel, 0)] with roRegions := [0] }

/-- At the closure's vtable's size word (`8(%r12)`): the vtable's first 32 bytes, read only. -/
def tVt : SState := { init [32] [(.r12, .ptr 0 0)] with roRegions := [0] }

/-- At the call through the vtable (`callq *24(%r12)`): the vtable's first 32 bytes, read only, its `call_once` slot
holding the worker closure's shim (`startCallLabel`, the shim's entry: `shim_label`); region 1 the frame, where the
call pushes its return address. `Start/Call68.lean` takes the slot from the image. -/
def tVtCall : SState :=
  ({ init [32, 88] [(.r12, .ptr 0 0), (.rsp, .ptr 1 8)] with roRegions := [0] }).withKnownBytes 0 24 8
    (.label ProverAsm.Runtime.startCallLabel)

/-- The cuts: the accesses off the frame, the calls, the return and the stops. -/
def tCuts : List Nat :=
  [8, 9, 14, 15, 18, 19, 24, 29, 35, 36, 37, 40, 49, 53, 56, 58, 59, 60, 62, 63, 66, 68, 69, 72, 74, 82, 85, 86, 90,
    93, 97, 99, 104]

/-- The directives where the box is no longer live (`BoxLive`): 67 to 82 (after its `free` at 66, to the return) and
98 on (the stops and the code after them; the code has 136 directives). The walks before the free cut there too. That
changes none of their leaves but the stops' (the `ud2` and the abort now end at their labels 98 and 100, before any
step there), so each of their steps stands at a directive up to 66 or from 83 to 97. -/
def tOff : List Nat := List.range' 67 16 ++ List.range' 98 38

/-- The cuts of the walks before the box's `free`: `tCuts` and `tOff`. -/
def tCutsB : List Nat := tCuts ++ tOff

end

set_option Elab.async false

/-! The code between the cuts. -/

sym_walk wHead := run ThreadStart.code ThreadStart.jumpTargets tCutsB 0 tEntry
sym_walk wInc := run ThreadStart.code ThreadStart.jumpTargets tCutsB 10 tFr
sym_walk wCur := run ThreadStart.code ThreadStart.jumpTargets tCutsB 16 tFr
sym_walk wId := run ThreadStart.code ThreadStart.jumpTargets tCutsB 20 tFr
sym_walk wKey := run ThreadStart.code ThreadStart.jumpTargets tCutsB 25 tFr
sym_walk wSpec := run ThreadStart.code ThreadStart.jumpTargets tCutsB 30 tFr
sym_walk wName := run ThreadStart.code ThreadStart.jumpTargets tCutsB 38 tFr
sym_walk wCopy := run ThreadStart.code ThreadStart.jumpTargets tCutsB 41 tFrA
sym_walk wSelf := run ThreadStart.code ThreadStart.jumpTargets tCutsB 50 tFrA
sym_walk wSetn := run ThreadStart.code ThreadStart.jumpTargets tCutsB 54 tFr
sym_walk wNamed := run ThreadStart.code ThreadStart.jumpTargets tCutsB 57 tFr
sym_walk wDrop := run ThreadStart.code ThreadStart.jumpTargets tCutsB 61 tFr
sym_walk wFree := run ThreadStart.code ThreadStart.jumpTargets tCutsB 64 tFr
sym_walk wClos := run ThreadStart.code ThreadStart.jumpTargets tCuts 67 tFr
sym_walk wAfter := run ThreadStart.code ThreadStart.jumpTargets tCuts 70 tFr
sym_walk wFree2 := run ThreadStart.code ThreadStart.jumpTargets tCuts 73 tFr
sym_walk wEnd := run ThreadStart.code ThreadStart.jumpTargets tCuts 75 tFr
sym_walk wKey2 := run ThreadStart.code ThreadStart.jumpTargets tCutsB 87 tFr
sym_walk wLazy := run ThreadStart.code ThreadStart.jumpTargets tCutsB 91 tFr
sym_walk wSpec2 := run ThreadStart.code ThreadStart.jumpTargets tCutsB 94 tFr

/-! The accesses at the cuts, each one instruction. Those before the box's `free` cut at `tOff` too. -/

sym_walk box8 := run ThreadStart.code ThreadStart.jumpTargets (9 :: tOff) 8 (tBox .rdi)
sym_walk inc9 := run ThreadStart.code ThreadStart.jumpTargets [10] 9 tArc
sym_walk tls15 := run ThreadStart.code ThreadStart.jumpTargets (16 :: tOff) 15
  (tTls ProverAsm.Runtime.currentDtpoffLabel 8)
sym_walk tls18 := run ThreadStart.code ThreadStart.jumpTargets (19 :: tOff) 18 (tTls idDtpoffLabel 8)
sym_walk id19 := run ThreadStart.code ThreadStart.jumpTargets [20] 19 tArc
sym_walk dtors24 := run ThreadStart.code ThreadStart.jumpTargets [25] 24 tDtors
sym_walk cur35 := run ThreadStart.code ThreadStart.jumpTargets (36 :: tOff) 35 tAt
sym_walk box36 := run ThreadStart.code ThreadStart.jumpTargets (37 :: tOff) 36 (tBox .rbx)
sym_walk name37 := run ThreadStart.code ThreadStart.jumpTargets [38] 37 tArc
sym_walk len40 := run ThreadStart.code ThreadStart.jumpTargets [41] 40 tArc
sym_walk idRo19 := run ThreadStart.code ThreadStart.jumpTargets (20 :: tOff) 19 tArcRo
sym_walk nameRo37 := run ThreadStart.code ThreadStart.jumpTargets (38 :: tOff) 37 tArcRo
sym_walk lenRo40 := run ThreadStart.code ThreadStart.jumpTargets (41 :: tOff) 40 tArcRo
sym_walk box58 := run ThreadStart.code ThreadStart.jumpTargets (59 :: tOff) 58 (tBox .rbx)
sym_walk box59 := run ThreadStart.code ThreadStart.jumpTargets (60 :: tOff) 59 (tBox .rbx)
sym_walk dec60 := run ThreadStart.code ThreadStart.jumpTargets [61] 60 tArc
sym_walk box62 := run ThreadStart.code ThreadStart.jumpTargets (63 :: tOff) 62 (tBox .rbx)
sym_walk vt69 := run ThreadStart.code ThreadStart.jumpTargets [70] 69 tVt
sym_walk call68 := run ThreadStart.code ThreadStart.jumpTargets [69] 68 tVtCall
sym_walk id85 := run ThreadStart.code ThreadStart.jumpTargets (86 :: tOff) 85 tAt
sym_walk dtors86 := run ThreadStart.code ThreadStart.jumpTargets [87] 86 tDtors

end ProverAsm.Threads.Start.ThreadStart
