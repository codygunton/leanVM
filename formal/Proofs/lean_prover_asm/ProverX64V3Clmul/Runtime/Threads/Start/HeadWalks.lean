module

public import ProverX64V3Clmul.Runtime.Threads.Start.Walks
public import ProverX64V3Clmul.Runtime.Threads.Start.Callees
public import ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks
public import ProverX64V3Clmul.Runtime.Threads.Start.CallSites
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks
import all ProverX64V3Clmul.Runtime.Threads.Start.Callees
import all ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.CallSites

/-!
# The walks of the loop head on a worker's start, from `WORKER_ID`'s store to the first generation load (threads, a
thread's start)

The walks `Start/Walks.lean`, `Start/Callees.lean` and `Start/OnceWalks.lean` leave out, on the one path a new worker
takes: its `Once` word is INCOMPLETE (`3`, `StartRecord.once`), `CURRENT` is its handle's `Thread` (set at
`thread_start`'s 35), so `init_current` (240) is not called.

The pool loop's head (`Closure0Closure1Closure12.code`):
- `sArrW` (14 → `CURRENT`'s load, 24, or the bounds panic, 252): reads the frame and the pool's two words of the
  workers' array (region 1, the 16 bytes at `p + 576`, read only; R14 576 below them), not the pool's other words;
- `sOnce3` (32, EAX the `Once` word `3`): to `.LBB576_54` (247) alone;
- `hInit247` (247 → the call of `OnceLock::initialize`, 250): RDI the record (R13), RSI the frame's slot at 24;
- `hdInit250`: that call;
- `cBack0` (34, the frame's word at 24 `0`: the closure took the reference): to the GOT load of `syscall` (48), the
  `lock decq` skipped.

`OnceLock<Thread>::initialize` (`GetOrInitClosure0.code`): `iHead3` (the entry, the `Once` word `3`) to the call of
`Once::call` (16) alone; `iCall16` that call; `iRet18` the return.

Futex `Once::call` (`OnceCall.code`): `oGot14`, `oGot15` the GOT loads of `syscall` and `__errno_location`;
`oCall76` the call of the closure through the handle closure's vtable (`handleVtableLabel`, its slot at 32 holding
`handleClosureLabel`, `ThreadImage`); `oRet95` the return.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- The frame, and the pool's two words of the workers' array (region 1, the 16 bytes at `p + 576`, read only), R14
the pool, 576 below them. -/
def hPoolW : SState :=
  { init [128, 16] [(.rsp, .ptr 0 0), (.r14, .ptr 1 (-576))] with roRegions := [1] }

/-- The frame, EAX the `Once` word `3` (INCOMPLETE). -/
def hOnce3 : SState := init [128] [(.rsp, .ptr 0 0), (.rax, .lit 3)]

/-- The frame, its word at 24 (the reference to the current `Thread`) `0`. -/
def hTaken : SState := hFrame.withKnownBytes 0 24 8 (.lit 0)

/-- At `initialize`'s entry, the record's `Once` word `3`. -/
def iEntry3 : SState := Callees.iEntry.withKnownBytes 1 0 4 (.lit 3)

/-- At `initialize`'s return (18): the frame's 40 bytes below the return address and the return address. -/
def iRetAt : SState := init [48] [(.rsp, .ptr 0 40)]

/-- At `Once::call`'s call of the closure (76): region 0 the frame and the 8 bytes below it, RSP 8 above their base;
region 1 the handle closure's vtable slot (read only, holding the closure), RAX 32 below it. -/
def oVtCall : SState :=
  ({ init [120, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 (-32))] with roRegions := [1] }).withKnownBytes 1 0 8
    (.label ProverAsm.Runtime.handleClosureLabel)

/-- At `Once::call`'s return (95): the frame, RSP at the return address. -/
def oRetAt : SState := init [112] [(.rsp, .ptr 0 104)]

end

set_option Elab.async false

sym_walk sArrW := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 14 hPoolW
sym_walk sOnce3 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 32 hOnce3
sym_walk hInit247 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cCuts 247 hFrame
sym_walk hdInit250 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets (251 :: hOff) 250
  (cPlt 136 8)
sym_walk cBack0 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets hCuts 34 hTaken

sym_walk iHead3 := run ProverX64V3Clmul.Std.GetOrInitClosure0.code ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets
  Callees.iCuts 0 iEntry3
sym_walk iCall16 := run ProverX64V3Clmul.Std.GetOrInitClosure0.code
  ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets [17] 16 (cPlt 56 8)
sym_walk iRet18 := run ProverX64V3Clmul.Std.GetOrInitClosure0.code ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets
  [] 18 iRetAt

sym_walk oGot14 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [15] 14
  (hGot "syscall")
sym_walk oGot15 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [16] 15
  (hGot "__errno_location")
sym_walk oCall76 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [77] 76 oVtCall
sym_walk oRet95 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [] 95 oRetAt


end ProverAsm.Threads.Start
