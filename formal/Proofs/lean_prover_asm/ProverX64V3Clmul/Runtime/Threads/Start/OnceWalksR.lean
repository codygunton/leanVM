module

public import ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks
public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
public import Elf.X64.Sym.Cfg.AccRo
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.AccRo
import all ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.Callees
import all ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks

/-!
# The walks of the `Once` path that keep the record's `Once` word (threads, a thread's start)

`Start/OnceWalks.lean` and `Start/HeadWalks.lean` walk `OnceLock::initialize` and futex `Once::call` with the record's
`Once` word a writable region. Each step of such a walk may write the word, as far as the walk says. Only two steps
write it: `Once::call`'s `lock cmpxchgl` (30, INCOMPLETE `3` to RUNNING `1`) and its `xchgl` (78, COMPLETE `0`). The
walks here are the same walks with the word read only (`runRo`), cut at those two steps, so every step of them keeps
the word (`Start/OnceMem.lean`):

- `iHead3R`: `initialize` from its entry to its call of `Once::call`;
- `oHeadR`, `oJmpR`: `Once::call`'s prologue and its jump to the state's loop;
- `oLoopA`: from the state's loop (20, R12 and the word `3`) to the `lock cmpxchgl` (30);
- `cxS`: the state after the `lock cmpxchgl` (the word `1`, ZF set), a step of its own (`oneStep`);
- `oLoopB`: from there (31) to the closure's call (76);
- `oAfterA`: after the closure returns (77, the `OnceState` word `0`, the `Once` word `1`) to the `xchgl` (78);
- `xgS`: the state after the `xchgl` (the word `0`, EAX its old value `1`), a step of its own;
- `oAfterB`: from there (79) to the return (95), no waiter queued.
-/

namespace ProverAsm.Threads.Start.Once

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- In `Once::call` after the prologue at the state's loop: `oFr`, R12 INCOMPLETE `3` and the word `3`. -/
def oFr3 : SState :=
  (init [112, 4] [(.rsp, .ptr 0 0), (.rbp, .ptr 0 96), (.rbx, .ptr 1 0), (.r12, .lit 3)]).withKnownBytes 1 0 4 (.lit 3)

/-- After the closure returns (77): `oFr`, the `OnceState` word at 32 `0` and the `Once` word RUNNING `1`. -/
def oFr77 : SState := (oFr.withKnownBytes 0 32 4 (.lit 0)).withKnownBytes 1 0 4 (.lit 1)

end

set_option Elab.async false

sym_walk iHead3R := runRo ProverX64V3Clmul.Std.GetOrInitClosure0.code
  ProverX64V3Clmul.Std.GetOrInitClosure0.jumpTargets Callees.iCuts 0 iEntry3 [1]
sym_walk oHeadR := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 0 oEntry [1]
sym_walk oJmpR := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 16 oFr [1]
sym_walk oLoopA := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets (30 :: oCuts) 20
  oFr3 [1]
sym_walk oAfterA := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets
  (78 :: oCuts) 77 oFr77 [1]

@[expose] public section

/-- The state after the `lock cmpxchgl` (30) from `oLoopA`'s leaf. -/
def cxS : SState :=
  match ProverX64V3Clmul.Isa.OnceCall.code[30]? with
  | some d => ((stepD d oLoopA.S0).map (·.1)).getD oFr
  | none => oFr

/-- The state after the `xchgl` (78) from `oAfterA`'s leaf. -/
def xgS : SState :=
  match ProverX64V3Clmul.Isa.OnceCall.code[78]? with
  | some d => ((stepD d oAfterA.S0).map (·.1)).getD oFr
  | none => oFr

end

sym_walk oLoopB := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 31 cxS [1]
sym_walk oAfterB := runRo ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets oCuts 79 xgS [1]

public section

/-- The `lock cmpxchgl` is one step from `oLoopA`'s leaf to `cxS`. -/
theorem cx_one : ProverAsm.Threads.DrainWalk.oneStep ProverX64V3Clmul.Isa.OnceCall.code 30 oLoopA.S0 cxS = true := by
  decide +kernel

/-- The `xchgl` is one step from `oAfterA`'s leaf to `xgS`. -/
theorem xg_one : ProverAsm.Threads.DrainWalk.oneStep ProverX64V3Clmul.Isa.OnceCall.code 78 oAfterA.S0 xgS = true := by
  decide +kernel

end

end ProverAsm.Threads.Start.Once
