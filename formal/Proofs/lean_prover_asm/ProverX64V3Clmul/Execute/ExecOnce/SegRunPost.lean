module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.ErrIs
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Contract.Prove.ExecuteShared

/-!
# `segments::run`'s postcondition (x86-64)

`segments::run` dispatches, so it may set the pool up, build `TABLE`, and free scratch lines. `SegRunPostShared` says this in the words of `execute_once`'s own
contract: `SharedStep`, for the shared memory `V` (the pool's ready state and `TABLE`), at the real runtime. `threads`: the threads are the same if the
pool was set up at the entry; if not, those of the setup.

A block that is not returned and was not live may be live at the end (`SharedStep.live` says where its bytes come from): the pool's after a setup, the
blocks of `TABLE`, and what a failed run leaks. `SegRunPost` (`ContractTail`) says the same of a dispatch environment that is fixed for the whole call, as
`segments::run`'s own walk has it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Plan ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (walkResBytes ErrAt ErrIs)
open ProverAsm.Contract.Prove.EntryImage (ExecVocab SharedStep HandedOut)

@[expose] public section

/-- **The blocks that a call of `segments::run` may free**: those of its objects, `bl`, and those of the shared memory that a dispatch may. -/
def segRunFrees [Kraken.Labels] (V : ExecVocab) (σ : RtState) (H : BitVec 64 → Prop) (bl : List Region) (m : MachineData) (b : Region) : Prop :=
  b ∈ bl ∨ V.frees σ m.dmem H b

/-- **What a call of `segments::run` leaves of the runtime, the shared memory and the heap**, from `m` with the runtime at `σ` and the shared memory `H`,
to `m'` at `σ'` and `H'`, for the blocks `nb` that it returns:

- `step`: `SharedStep`, the call writing its objects and their blocks (`WalkW`) itself;
- `threads`: the same threads, if the pool was set up at the entry (`ThreadsStep`);
- `topo`: `TOPOLOGY` still has `T` threads;
- `out`, `apart`, `stack`: the returned blocks are handed out (`HandedOut`), pairwise apart, and off the call's stack. -/
structure SegRunStep [Kraken.Labels] (V : ExecVocab) (rt : Runtime) (S : Nat) (σ σ' : RtState) (H H' : BitVec 64 → Prop) (T : Nat)
    (bl nb : List Region) (m m' : MachineData) : Prop where
  step : SharedStep V rt (S + segRunFrame) σ σ' H H' (WalkW m bl) (segRunFrees V σ H bl m) m m'
  threads : ThreadsStep σ σ' m m'
  topo : TopologyAt T m'.dmem
  out : HandedOut σ m (segRunFrees V σ H bl m) σ' H' nb
  apart : Disjoint nb
  stack : ∀ b ∈ nb, ∀ i < b.2, ¬ scratchRet m (S + segRunFrame) (b.1 + BitVec.ofNat 64 i)

/-- **`segments::run`'s postcondition**: `SegRunStep`, for the objects' blocks `bl'` and the error's `eb`; and the model's run `Loops` from `x` ends in
`r`: `Ok(true)` with the objects holding `y`, the rows of the run with segments (`LoopsRows`) and as many bytecode counts as the program has ops;
`Ok(false)` with the objects holding some state for the caller's drop; or an error `e` (`ErrIs`). -/
def SegRunPostShared [Kraken.Labels] (K : MemWalkKit) (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (plan : Plan)
    (prog : LeanIsaProgram) (threads : Nat) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (H' : BitVec 64 → Prop) (bl' eb : List Region), SegRunStep V rt S σ σ' H H' threads bl (bl' ++ eb) m m' ∧
  ∃ r, ProverAsm.Model.Segments.Loops (ProverAsm.Model.Segments.execDriver plan)
      (ProverAsm.Model.Segments.segMachine plan) threads x r ∧
    match r with
    | .ok (some y) => eb = [] ∧
        (∃ rows, ProverAsm.Model.Segments.LoopsRows plan prog threads x y rows ∧
          ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y (es ++ rows.map (·.emit)) bl') ∧
        WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 1 ∧
        WordAt m'.dmem (reg m .rcx + 40#64) 8 plan.prog.size
    | .ok none => eb = [] ∧ (∃ y es', ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y
        (es ++ es') bl') ∧
        WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 0
    | .error e => ErrAt m'.dmem (reg m .rdi) eb ∧ ErrIs m'.dmem (reg m .rdi) e ∧
        RunTaken m'.dmem (reg m .rcx) ∧
        ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
          MemFullAt m'.dmem (reg m .rdx) hm y ∧ VecHdrAt m'.dmem (reg m .r8) hk n ∧
          bl' = hm.blocks y ++ hk.block lanesBytes

end

end ProverX64V3Clmul.Execute.ExecOnce
