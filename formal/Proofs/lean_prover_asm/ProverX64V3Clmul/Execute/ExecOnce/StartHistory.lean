module

public import ProverX64V3Clmul.Execute.ExecOnce.CallPath
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# The pool's history at the build's start, in one call of `cpu::prove` (x86-64)

The shared memory's state at 118 (`AtBuildStart.state`) has the history of `POOL` since the call: a pool that is set up at the call is set up at 118.

- **`uninit_of_start`**: if `POOL` is not set up at 118, it was not set up at the call;
- **`CallPath.at_start`**: what is known at the build's start (`Y`) gives more there (`Y'`), with this fact. So a premise on the ends of `POOL`'s setup in the build is needed only where the pool is not set up at the call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off S kp ke k ks kw c p q P : Nat} {Block : Type} {Et Ef Ep : MachineState → Prop} {Hm : DataMem → BitVec 64 → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop}
  {Y Y' : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m : MachineData} {y : WalkState GPow} {es : List Emit} {tp : Bool}

/-- **`POOL` is not set up at the call `m`, if it is not at the build's start `m1`.** -/
theorem uninit_of_start [ProverAsm.Model.End.Repr.CallShape] {e : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block)} {lanes : ProverAsm.Model.Orch.Blocks} {ρ : Nat} {σL σB : RtState} {d m1 : MachineData} {HL M : BitVec 64 → Prop} {a : BuildArgs}
    (h : BuildStartFrom b tb off program bl e lanes ebl kbl ρ σ H0 m σL d σB HL a M m1) (hu : PoolUninit m1.dmem) : PoolUninit m.dmem :=
  Classical.byContradiction fun hn ↦ by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 (show (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ m).Sh.At σB m1.dmem HL from h.args.state.1.1)
    exact (hv.thr.2 hn).2 hu

/-- `EndFrom` with more at the build's start. -/
theorem EndFrom.at_start [ProverAsm.Model.End.Repr.CallShape] {e : Nat} (hY : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M → Y' z σB pi hold a M)
    (h : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m tp y es P ebl kbl q e) : EndFrom r Block kp ke b tb off H0 X Y' x σ program bl m tp y es P ebl kbl q e := by
  cases h with
  | built at69 fits order pc args own known ready entry => exact .built at69 fits order pc args own known (hY (uninit_of_start args) ready) entry
  | large at69 large order entry pc range own error ret after => exact .large at69 large order entry pc range own error ret after
  | unwritten reads fails order entry error ret after => exact .unwritten reads fails order entry error ret after

/-- `After23` with more at the build's start. -/
theorem After23.at_start [ProverAsm.Model.End.Repr.CallShape] (hY : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M → Y' z σB pi hold a M)
    (h : After23 r Block Et Ep kp ke b tb off H0 X Y x σ program bl m y es P ebl kbl p) : After23 r Block Et Ep kp ke b tb off H0 X Y' x σ program bl m y es P ebl kbl p := by
  cases h with
  | ends order end_ first clean cell => exact .ends order (end_.at_start hY) first clean cell
  | layoutStop order at69 after stop first before => exact .layoutStop order at69 after stop first before
  | stopped order stop first before => exact .stopped order stop first before

/-- **`CallPath` with more at the build's start**: from `Y` there, and from the pool's history since the call. -/
theorem CallPath.at_start [ProverAsm.Model.End.Repr.CallShape] (hY : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (PoolUninit (r z).data.dmem → PoolUninit m.dmem) → Y z σB pi hold a M → Y' z σB pi hold a M)
    (h : CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y x σ program bl m c) : CallPath r Block Et Ef Ep kp ke k ks kw b tb off S Hm X Y' x σ program bl m c := by
  cases h with
  | published serial chain clean pages at23 ends => exact .published serial chain clean pages at23 (ends.at_start hY)
  | stopped serial stop first before order chain => exact .stopped serial stop first before order chain
  | failed fails run allowed exact_ chain clean at23 order ret first cell after => exact .failed fails run allowed exact_ chain clean at23 order ret first cell after
  | failedLate fails run chain clean at23 order stop first before => exact .failedLate fails run chain clean at23 order stop first before
  | failedStop fails run stop first before order chain => exact .failedStop fails run stop first before order chain
  | frame large fails order clean ret after => exact .frame large fails order clean ret after
  | frameStop large fails order stop first before => exact .frameStop large fails order stop first before

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.uninit_of_start
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.CallPath.at_start
