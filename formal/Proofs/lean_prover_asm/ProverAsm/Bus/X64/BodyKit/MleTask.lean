module

public import ProverAsm.Contract.Commit.MleEvalTask
public import ProverAsm.Runtime.X64.FailStop
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
import ProverX64V3Clmul.Mle.MleEval.Task.Spec
import ProverAsm.Heavy

/-!
# A direct call of `mle_eval`

`MleTaskSpec`: `mle_eval` on any thread returns as its contract says, or one of its allocations was refused: the run is at `handle_error` with a layout. `MleEvalTaskSpec` has the same without the layout.
`mle_task_spec`: from the placed code and the allocator's contracts.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre MleEvalTaskPost mleEvalLabel)
open ProverX64V3Clmul.Mle.MleEval.Task ProverX64V3Clmul.Mle.SerialRun
open ProverX64V3Clmul.Runtime (malloc_hole posix_memalign_hole free_hole)

/-- **`mle_eval` on any thread returns, or an allocation of it was refused.** -/
@[expose] public def MleTaskSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ table point m, MleEvalTaskPre rt S σ table point m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MleEvalTaskPost rt S σ table point m st.data) ∨ FailStop st) ⟨m, Kraken.label! mleEvalLabel⟩

/-- **`MleTaskSpec` from the placed code**, with `Sc` bytes of stack for the allocator. -/
public theorem mle_task_spec [Host] {rt : Runtime} {S Sc ke kp kl kf kd : Nat} (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke) (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl) (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf) (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hmal : MallocSpec rt Sc) (hpm : PosixMemalignSpec rt Sc) (hfree : FreeSpec rt Sc) (hS : 464 + Sc ≤ S) : MleTaskSpec rt S := by
  intro σ table point m hpre
  have h : Eventually (step1 Host.exe) (TGoal (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) S (ProverX64V3Clmul.Runtime.withHole σ m.dmem) table point m FailStop) ⟨m, Kraken.label! mleEvalLabel⟩ :=
    (task_fn (heap_seq (malloc_hole hmal) (posix_memalign_hole hpm) (free_hole hfree)) hpe hpp hpl hpf hpd hS (pre_withHole hpre)
      ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ _ _ ↦ trivial⟩).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, hs, h⟩ ↦ h.seq.mono fun _ he ↦ .inr (mleSites_exit hs he)
  exact h.mono fun st hst ↦ hst.imp_left fun h ↦ ⟨h.1, h.2.1, post_of_hole h.2.2⟩

#guard_axioms mle_task_spec

end ProverAsm.Bus.X64.BodyKit
