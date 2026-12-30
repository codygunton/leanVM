module

public import ProverAsm.Model.Segments.PassCounts
public import ProverAsm.Heavy

/-!
# A segment's rows are inside the program

`segRows_pc`: each row a segment's walk pushes has its pc below the program's size. A row is
pushed only where the loop's head says go on (`walkHead … = .ok false`, so the pc is not past
`size - 1`), and its emit's pc is the run's (`walkStepM_passEmit_pc`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open Machine

@[expose] public section

/-- **Where the loop goes on, the pc is not past the last slot.** -/
theorem walkHead_pc_le {plan : Plan} {r : Run} (h : walkHead plan r = .ok false) :
    r.pc ≤ plan.prog.size - 1 := by
  unfold walkHead at h
  dsimp only at h
  split_ifs at h <;> omega

/-- The hints of a pass keep the pc. -/
theorem hints_pc {M : Type} [Machine M] (hs : List (RHint × Nat)) (r : Run) :
    ResS (fun r' : Run ↦ r'.pc = r.pc) (hs.foldlM (fun r (h, sid) ↦ runHintS r h sid) r : MachineM M Run) :=
  ResS.foldlM (M := M) (E' := fun r : Run ↦ r.pc) (f := fun (r : Run) (x : RHint × Nat) ↦ runHintS r x.1 x.2)
    (fun r x m a m' h ↦ (runHintS_bc r x.1 x.2 m a m' h).2) hs r

/-- **A pass that succeeds emits at its run's pc.** -/
theorem walkStepM_passEmit_pc {M : Type} [Machine M] {plan : Plan} (prog : LeanIsaProgram)
    {ks : Array KeccakState} {m : M} {r : Run} {y : M × Run × Array KeccakState}
    (h : walkStepM plan ks m r = .ok y) :
    (passEmit plan prog ks m r).pc = UInt32.ofNat r.pc := by
  have hE := walkStepE_of_M (prog := prog) h
  generalize passEmit plan prog ks m r = e at hE ⊢
  unfold walkStepE at hE
  split at hE
  · cases hE
  split at hE
  · cases hE
  rename_i r' ks' e' m' hs
  cases hE
  have hR : ResS (fun y : (Run × Array KeccakState) × Trace.Emit ↦ y.2.pc = UInt32.ofNat r.pc)
      (stepAtE plan prog ks r : MachineM M ((Run × Array KeccakState) × Trace.Emit)) := by
    unfold stepAtE
    refine ResS.bind (P := fun r1 ↦ r1.pc = r.pc) ?_
      fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ ↦ ?_
    · exact ResS.foldlM (M := M) (E' := fun r : Run ↦ r.pc)
        (f := fun (r : Run) (x : RHint × Nat) ↦ runHintS r x.1 x.2)
        (fun r x m a m' h ↦ (runHintS_bc r x.1 x.2 m a m' h).2) (plan.hintsAt r.pc) r
    · intro m a m' h
      exact (runOpE_bc plan prog ks _ _ m a m' h).2.trans (by rw [h1])
  exact hR m _ m' hs

end

end ProverAsm.Model.Execute

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan PassRow GPowTable passEmit walkHead walkHead_pc_le
  walkStepM_passEmit_pc)

@[expose] public section

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A segment's rows are at most the last slot**, with no side condition. -/
theorem segRows_pc_le {plan : Plan} {prog : LeanIsaProgram} {stop : Stop}
    {x : WalkState T × SegOut} {rs : List PassRow} (hrs : SegRows plan prog stop x rs) :
    ∀ r ∈ rs, r.emit.pc.toNat ≤ plan.prog.size - 1 := by
  induction hrs with
  | done _ => intro r hr; cases hr
  | @next s t rs hh _ hst _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨y', hw', -, -⟩ := segStep_eq hst
      show (passEmit plan prog s.2.2.2 (toSegMem s) s.2.1).pc.toNat ≤ _
      rw [walkStepM_passEmit_pc prog hw', UInt32.toNat_ofNat']
      exact (Nat.mod_le _ _).trans (walkHead_pc_le hh)
    · exact ih r hr

/-- **A segment's rows are inside the program.** -/
theorem segRows_pc {plan : Plan} {prog : LeanIsaProgram} {stop : Stop}
    {x : WalkState T × SegOut} {rs : List PassRow} (hpos : 0 < plan.prog.size)
    (hrs : SegRows plan prog stop x rs) : ∀ r ∈ rs, r.emit.pc.toNat < plan.prog.size :=
  fun r hr ↦ by have := segRows_pc_le hrs r hr; omega

end

end ProverAsm.Model.Segments

#guard_axioms ProverAsm.Model.Execute.walkHead_pc_le
#guard_axioms ProverAsm.Model.Execute.walkStepM_passEmit_pc
#guard_axioms ProverAsm.Model.Segments.segRows_pc_le
#guard_axioms ProverAsm.Model.Segments.segRows_pc
