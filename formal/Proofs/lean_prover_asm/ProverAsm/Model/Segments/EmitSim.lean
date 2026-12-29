module

public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Execute.EmitM
import ProverAsm.Heavy

/-!
# A simulation keeps the emits

`walkStepE_sim`: under a simulation (`Simulates`), the simulating pass pushes the row of the simulated pass's emit.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open scoped SimTac

@[expose] public section

/-! ## A simulation keeps the emits -/

section EmitSim

variable {M N : Type} [Machine M] [Machine N] {Esc : N → Prop} {R : M → N → Prop}
  (hS : Simulates Esc R)
include hS

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic| first
  | with_reducible_and_instances exact putCountedS_sim hS _ _
  | with_reducible_and_instances exact gLogOrS_sim hS _ _ maxCells_le_maxIndex
  | with_reducible_and_instances exact gLogOrS_sim hS _ _ hsz
  | with_reducible_and_instances exact runHintS_sim hS _ _ _ _ _
  | with_reducible_and_instances exact runArithS_sim hS _ _ _ _ _ _ _
  | with_reducible_and_instances exact keccakReadsS_sim hS _)

theorem keccakWriteE_sim (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    SimS Esc R Eq (keccakWriteE base flags output : MachineM M (Vector UInt64 4))
      (keccakWriteE base flags output) := by
  unfold keccakWriteE; sim

set_option hygiene false in
local macro_rules | `(tactic| sim_step) => `(tactic|
  with_reducible_and_instances exact keccakWriteE_sim hS _ _ _)

/-- **An instruction's emit, simulated**: from a shifted run and Keccak steps with a prefix, the
simulating instruction pushes the simulated one's row. -/
theorem runOpE_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (op : Op) :
    SimS Esc R (fun x y ↦ x = ((y.1.1.shift d bc, pre ++ y.1.2), y.2))
      (runOpE plan prog (pre ++ ks) (r.shift d bc) op : MachineM M _)
      (runOpE plan prog ks r op) := by
  unfold runOpE; cases op <;> sim
  -- `KECCAK` appends its lanes after the prefix.
  exact SimS.pure (by simp only [Array.append_push])

/-- **A step's emit past the checks, simulated** (`stepAtS_sim` with the emit). -/
theorem stepAtE_sim (d : Nat) (bc : Nat → Nat) (pre : Array KeccakState) {plan : Plan}
    (hsz : plan.prog.size ≤ maxIndex) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    SimS Esc R (fun x y ↦ x = ((y.1.1.shift d bc, pre ++ y.1.2), y.2))
      (stepAtE plan prog (pre ++ ks) (r.shift d bc) : MachineM M _)
      (stepAtE plan prog ks r) := by
  unfold stepAtE
  have hfold : ∀ (l : List (RHint × Nat)) (r : Run),
      SimS Esc R (fun r0 r1 ↦ r0 = r1.shift d bc)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) (r.shift d bc) : MachineM M Run)
        (l.foldlM (fun r (h, sid) ↦ runHintS r h sid) r) := by
    intro l
    induction l with
    | nil => intro r; exact SimS.pure rfl
    | cons x l ih =>
      intro r
      rw [List.foldlM_cons, List.foldlM_cons]
      exact SimS.bind (runHintS_sim hS d bc r x.1 x.2) (fun _ _ h ↦ h ▸ ih _) fun b ↦ ⟨_, rfl⟩
  rw [Run.shift_pc]
  refine SimS.bind (hfold _ r) (fun r0 r1 h ↦ ?_) fun b ↦ ⟨_, rfl⟩
  subst h
  refine SimS.bind (SimS.gGrowS hS _) (fun _ _ _ ↦ ?_) fun b ↦ ⟨b, rfl⟩
  refine SimS.congr_left ?_ (runOpE_sim hS d bc pre hsz prog ks _ _)
  dsimp only [Run.shift]
  refine congrArg (fun r ↦ runOpE plan prog (pre ++ ks) r plan.prog[r.pc]!) ?_
  simp only [Run.mk.injEq, true_and]
  funext i
  split <;> omega

/-- **A pass's emit, simulated**: where the simulated pass pushes the row of emit `e`, the
simulating pass, from a shifted run, pushes the row of `e` too (`walkStepM_sim` with the emit). -/
theorem walkStepE_sim {plan : Plan} {prog : LeanIsaProgram} {ks ks' : Array KeccakState} {m : M}
    {n n' : N} {r r' : Run} {e : Trace.Emit} {d : Nat} {bc : Nat → Nat} {pre : Array KeccakState}
    (hsz : plan.prog.size ≤ maxIndex) (h : R m n)
    (hs : walkStepE plan prog ks n r = .ok ((n', r', ks'), e)) (hlim : d + r.steps < maxSteps) :
    Esc n' ∨ ∃ m', walkStepE plan prog (pre ++ ks) m (r.shift d bc) =
      .ok ((m', r'.shift d bc, pre ++ ks'), e) ∧ R m' n' := by
  unfold walkStepE at hs
  split at hs
  · cases hs
  rcases hst : stepAtE plan prog ks r n with err | ⟨⟨⟨r1, ks1⟩, e1⟩, n1⟩
  · rw [hst] at hs; cases hs
  rw [hst] at hs
  cases hs
  rcases (stepAtE_sim hS d bc pre hsz prog ks r).2 m n _ _ h hst with he | ⟨a, m1, hm1, rfl, hr⟩
  · exact .inl he
  refine .inr ⟨m1, ?_, hr⟩
  unfold walkStepE
  have hc : ¬(maxSteps ≤ (r.shift d bc).steps ∨ Machine.abandoned m = true) := by
    rw [hS.abandoned m n h, Run.shift_steps]
    simp only [Bool.false_eq_true, or_false, Nat.not_le]
    exact hlim
  simp only [hc, ↓reduceIte, hm1]
  rfl

end EmitSim

end

end ProverAsm.Model.Execute

#guard_axioms ProverAsm.Model.Execute.walkStepE_sim
