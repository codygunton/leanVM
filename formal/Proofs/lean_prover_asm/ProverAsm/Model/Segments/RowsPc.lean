module

public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Segments.E3Facts
import ProverAsm.Heavy

/-!
# A segment's rows are at the plan's ops

`segRows_pc`: each row a segment pushes has the pc of one of the plan's ops: `walk` tests it before each
pass (`walkHead`), and the hints keep it.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (Run Plan RHint Op Machine MachineM ResS Fault allocateS runHintS runOpE stepAtE
  walkStepE walkHead ExecError GPowTable WalkState maxSteps walkStepE_of_M passEmit)

section Pc

variable {M : Type} [Machine M]

/-- One step of `pc`: a split, a pure, a throw, or a bind past a value it does not read. -/
local syntax "pc_step" : tactic

local macro_rules | `(tactic| pc_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure rfl
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem allocateS_pc (r : Run) (ptr size : Nat) :
    ResS (fun r' : Run ↦ r'.pc = r.pc) (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; repeat' pc_step

/-- A hint keeps the pc. -/
theorem runHintS_pc (r : Run) (h : RHint) (sid : Nat) :
    ResS (fun r' : Run ↦ r'.pc = r.pc) (runHintS r h sid : MachineM M Run) := by
  unfold runHintS
  cases h <;> repeat' (first | exact allocateS_pc _ _ _ | pc_step)

/-- An instruction's row is at its pc. -/
theorem runOpE_pc (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.pc = UInt32.ofNat r.pc)
      (runOpE plan prog ks r op : MachineM M _) := by
  unfold runOpE
  cases op <;> repeat' pc_step

/-- The hints of a pass keep the pc. -/
public theorem hints_pc : ∀ (hs : List (RHint × Nat)) (r : Run),
    ResS (fun r' : Run ↦ r'.pc = r.pc) (hs.foldlM (fun r (h, sid) ↦ runHintS r h sid) r : MachineM M Run)
  | [], r => ResS.pure rfl
  | x :: hs, r => by
    rw [List.foldlM_cons]
    refine ResS.bind (runHintS_pc r x.1 x.2) fun r1 h1 m r' m' h ↦ ?_
    exact (hints_pc hs r1 m r' m' h).trans h1

theorem stepAtE_pc (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) :
    ResS (fun x : (Run × Array KeccakState) × Trace.Emit ↦ x.2.pc = UInt32.ofNat r.pc)
      (stepAtE plan prog ks r : MachineM M _) := by
  unfold stepAtE
  refine ResS.bind (hints_pc _ r) fun r1 h1 ↦ ResS.bind (ResS.triv _) fun _ _ m x m' h ↦ ?_
  exact (runOpE_pc plan prog ks _ _ m x m' h).trans (congrArg UInt32.ofNat h1)

/-- A pass's row is at its pc. -/
theorem walkStepE_pc {plan : Plan} {prog : LeanIsaProgram} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} {e : Trace.Emit} (h : walkStepE plan prog ks m r = .ok (y, e)) :
    e.pc = UInt32.ofNat r.pc := by
  unfold walkStepE at h
  split at h
  · cases h
  rcases hst : stepAtE plan prog ks r m with err | ⟨⟨⟨r1, ks1⟩, e1⟩, m1⟩
  · rw [hst] at h; cases h
  rw [hst] at h
  cases h
  exact stepAtE_pc plan prog ks r m _ m1 hst

end Pc

/-- **A segment's rows are at the plan's ops.** -/
public theorem segRows_pc {T : Type} [GPowTable T] [SharedGPowTable T] {plan : Plan} {prog : LeanIsaProgram}
    (hpos : 0 < plan.prog.size) {stop : Stop} {x : WalkState T × SegOut} {rs : List Execute.PassRow}
    (h : SegRows plan prog stop x rs) : ∀ r ∈ rs, r.emit.pc.toNat < plan.prog.size := by
  induction h with
  | done => exact fun _ h ↦ absurd h List.not_mem_nil
  | @next s t rs' hh _ hst _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨y', hw, -, -⟩ := segStep_eq hst
      have he := walkStepE_pc (walkStepE_of_M (prog := prog) hw)
      show (passEmit plan prog s.2.2.2 (toSegMem s) s.2.1).pc.toNat < _
      rw [he, UInt32.toNat_ofNat']
      have hle : s.2.1.pc ≤ plan.prog.size - 1 := by
        have hh : walkHead plan s.2.1 = .ok false := hh
        unfold walkHead at hh
        dsimp only at hh
        split at hh
        · cases hh
        · split at hh
          · cases hh
          · omega
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · exact ih r hr

#guard_axioms segRows_pc

end ProverAsm.Model.Segments
