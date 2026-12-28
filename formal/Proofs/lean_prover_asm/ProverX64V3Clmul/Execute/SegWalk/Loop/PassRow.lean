module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Model
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Execute.CountBound
public import ProverAsm.Model.Segments.E3Facts

/-!
# The row of a pass of `walk::<Segment>`'s model

- `runOpE_of_S`: an op that steps has an emit (`runOpE`);
- `runOpE_base`: the emit's pc, `fp` and instruction;
- `passEmit_eq`: a pass's emit is its op's, from the state past the hints (`opFrom`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable {plan : Plan} {prog : LeanIsaProgram} {ks ks' : Array KeccakState} {op : Op}
  {m m' m1 : SegMem GPow} {r r' r1 : Run}

/-- **An op that steps has an emit.** -/
theorem runOpE_of_S (h : runOpS plan ks r op m = .ok ((r', ks'), m')) (prog : LeanIsaProgram) :
    ∃ e, runOpE plan prog ks r op m = .ok (((r', ks'), e), m') := by
  rw [← runOpE_fst plan prog, MachineM.map_apply] at h
  rcases hE : runOpE plan prog ks r op m with err | ⟨⟨x, e⟩, y⟩
  · rw [hE] at h; cases h
  · rw [hE] at h; cases h; exact ⟨e, rfl⟩

/-- An emit's pc, `fp` and instruction are its step's. -/
abbrev BaseEmit (prog : LeanIsaProgram) (r : Run) (e : ProverAsm.Model.Trace.Emit) : Prop :=
  e.pc = UInt32.ofNat r.pc ∧ e.fp = UInt32.ofNat r.fp ∧ e.ins = ProverAsm.Model.Trace.insAt prog r.pc

local syntax "emit_step" : tactic

local macro_rules | `(tactic| emit_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure ⟨rfl, rfl, rfl⟩
  | with_reducible exact ResS.pure rfl
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

/-- **An op's emit's pc, `fp` and instruction.** -/
theorem runOpE_base (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (op : Op) : ResS (fun x : (Run × Array KeccakState) × ProverAsm.Model.Trace.Emit ↦
      BaseEmit prog r x.2) (runOpE plan prog ks r op : MachineM (SegMem GPow) _) := by
  unfold runOpE
  cases op <;> dsimp only <;> repeat' emit_step

/-- **The cells `JUMP`'s emit names.** -/
theorem runOpE_jump (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (oc od of : Nat) : ResS (fun x : (Run × Array KeccakState) × ProverAsm.Model.Trace.Emit ↦
      x.2.cells = [r.fp + oc, r.fp + od, r.fp + of])
      (runOpE plan prog ks r (.jump oc od of) : MachineM (SegMem GPow) _) := by
  unfold runOpE
  dsimp only
  repeat' emit_step

/-- **A pass's emit**: its op's, run from the state past the hints. -/
theorem passEmit_eq (hlim : r.steps < maxSteps) (hab : m.seg.abandoned = false)
    (hf : (plan.hintsAt r.pc).foldlM hintStepS r m = .ok (r1, m1))
    {e : ProverAsm.Model.Trace.Emit}
    (he : runOpE plan prog ks (opFrom m1 r1).2 plan.prog[r1.pc]! (opFrom m1 r1).1 =
      .ok (((r', ks'), e), m')) :
    passEmit plan prog ks m r = e := by
  have hst : stepAtE (M := SegMem GPow) plan prog ks r m = .ok (((r', ks'), e), m') := by
    unfold stepAtE
    simp only [MachineM.bind_apply]
    erw [hf]
    simp only [Except.bind, Machine.gGrowS]
    exact he
  have hn : ¬ (maxSteps ≤ r.steps ∨ Machine.abandoned m = true) := by
    rintro (h | h)
    · omega
    · change m.seg.abandoned = true at h
      rw [hab] at h; cases h
  unfold passEmit walkStepE
  rw [ite_eq_right hn, hst]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
