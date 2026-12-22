module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model

/-!
# The model's `Jump` step

`runOp`'s `Op::Jump { oc, od, of }` (`ProverAsm.Model.Execute.Model`) in the order the handler
takes its checks: the three cells `fp + oc`, `fp + od`, `fp + of` against `MAX_CELLS`
(`runOp_jump_oomC`, `runOp_jump_oomD`, `runOp_jump_oomF`), then, the three in range, the reads, each
word in `K`, and the branch (`runOp_jump_ok`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

variable {T : Type} [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
  (oc od of : Nat)

/-- **The condition's cell out of range**: `OutOfMemory`. -/
theorem runOp_jump_oomC (h : maxCells ≤ r.fp + oc) :
    runOp plan ks x r (.jump oc od of) = .error .outOfMemory := by
  simp only [runOp, cellAt_of_ge h]
  rfl

/-- **The target's cell out of range**, the condition's in: `OutOfMemory`. -/
theorem runOp_jump_oomD (hc : r.fp + oc < maxCells) (h : maxCells ≤ r.fp + od) :
    runOp plan ks x r (.jump oc od of) = .error .outOfMemory := by
  simp only [runOp, cellAt_of_lt hc, cellAt_of_ge h]
  rfl

/-- **The frame's cell out of range**, the others in: `OutOfMemory`. -/
theorem runOp_jump_oomF (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (h : maxCells ≤ r.fp + of) : runOp plan ks x r (.jump oc od of) = .error .outOfMemory := by
  simp only [runOp, cellAt_of_lt hc, cellAt_of_lt hd, cellAt_of_ge h]
  rfl

/-- **The three cells in range**: the three reads, each word in `K`, then the branch. -/
theorem runOp_jump_ok (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) :
    runOp plan ks x r (.jump oc od of) = (do
      let (vc, _, x) := x.read (r.fp + oc)
      let c ← inK vc
      let (vd, _, x) := x.read (r.fp + od)
      let d ← inK vd
      let (vf, _, x) := x.read (r.fp + of)
      let f ← inK vf
      if c ≠ 0 then
        let (pc, x) ← x.gLogOr d plan.prog.size (.notAGPower d)
        let (fp, x) ← x.gLogOr f maxCells (.notAGPower f)
        pure (x, { r with pc, fp }, ks)
      else pure (x, { r with pc := r.pc + 1 }, ks)) := by
  simp only [runOp, cellAt_of_lt hc, cellAt_of_lt hd, cellAt_of_lt hf]
  rfl

/-- `inK`'s failure: a word with a high limb is not in `K`. -/
theorem inK_error {v : LeanVM.Parameters.E} (h : ¬ (v.c1 = 0 ∧ v.c2 = 0)) :
    inK v = .error (.notInK v) := by
  simp [inK, h, throw, throwThe, MonadExceptOf.throw]
  rfl

/-- `inK`'s success: a word in `K` is its low limb. -/
theorem inK_ok {v : LeanVM.Parameters.E} (h : v.c1 = 0 ∧ v.c2 = 0) : inK v = .ok v.c0 := by
  simp [inK, h]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
