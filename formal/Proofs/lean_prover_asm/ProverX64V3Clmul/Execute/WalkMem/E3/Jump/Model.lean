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

/-! ## The reads, and the words in `K` -/

/-- `d`'s read, after `c`'s. -/
abbrev readD (x : Mem T) (ac ad : Nat) : E × Nat × Mem T := (x.read ac).2.2.read ad

/-- `f`'s read, after `c`'s and `d`'s. -/
abbrev readF (x : Mem T) (ac ad af : Nat) : E × Nat × Mem T := (readD x ac ad).2.2.read af

/-- A word in `K`: its upper limbs zero. -/
def InK (v : E) : Prop := v.c1 = 0 ∧ v.c2 = 0

/-- `inK`'s failure: a word with a high limb is not in `K`. -/
theorem inK_error {v : LeanVM.Parameters.E} (h : ¬ (v.c1 = 0 ∧ v.c2 = 0)) :
    inK v = .error (.notInK v) := by
  simp [inK, h]

/-- `inK`'s success: a word in `K` is its low limb. -/
theorem inK_ok {v : LeanVM.Parameters.E} (h : v.c1 = 0 ∧ v.c2 = 0) : inK v = .ok v.c0 := by
  simp [inK, h]

/-- **`c` not in `K`**: `NotInK`. -/
theorem runOp_jump_errC (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) (h : ¬ InK (x.read (r.fp + oc)).1) :
    runOp plan ks x r (.jump oc od of) = .error (.notInK (x.read (r.fp + oc)).1) := by
  rw [runOp_jump_ok plan ks x r oc od of hc hd hf]
  generalize x.read (r.fp + oc) = p at h ⊢
  obtain ⟨vc, n, x1⟩ := p
  simp only [inK_error (show ¬ (vc.c1 = 0 ∧ vc.c2 = 0) from h)]
  rfl

/-- **`d` not in `K`**, `c` in: `NotInK`. -/
theorem runOp_jump_errD (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) (kc : InK (x.read (r.fp + oc)).1)
    (h : ¬ InK (readD x (r.fp + oc) (r.fp + od)).1) :
    runOp plan ks x r (.jump oc od of) =
      .error (.notInK (readD x (r.fp + oc) (r.fp + od)).1) := by
  rw [runOp_jump_ok plan ks x r oc od of hc hd hf]
  generalize x.read (r.fp + oc) = p at kc h ⊢
  obtain ⟨vc, n, x1⟩ := p
  generalize x1.read (r.fp + od) = q at h ⊢
  obtain ⟨vd, n', x2⟩ := q
  simp only [inK_ok (show vc.c1 = 0 ∧ vc.c2 = 0 from kc),
    inK_error (show ¬ (vd.c1 = 0 ∧ vd.c2 = 0) from h)]
  rfl

/-- **`f` not in `K`**, `c` and `d` in: `NotInK`. -/
theorem runOp_jump_errF (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) (kc : InK (x.read (r.fp + oc)).1)
    (kd : InK (readD x (r.fp + oc) (r.fp + od)).1)
    (h : ¬ InK (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1) :
    runOp plan ks x r (.jump oc od of) =
      .error (.notInK (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1) := by
  rw [runOp_jump_ok plan ks x r oc od of hc hd hf]
  generalize x.read (r.fp + oc) = p at kc kd h ⊢
  obtain ⟨vc, n, x1⟩ := p
  generalize x1.read (r.fp + od) = q at kd h ⊢
  obtain ⟨vd, n', x2⟩ := q
  generalize x2.read (r.fp + of) = u at h ⊢
  obtain ⟨vf, n'', x3⟩ := u
  simp only [inK_ok (show vc.c1 = 0 ∧ vc.c2 = 0 from kc), inK_ok (show vd.c1 = 0 ∧ vd.c2 = 0 from kd),
    inK_error (show ¬ (vf.c1 = 0 ∧ vf.c2 = 0) from h)]
  rfl

/-- **The three in `K`**: the branch on `c`'s low limb, from the `Mem` past the reads. -/
theorem runOp_jump_go (hc : r.fp + oc < maxCells) (hd : r.fp + od < maxCells)
    (hf : r.fp + of < maxCells) (kc : InK (x.read (r.fp + oc)).1)
    (kd : InK (readD x (r.fp + oc) (r.fp + od)).1)
    (kf : InK (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1) :
    runOp plan ks x r (.jump oc od of) =
      if (x.read (r.fp + oc)).1.c0 ≠ 0 then (do
        let (pc, x) ← (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).2.2.gLogOr
          (readD x (r.fp + oc) (r.fp + od)).1.c0 plan.prog.size
          (.notAGPower (readD x (r.fp + oc) (r.fp + od)).1.c0)
        let (fp, x) ← x.gLogOr (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1.c0 maxCells
          (.notAGPower (readF x (r.fp + oc) (r.fp + od) (r.fp + of)).1.c0)
        pure (x, { r with pc, fp }, ks))
      else pure ((readF x (r.fp + oc) (r.fp + od) (r.fp + of)).2.2, { r with pc := r.pc + 1 }, ks) := by
  rw [runOp_jump_ok plan ks x r oc od of hc hd hf]
  generalize x.read (r.fp + oc) = p at kc kd kf ⊢
  obtain ⟨vc, n, x1⟩ := p
  generalize x1.read (r.fp + od) = q at kd kf ⊢
  obtain ⟨vd, n', x2⟩ := q
  generalize x2.read (r.fp + of) = u at kf ⊢
  obtain ⟨vf, n'', x3⟩ := u
  simp only [inK_ok (show vc.c1 = 0 ∧ vc.c2 = 0 from kc), inK_ok (show vd.c1 = 0 ∧ vd.c2 = 0 from kd),
    inK_ok (show vf.c1 = 0 ∧ vf.c2 = 0 from kf)]
  rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
