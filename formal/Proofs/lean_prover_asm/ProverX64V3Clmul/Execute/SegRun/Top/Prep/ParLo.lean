module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpKeep
public import ProverX64V3Clmul.Execute.SegRun.Own.Result
public import ProverX64V3Clmul.Execute.LoopEnv
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverAsm.Model.Segments.E1

/-!
# `segments::run`'s dispatch's preparation (x86-64): `par_lo`

`par_lo` (`segments.rs:296`) is the least start of the two ranges `Prediction::own` returned
(`own32`: frames, then heaps) that are not empty. The code at `1880` tests each range on the
result's two 8-byte words (ghosts `50`, `51`) and stores an `Option<u32>` (its tag and value, ghosts
`59`, `60`).

- `OwnG o x y`: the words `x`, `y` hold the four `u32` `o`;
- `parLo32 o`: the least start, `u32::MAX` if both ranges are empty;
- `ParG v x y`: the tag `x` and value `y` read as `v` (`ParLoAt`'s two cases);
- `parG_none`, `parG_some`: the values the walk stores (`tagS`, `loS`, `minS`) where the first range
  is empty and where it is not;
- `parLo32_eq`: `parLo32` of `own32` is the model's `parLo`, where the predicted starts fit a
  `u32`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Segments (Prediction Arg parLo bounds bounds_getD)
open ProverX64V3Clmul.Execute.SegRun (own32 own32_eq)

@[expose] public section

/-- **The two words `x`, `y` hold the four `u32` `o`**, in order. -/
def OwnG (o : List Nat) (x y : BitVec 64) : Prop :=
  x.toNat = o.getD 0 0 + 2 ^ 32 * o.getD 1 0 ∧ y.toNat = o.getD 2 0 + 2 ^ 32 * o.getD 3 0 ∧
    ∀ i < 4, o.getD i 0 < 2 ^ 32

/-- **`par_lo`'s value** (read as `unwrap_or(u32::MAX)`) from `Prediction::own`'s four `u32`: the
least start of the ranges that are not empty. -/
def parLo32 (o : List Nat) : Nat :=
  if o.getD 0 0 < o.getD 1 0 then
    if o.getD 2 0 < o.getD 3 0 then min (o.getD 0 0) (o.getD 2 0) else o.getD 0 0
  else if o.getD 2 0 < o.getD 3 0 then o.getD 2 0 else 2 ^ 32 - 1

/-- **The `Option<u32>` of tag `x` and value `y`** (their low `u32`s) reads as `v`. -/
def ParG (v : Nat) (x y : BitVec 64) : Prop :=
  (x.toNat % 2 ^ 32 = 1 ∧ y.toNat % 2 ^ 32 = v) ∨ (x.toNat % 2 ^ 32 ≠ 1 ∧ v = 2 ^ 32 - 1)

/-- Ghost `j`'s low `u32`. -/
def loS (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- Ghost `j`'s high `u32`. -/
def hiS (j : Nat) : Sym := .un (.bytes 4 4) .W64 (.var j)

/-- Ghost `j`'s range is not empty. -/
def rngS (j : Nat) : SBool := .cmp .ult .W32 (loS j) (hiS j)

/-- The tag where the frames' range is empty: whether the heaps' is not. -/
def tagS : Sym := .un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (rngS 51) (.lit 1) (.lit 0)))

/-- The value where the frames' range is not empty. -/
def minS : Sym :=
  .un .trunc .W32 (.ite (.not (rngS 51)) (loS 50)
    (.un .trunc .W32 (.ite (.cmp .ult .W32 (loS 50) (loS 51)) (loS 50) (loS 51))))

end

public section

/-- A word's high four bytes. -/
theorem bytesHi_toNat (x : BitVec 64) :
    (UnOp.apply (.bytes 4 4) .W64 x).toNat = x.toNat / 2 ^ 32 := by
  have h : x.toNat / 2 ^ 32 < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le x.isLt (by norm_num))
  show (BitVec.ofNat 64 (x.toNat / 2 ^ 32 % 2 ^ 32)).toNat = _
  rw [Nat.mod_eq_of_lt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by norm_num))]

/-- A 32-bit truncation keeps the low `u32`. -/
theorem trunc32_mod (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).toNat % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  rw [LoopEnv.trunc32_eval, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_mod]

section
variable [Kraken.Labels] {E : Env}

/-- A ghost's low `u32`. -/
theorem loS_toNat {j a b : Nat} (hx : (E.vars j).toNat = a + 2 ^ 32 * b) (ha : a < 2 ^ 32) :
    ((loS j).eval E).toNat = a := by
  show (UnOp.apply (.bytes 0 4) .W64 (E.vars j)).toNat = a
  rw [Merge.bytes4_toNat, hx]
  omega

/-- **A range's test**: `a < b`. -/
theorem rngS_eval {j a b : Nat} (hx : (E.vars j).toNat = a + 2 ^ 32 * b) (ha : a < 2 ^ 32) :
    (rngS j).eval E = decide (a < b) := by
  have e1 : (UnOp.apply (.bytes 0 4) .W64 (E.vars j)).toNat % 2 ^ 32 = a := by
    rw [Merge.bytes4_toNat, hx]; omega
  have e2 : (UnOp.apply (.bytes 4 4) .W64 (E.vars j)).toNat % 2 ^ 32 = b := by
    rw [bytesHi_toNat, hx]; omega
  show CmpOp.apply .ult .W32 (UnOp.apply (.bytes 0 4) .W64 (E.vars j))
    (UnOp.apply (.bytes 4 4) .W64 (E.vars j)) = _
  rw [LoopEnv.ult32_apply, e1, e2]

variable {o : List Nat}

/-- **`par_lo` where the frames' range is empty** (`wOwn`'s leaves `0`, `1`). -/
theorem parG_none (hO : OwnG o (E.vars 50) (E.vars 51))
    (hc : (SBool.not (rngS 50)).eval E = true) :
    ParG (parLo32 o) (tagS.eval E) ((loS 51).eval E) := by
  obtain ⟨hx, hy, hlt⟩ := hO
  have h1 : ¬ o.getD 0 0 < o.getD 1 0 := fun h ↦ by
    have hc' : (!(rngS 50).eval E) = true := hc
    rw [rngS_eval hx (hlt 0 (by decide)), decide_eq_true h] at hc'
    exact absurd hc' (by decide)
  have hv := loS_toNat hy (hlt 2 (by decide))
  have h2 := hlt 2 (by decide)
  have ht : tagS.eval E = UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
      (if (rngS 51).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) := rfl
  rw [rngS_eval hy (hlt 2 (by decide))] at ht
  unfold ParG parLo32
  rw [ite_eq_right h1, hv]
  by_cases h : o.getD 2 0 < o.getD 3 0
  · rw [ite_eq_left h]
    refine .inl ⟨?_, Nat.mod_eq_of_lt h2⟩
    rw [ht, decide_eq_true h]
    decide
  · rw [ite_eq_right h]
    refine .inr ⟨?_, rfl⟩
    rw [ht, decide_eq_false h]
    decide

/-- **`par_lo` where the frames' range is not empty** (`wOwn`'s leaves `2`, `3`). -/
theorem parG_some (hO : OwnG o (E.vars 50) (E.vars 51))
    (hc : (SBool.not (rngS 50)).eval E = false) :
    ParG (parLo32 o) ((Sym.lit 1).eval E) (minS.eval E) := by
  obtain ⟨hx, hy, hlt⟩ := hO
  have l0 := hlt 0 (by decide)
  have l2 := hlt 2 (by decide)
  have h1 : o.getD 0 0 < o.getD 1 0 := Classical.byContradiction fun h ↦ by
    have hc' : (!(rngS 50).eval E) = false := hc
    rw [rngS_eval hx l0, decide_eq_false h] at hc'
    exact absurd hc' (by decide)
  have e0 := loS_toNat hx l0
  have e2 := loS_toNat hy l2
  have ec : CmpOp.apply .ult .W32 ((loS 50).eval E) ((loS 51).eval E) =
      decide (o.getD 0 0 < o.getD 2 0) := by
    rw [LoopEnv.ult32_apply, e0, e2, Nat.mod_eq_of_lt l0, Nat.mod_eq_of_lt l2]
  have hm : minS.eval E = UnOp.apply .trunc .W32 (if (!(rngS 51).eval E) = true
      then (loS 50).eval E else UnOp.apply .trunc .W32
        (if CmpOp.apply .ult .W32 ((loS 50).eval E) ((loS 51).eval E) = true
          then (loS 50).eval E else (loS 51).eval E)) := rfl
  rw [rngS_eval hy l2, ec] at hm
  unfold ParG parLo32
  rw [ite_eq_left h1, hm, trunc32_mod]
  refine .inl ⟨show (BitVec.ofNat 64 1).toNat % 2 ^ 32 = 1 by decide, ?_⟩
  by_cases h : o.getD 2 0 < o.getD 3 0
  · rw [ite_eq_left h, decide_eq_true h, ite_eq_right (show ¬ (!true) = true by decide),
      trunc32_mod]
    by_cases h' : o.getD 0 0 < o.getD 2 0
    · rw [decide_eq_true h', ite_eq_left (show true = true from rfl), e0, Nat.mod_eq_of_lt l0]
      omega
    · rw [decide_eq_false h', ite_eq_right (show ¬ false = true by decide), e2, Nat.mod_eq_of_lt l2]
      omega
  · rw [ite_eq_right h, decide_eq_false h, ite_eq_left (show (!false) = true by decide), e0,
      Nat.mod_eq_of_lt l0]

end

/-- The least start of the ranges `a0..b0`, `a1..b1` that are not empty, else `z`. -/
theorem minStart_eq (a0 b0 a1 b1 z : Nat) :
    (if a0 < b0 then if a1 < b1 then min a0 a1 else a0 else if a1 < b1 then a1 else z) =
      ((([(a0, b0), (a1, b1)] : List (Nat × Nat)).filter fun r ↦ r.1 < r.2).map (·.1)).min?.getD
        z := by
  by_cases h0 : a0 < b0 <;> by_cases h1 : a1 < b1
  · have e : (([(a0, b0), (a1, b1)] : List (Nat × Nat)).filter fun r ↦ r.1 < r.2) =
        [(a0, b0), (a1, b1)] := by simp [h0, h1]
    rw [e, ite_eq_left h0, ite_eq_left h1]
    rfl
  · have e : (([(a0, b0), (a1, b1)] : List (Nat × Nat)).filter fun r ↦ r.1 < r.2) =
        [(a0, b0)] := by simp [h0, h1]
    rw [e, ite_eq_left h0, ite_eq_right h1]
    rfl
  · have e : (([(a0, b0), (a1, b1)] : List (Nat × Nat)).filter fun r ↦ r.1 < r.2) =
        [(a1, b1)] := by simp [h0, h1]
    rw [e, ite_eq_right h0, ite_eq_left h1]
    rfl
  · have e : (([(a0, b0), (a1, b1)] : List (Nat × Nat)).filter fun r ↦ r.1 < r.2) = [] := by
      simp [h0, h1]
    rw [e, ite_eq_right h0, ite_eq_right h1]
    rfl

/-- **`par_lo` is the model's `parLo`**, where the predicted starts of the first and the last bound
fit a `u32` (`own32_eq`'s hypotheses). -/
theorem parLo32_eq (p : Prediction Arg) (n segs : Nat)
    (hfa : (p.start ((bounds n segs).getD 0 0)).fp < 2 ^ 32)
    (hfb : (p.start ((bounds n segs).getD segs 0)).fp < 2 ^ 32)
    (hna : (p.start ((bounds n segs).getD 0 0)).nextFree < 2 ^ 32)
    (hnb : (p.start ((bounds n segs).getD segs 0)).nextFree < 2 ^ 32) :
    parLo32 (own32 p ((bounds n segs).getD 0 0) ((bounds n segs).getD segs 0)) =
      parLo p (bounds n segs) := by
  have ha : (bounds n segs).headD 0 = (bounds n segs).getD 0 0 := List.headD_eq_getD
  have hb : (bounds n segs).getLastD 0 = (bounds n segs).getD segs 0 := by
    rw [bounds_getD (Nat.le_refl _)]
    simp [bounds, List.getLastD_eq_getLast?, List.getLast?_range]
  rw [own32_eq p _ _ hfa hfb hna hnb]
  show _ = ((([(max (p.start ((bounds n segs).headD 0)).fp ProverAsm.Model.Segments.low,
        max (p.start ((bounds n segs).getLastD 0)).fp ProverAsm.Model.Segments.low),
      (max (p.start ((bounds n segs).headD 0)).nextFree ProverAsm.Model.Segments.low,
        max (p.start ((bounds n segs).getLastD 0)).nextFree ProverAsm.Model.Segments.low)] :
      List (Nat × Nat)).filter fun r ↦ r.1 < r.2).map (·.1)).min?.getD (2 ^ 32 - 1)
  rw [ha, hb]
  generalize max (p.start ((bounds n segs).getD 0 0)).fp ProverAsm.Model.Segments.low = a0
  generalize max (p.start ((bounds n segs).getD segs 0)).fp ProverAsm.Model.Segments.low = b0
  generalize max (p.start ((bounds n segs).getD 0 0)).nextFree ProverAsm.Model.Segments.low = a1
  generalize max (p.start ((bounds n segs).getD segs 0)).nextFree ProverAsm.Model.Segments.low = b1
  exact minStart_eq a0 b0 a1 b1 _

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
