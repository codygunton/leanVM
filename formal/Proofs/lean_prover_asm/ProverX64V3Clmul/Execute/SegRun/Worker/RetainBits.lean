module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Facts
public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms

/-!
# The segment worker: the `retain` loops' bit arithmetic

The values the walks of the `retain` loops (`Worker.Cuts`, nodes 10 to 24) compute, as the model
has them:

- `notGrp_low16`, `mergeGrp_low16`: the group's full-byte mask (ghost 77 after a group's load,
  `VPMOVMSKB` of the 16 control bytes, complemented) has `fullBits t G` in its low 16 bits;
- `ctz32_spec`, `ctz32_eval`, `step79_eval`, `blsr32_low16`: the iterator's step: `tzcnt` of the
  mask is the group's next full bucket, ghost 79 is `-5 j`, and `x & (x - 1)` clears its bit;
- `idx_eval`, `before_eval`: the bucket's index from its end (`(ctrl - end) >> 3` times the
  inverse of 5) and `beforeOf` (`(index - 16) & mask`);
- the `EMPTY` masks of `erase`: `lzcnt`/`tzcnt` give `runBefore`/`runAfter`, and so the byte
  `eraseCtrl` and `growth_left`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty ctrlDeleted)
open ProverX64V3Clmul.Pool.Fixups (byteV movmskB_getLsbD movmsk_cmpeq_getLsbD)

@[expose] public section

/-! ## The group's mask of full buckets -/

/-- `Σ_{j < n, p j} 2 ^ j`: the mask whose bit `j` is `p j`. -/
def sumBits (p : Nat → Prop) [DecidablePred p] (n : Nat) : Nat :=
  ((List.range n).map fun j ↦ if p j then 2 ^ j else 0).sum

theorem sumBits_spec (p : Nat → Prop) [DecidablePred p] (n : Nat) :
    sumBits p n < 2 ^ n ∧ ∀ i, (sumBits p n).testBit i = (decide (i < n) && decide (p i)) := by
  induction n with
  | zero => exact ⟨by simp [sumBits], fun i ↦ by simp [sumBits]⟩
  | succ n ih =>
    obtain ⟨hlt, hbit⟩ := ih
    have hs : sumBits p (n + 1) = 2 ^ n * (if p n then 1 else 0) + sumBits p n := by
      simp only [sumBits, List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      split <;> simp [Nat.add_comm]
    have hb : (if p n then 1 else 0) ≤ 1 := by split <;> decide
    rw [hs]
    refine ⟨?_, fun i ↦ ?_⟩
    · calc 2 ^ n * (if p n then 1 else 0) + sumBits p n
          < 2 ^ n * (if p n then 1 else 0) + 2 ^ n := Nat.add_lt_add_left hlt _
        _ = 2 ^ n * ((if p n then 1 else 0) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (n + 1) := (Nat.pow_succ 2 n).symm
    · rw [Nat.testBit_two_pow_mul_add _ hlt, hbit]
      by_cases hi : i < n
      · simp [hi, show i < n + 1 by omega]
      · by_cases hin : i = n
        · subst hin
          by_cases hp : p i <;> simp [hp]
        · have h0 : (if p n then 1 else 0).testBit (i - n) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega)
              (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i - n)))
          simp [hi, h0, show ¬ i < n + 1 by omega]

theorem fullBits_eq (t : RawTable Nat Cell) (G : Nat) :
    fullBits t G = sumBits (fun j ↦ 16 * G + j ≤ t.mask ∧ t.Full (16 * G + j)) 16 := rfl

/-- **`fullBits`' bits**: bit `j` is set exactly when `j < 16` and bucket `16 G + j` is full. -/
theorem fullBits_testBit (t : RawTable Nat Cell) (G j : Nat) :
    (fullBits t G).testBit j =
      (decide (j < 16) && decide (16 * G + j ≤ t.mask ∧ t.Full (16 * G + j))) := by
  rw [fullBits_eq]
  exact (sumBits_spec _ 16).2 j

theorem fullBits_lt (t : RawTable Nat Cell) (G : Nat) : fullBits t G < 2 ^ 16 :=
  (sumBits_spec _ 16).1

/-- **A full byte of a group is a bucket's**: the group at `16 G ≤ mask` has a full byte `j` only
at a bucket (with fewer than 16 buckets, the bytes past them are `EMPTY`, `trail`). -/
theorem full_le_of_group {K V : Type} {t : RawTable K V} (hs : t.Shape) {G j : Nat}
    (hG : 16 * G ≤ t.mask) (hj : j < 16) (hf : t.Full (16 * G + j)) : 16 * G + j ≤ t.mask := by
  obtain ⟨n, hn⟩ := hs.pow2
  by_contra hgt
  by_cases h16 : 16 ≤ t.mask + 1
  · have hn4 : 4 ≤ n := by
      by_contra h
      have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨k, hk⟩ : 2 ^ 4 ∣ t.mask + 1 := hn ▸ Nat.pow_dvd_pow 2 hn4
    omega
  · have hd := hs.mirror (16 * G + j - (t.mask + 1)) (by omega)
    rw [show t.mask + 1 + (16 * G + j - (t.mask + 1)) = 16 * G + j by omega] at hd
    simp only [RawTable.trail, h16, ↓reduceIte,
      show t.mask + 1 + (16 * G + j - (t.mask + 1)) < 16 by omega] at hd
    rw [RawTable.Full, hd] at hf
    exact absurd hf (by decide)

/-- **A 64-bit value whose low 16 bits are the group's full bytes** has `fullBits` there. -/
theorem low16_eq_fullBits {t : RawTable Nat Cell} (hs : t.Shape) {G : Nat}
    (hG : 16 * G ≤ t.mask) {x : BitVec 64}
    (hx : ∀ j < 16, x.getLsbD j = decide (t.Full (16 * G + j))) :
    x.toNat % 2 ^ 16 = fullBits t G := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, fullBits_testBit]
  by_cases hi : i < 16
  · rw [← BitVec.getLsbD, hx i hi]
    by_cases hf : t.Full (16 * G + i)
    · simp [hi, hf, full_le_of_group hs hG hi hf]
    · simp [hi, hf]
  · simp [hi]

/-- A byte's top bit: set exactly when it is not a full one. -/
theorem testBit7_eq (b : UInt8) : b.toNat.testBit 7 = !decide (b.toNat < 0x80) := by
  have hb := b.toNat_lt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : b.toNat < 0x80
  · rw [Nat.div_eq_of_lt (by simpa using h)]; simp [h]
  · rw [show b.toNat / 2 ^ 7 = 1 by omega]; simp [h]

/-! ## The group's load (`VPMOVMSKB`) -/

section
variable [Kraken.Labels] {env : Env}

/-- Byte `q < 16` of region `r`'s two lanes is memory's. -/
theorem byteV_grp {r q : Nat} (hq : q < 16) :
    byteV env [.load r 0 8, .load r 8 8] q =
      ((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat := by
  have hl : vlaneAt [.load r 0 8, .load r 8 8] (q / 8) = .load r (8 * (q / 8)) 8 := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
  have hb := byteOf_load (env := env) (r := r) (off := 8 * (q / 8)) (n := 8) (t := q % 8)
    (Nat.mod_lt _ (by decide)) le_rfl
  rw [show 8 * (q / 8) + q % 8 = q by omega] at hb
  simp only [byteV, hl, Sym.eval]
  rw [← hb, byteOf, UInt8.toNat_ofNat']

/-- **The group's mask, bit by bit**: bit `q` of `grpMaskS r` is set exactly when `q < 16` and
byte `q` at region `r` is not full. -/
theorem grpMaskS_getLsbD (r q : Nat) :
    ((grpMaskS r).eval env).getLsbD q =
      (decide (q < 16) &&
        !decide (((env.mem0.get? (env.base r + BitVec.ofNat 64 q)).getD 0).toNat < 0x80)) := by
  rw [grpMaskS, movmskB_getLsbD (by decide)]
  by_cases hq : q < 16
  · rw [byteV_grp hq, testBit7_eq]
  · simp [hq]

/-- **The 16 bytes at region `r` are `t`'s control bytes from `p`.** -/
def CtrlAt (env : Env) (r : Nat) (t : RawTable Nat Cell) (p : Nat) : Prop :=
  ∀ j < 16, env.mem0.get? (env.base r + BitVec.ofNat 64 j) = some (t.ctrl (p + j))

omit [Kraken.Labels] in
/-- `replaceLow`'s bits: the low `k` from the new value, the others kept. -/
theorem getLsbD_replaceLow {k : Nat} (hk : k ≤ 64) (x : BitVec 64) (y : BitVec k) {i : Nat}
    (hi : i < 64) : (x.replaceLow y).getLsbD i = if i < k then y.getLsbD i else x.getLsbD i := by
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  have e : ∀ n (a : BitVec n) (b : BitVec k), a.append b = a ++ b := fun _ _ _ ↦ rfl
  rw [e, BitVec.getLsbD_append]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 64 - k by omega, Nat.add_sub_cancel' (show k ≤ i by omega)]

/-- **The complemented mask (`group0` to `headA`/`headB`)** has `fullBits t G` in its low 16
bits. -/
theorem notGrp_low16 {r : Nat} {t : RawTable Nat Cell} {G : Nat} (hs : t.Shape)
    (hG : 16 * G ≤ t.mask) (hm : CtrlAt env r t (16 * G)) :
    ((notGrpS r).eval env).toNat % 2 ^ 16 = fullBits t G := by
  refine low16_eq_fullBits hs hG fun j hj ↦ ?_
  simp only [notGrpS, Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_not, grpMaskS_getLsbD, hm j hj, Option.getD_some, Width.bits]
  simp [hj, show j < 32 by omega, show j < 64 by omega]

/-- **The merged mask (`groupA`, `groupB`)** has `fullBits t G` in its low 16 bits. -/
theorem mergeGrp_low16 {r : Nat} {t : RawTable Nat Cell} {G : Nat} (hs : t.Shape)
    (hG : 16 * G ≤ t.mask) (hm : CtrlAt env r t (16 * G)) :
    ((mergeGrpS r).eval env).toNat % 2 ^ 16 = fullBits t G := by
  refine low16_eq_fullBits hs hG fun j hj ↦ ?_
  have hff : (18446744073709551615 : Nat).testBit j = true := by
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [mergeGrpS, Sym.eval, BinOp.apply]
  rw [getLsbD_replaceLow (by decide) _ _ (by omega)]
  simp only [hj, ↓reduceIte, ext, low, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor,
    grpMaskS_getLsbD, hm j hj, Option.getD_some, Width.bits, BitVec.getLsbD_ofNat, hff]
  simp [show j < 64 by omega]

end

/-! ## The iterator's step -/

/-- **`tzcnt` of 32 bits whose low 16 are not all zero**: the lowest set bit, below 16. -/
theorem ctz32_spec {x : BitVec 64} (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    (x.setWidth 32).ctz.toNat < 16 ∧ x.toNat.testBit (x.setWidth 32).ctz.toNat = true ∧
      ∀ j < (x.setWidth 32).ctz.toNat, x.toNat.testBit j = false := by
  set y := x.setWidth 32
  have hy : ∀ j < 32, y.getLsbD j = x.toNat.testBit j := fun j hj ↦ by
    simp [y, hj, BitVec.testBit_toNat]
  -- Some bit below 16 is set.
  obtain ⟨k, hk16, hk⟩ : ∃ k < 16, x.toNat.testBit k = true := by
    by_contra hno
    push Not at hno
    apply h0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < 16
    · simp [hi, hno i hi]
    · simp [hi]
  have hne : y ≠ 0#32 := by
    intro h
    have := hy k (by omega)
    rw [h, BitVec.getLsbD_zero, hk] at this
    exact absurd this (by decide)
  have hle : y.ctz.toNat ≤ k := by
    by_contra h
    have := BitVec.getLsbD_false_of_lt_ctz (x := y) (i := k) (by omega)
    rw [hy k (by omega), hk] at this
    exact absurd this (by decide)
  have hlow : ∀ j < y.ctz.toNat, x.toNat.testBit j = false := fun j hj ↦ by
    rw [← hy j (by omega)]
    exact BitVec.getLsbD_false_of_lt_ctz hj
  have hset := BitVec.getLsbD_true_ctz_of_ne_zero hne
  rw [hy _ (by omega)] at hset
  exact ⟨by omega, hset, hlow⟩

/-- The value of `tzcnt` of 32 bits. -/
theorem ctz32_apply (x : BitVec 64) :
    UnOp.apply .ctz .W32 x = BitVec.ofNat 64 (x.setWidth 32).ctz.toNat := by
  simp only [UnOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Ghost 79**: `-c + -c * 4 = -(5 c)`, for `c = tzcnt`. -/
theorem step79_apply (c : BitVec 64) :
    BinOp.apply .add .W64 (UnOp.apply .neg .W64 c)
        (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 c) (BitVec.ofNat 64 4)) =
      -(c * 5#64) := by
  simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [show (BitVec.ofNat 64 4) = 4#64 from rfl, BitVec.neg_mul, ← BitVec.sub_eq_add_neg,
    ← BitVec.neg_add]
  congr 1
  rw [show (5#64 : BitVec 64) = 1#64 + 4#64 from rfl, BitVec.mul_add, BitVec.mul_one]

/-- **The bucket's end**: the base plus `-5 j` times 8 is `base - 40 j`. -/
theorem end_apply (base : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 base
        (BinOp.apply .mul .W64 (-(BitVec.ofNat 64 j * 5#64)) (BitVec.ofNat 64 8)) =
      base - BitVec.ofNat 64 (40 * j) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.sub_eq_add_neg, BitVec.neg_mul]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]
  congr 1
  ring

/-- **`x & (x - 1)` on 32 bits** clears the lowest set bit of the low 16. -/
theorem blsr32_low16 {x : BitVec 64} (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    (BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
      x.toNat % 2 ^ 16 &&& (x.toNat % 2 ^ 16 - 1) := by
  set y := x.setWidth 32 with hy
  have hy1 : 1#32 ≤ y := by
    rw [BitVec.le_def, show (1#32).toNat = 1 from rfl, hy, BitVec.toNat_setWidth]
    by_contra h
    apply h0
    rw [← Nat.mod_mod_of_dvd x.toNat (show 2 ^ 16 ∣ 2 ^ 32 by decide),
      show x.toNat % 2 ^ 32 = 0 by omega, Nat.zero_mod]
  have hval : BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1)) =
      (y &&& (y - 1#32)).setWidth 64 := by
    simp only [BinOp.apply, ext, low, Width.bits]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, ← hy]
    rfl
  rw [hval, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub_of_le hy1,
    show (1#32).toNat = 1 from rfl, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]
  have hyR : y.toNat % 2 ^ 16 = x.toNat % 2 ^ 16 := by
    rw [hy, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 32)]
  have hR1 : (y.toNat - 1) % 2 ^ 16 = x.toNat % 2 ^ 16 - 1 := by omega
  rw [← hR1, ← hyR]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  cases decide (k < 16) <;> simp

/-- Bit `j` of `F` with its bits below `n` cleared. -/
theorem testBit_shr_shl (F n j : Nat) :
    (F >>> n <<< n).testBit j = (decide (n ≤ j) && F.testBit j) := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : n ≤ j
  · simp [h, Nat.add_sub_cancel' h]
  · simp [h]

/-- **The iterator's bits from `j0`**: with the mask's low 16 bits `F >>> j0 <<< j0` not zero,
its `tzcnt` `b` is the first set bit of `F` from `j0`, and `x & (x - 1)` leaves `F`'s from
`b + 1`. -/
theorem iter_ctz {x : BitVec 64} {F j0 : Nat}
    (hx : x.toNat % 2 ^ 16 = F >>> j0 <<< j0) (h0 : x.toNat % 2 ^ 16 ≠ 0) :
    let b := (x.setWidth 32).ctz.toNat
    j0 ≤ b ∧ b < 16 ∧ F.testBit b = true ∧ (∀ j', j0 ≤ j' → j' < b → F.testBit j' = false) ∧
      (BinOp.apply .and .W32 x (BinOp.apply .sub .W32 x (BitVec.ofNat 64 1))).toNat % 2 ^ 16 =
        F >>> (b + 1) <<< (b + 1) := by
  intro b
  obtain ⟨hb16, hbit, hlow⟩ := ctz32_spec h0
  -- Bit `j < 16` of `x` is bit `j` of `F` from `j0`.
  have hxF : ∀ j < 16, x.toNat.testBit j = (decide (j0 ≤ j) && F.testBit j) := fun j hj ↦ by
    rw [← testBit_shr_shl, ← hx, Nat.testBit_mod_two_pow]
    simp [hj]
  have hb := hxF b hb16
  rw [hbit] at hb
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
  have hfirst : ∀ j', j0 ≤ j' → j' < b → F.testBit j' = false := fun j' h1 h2 ↦ by
    have := hlow j' h2
    rw [hxF j' (by omega)] at this
    simpa [h1] using this
  refine ⟨hb.1, hb16, hb.2, hfirst, ?_⟩
  rw [blsr32_low16 h0, hx]
  -- `R & (R - 1)` clears `R`'s lowest bit `b`.
  have hR : (F >>> j0 <<< j0).testBit b = true := by rw [testBit_shr_shl]; simp [hb.1, hb.2]
  have hRlow : ∀ j < b, (F >>> j0 <<< j0).testBit j = false := fun j hj ↦ by
    rw [testBit_shr_shl]
    by_cases h1 : j0 ≤ j
    · simp [h1, hfirst j h1 hj]
    · simp [h1]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [ProverX64V3Clmul.Pool.Fixups.testBit_and_sub_one hR hRlow, testBit_shr_shl, testBit_shr_shl]
  by_cases hjb : j < b
  · by_cases h1 : j0 ≤ j
    · simp [h1, hfirst j h1 hjb, show ¬ b + 1 ≤ j by omega]
    · simp [h1, show ¬ b + 1 ≤ j by omega]
  · by_cases hje : j = b
    · subst hje; simp
    · simp [hje, show j0 ≤ j by omega, show b + 1 ≤ j by omega]

/-! ## The bucket's index -/

/-- **The bucket's index**: `((ctrl - end) >> 3) · 0xCCCCCCCCCCCCCCCD` (the inverse of 5 modulo
`2 ^ 64`) is `i` when the bucket's end is `ctrl - 40 i`. -/
theorem idx_apply (ctrl : BitVec 64) {i : Nat} (hi : 40 * i < 2 ^ 63) :
    BinOp.apply .mul .W64
        (BinOp.apply .sar .W64 (BinOp.apply .sub .W64 ctrl (ctrl - BitVec.ofNat 64 (40 * i)))
          (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 14757395258967641293) = BitVec.ofNat 64 i := by
  have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  set y := BitVec.ofNat 64 (40 * i) with hyd
  have hy : y.toNat = 40 * i := by
    rw [hyd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hi h63)
  have hsub : ctrl - (ctrl - y) = y := by
    conv => lhs; arg 1; rw [← BitVec.sub_add_cancel ctrl y]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hmsb : y.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hy]
    calc 2 * (40 * i) < 2 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_succ']
  simp only [BinOp.apply, low_W64, ext_W64, hsub]
  rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (by decide),
    BitVec.sshiftRight_eq_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, hy, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show 40 * i / 2 ^ 3 = 5 * i by omega,
    Nat.mod_eq_of_lt (show 14757395258967641293 < 2 ^ 64 by norm_num),
    show 5 * i * 14757395258967641293 = i + 2 ^ 64 * (4 * i) by ring,
    Nat.add_mul_mod_self_left]

/-- **`beforeOf`**: `(index - 16) & mask`, the mask `2 ^ n - 1`. -/
theorem before_apply {i m n : Nat} (hm : m + 1 = 2 ^ n) (hn : n ≤ 64) :
    BinOp.apply .and .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 18446744073709551600))
        (BitVec.ofNat 64 m) = BitVec.ofNat 64 (RawTable.beforeOf m i) := by
  obtain ⟨P, h64⟩ : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn
  have hBpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hP : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at h64)
  have hm64 : m < 2 ^ 64 := by
    rw [h64]; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hP)
  have hbef : RawTable.beforeOf m i < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hbef,
    Nat.mod_eq_of_lt (show 18446744073709551600 < 2 ^ 64 by decide),
    show m = 2 ^ n - 1 by omega, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ ⟨P, h64⟩, RawTable.beforeOf, Nat.sub_add_cancel Nat.one_le_two_pow]
  -- Both sides are `i` less 16, modulo `2 ^ n`.
  apply Nat.ModEq.add_right_cancel' 16
  unfold Nat.ModEq
  rw [Nat.add_assoc (i % 2 ^ 64), show (18446744073709551600 : Nat) + 16 = 2 ^ 64 from rfl,
    h64, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod,
    show i + 16 * (2 ^ n - 1) + 16 = i + 2 ^ n * 16 by omega, Nat.add_mul_mod_self_left]


/-! ## The walks' values -/

section
variable [Kraken.Labels] {env : Env}

/-- **The iterator's step, as the walks compute it**: from ghost 77 `x`, whose low 16 bits are
`F >>> j0 <<< j0` and not zero, the bucket `b` (the first full one of `F` from `j0`): ghost 79
`-5 b`, the bucket's end `base - 40 b`, and `x & (x - 1)` leaving `F`'s bits from `b + 1`. -/
theorem iter_eval {x : Sym} {F j0 : Nat}
    (hx : (x.eval env).toNat % 2 ^ 16 = F >>> j0 <<< j0) (h0 : (x.eval env).toNat % 2 ^ 16 ≠ 0) :
    ∃ b, j0 ≤ b ∧ b < 16 ∧ F.testBit b = true ∧ (∀ j', j0 ≤ j' → j' < b → F.testBit j' = false) ∧
      (step79S x).eval env = -(BitVec.ofNat 64 b * 5#64) ∧
      (∀ base : Sym, (Sym.bin .add .W64 base (.bin .mul .W64 (step79S x) (.lit 8))).eval env =
        base.eval env - BitVec.ofNat 64 (40 * b)) ∧
      ((blsrS x).eval env).toNat % 2 ^ 16 = F >>> (b + 1) <<< (b + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := iter_ctz hx h0
  have h79 : (step79S x).eval env =
      -(BitVec.ofNat 64 ((x.eval env).setWidth 32).ctz.toNat * 5#64) := by
    simp only [step79S, Sym.eval]
    rw [ctz32_apply, step79_apply]
  refine ⟨_, h1, h2, h3, h4, h79, fun base ↦ ?_, h5⟩
  simp only [Sym.eval]
  rw [h79, end_apply]

/-- **Ghost 88 is the bucket's index** when the bucket's end is `ctrl - 40 i`. -/
theorem idx_eval {e : Sym} {i : Nat} (hi : 40 * i < 2 ^ 63)
    (he : e.eval env = env.vars 61 - BitVec.ofNat 64 (40 * i)) :
    (idxS e).eval env = BitVec.ofNat 64 i := by
  simp only [idxS, Sym.eval, he]
  exact idx_apply _ hi

/-- **Ghost 89 is `beforeOf`**, ghost 62 the mask `2 ^ n - 1`. -/
theorem before_eval {e : Sym} {i m n : Nat} (hi : 40 * i < 2 ^ 63)
    (he : e.eval env = env.vars 61 - BitVec.ofNat 64 (40 * i))
    (hm : m + 1 = 2 ^ n) (hn : n ≤ 64) (h62 : env.vars 62 = BitVec.ofNat 64 m) :
    (beforeS e).eval env = BitVec.ofNat 64 (RawTable.beforeOf m i) := by
  have h := idx_eval (env := env) hi he
  simp only [idxS] at h
  simp only [beforeS, idxS, Sym.eval] at h ⊢
  rw [h, h62]
  exact before_apply hm hn

end

/-! ## `erase`'s `EMPTY` masks -/

/-- **`tzcnt` as a search**: with bit `n` set (or `n` the width), `ctz` is the first set bit
below `n`, or `n`. -/
theorem ctz_eq_find {w : Nat} (y : BitVec w) {n : Nat} (hn : n ≤ w)
    (hbit : n < w → y.getLsbD n = true) :
    y.ctz.toNat = ((List.range n).find? fun j ↦ y.getLsbD j).getD n := by
  have hle : y.ctz.toNat ≤ w := by
    have h := BitVec.clz_le (x := y.reverse)
    rw [← BitVec.ctz_eq_reverse_clz, BitVec.le_def, BitVec.natCast_eq_ofNat,
      BitVec.toNat_ofNat] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  have hset : y.ctz.toNat < w → y.getLsbD y.ctz.toNat = true := fun h ↦ by
    apply BitVec.getLsbD_true_ctz_of_ne_zero
    rw [← BitVec.ctz_lt_iff_ne_zero, BitVec.lt_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt Nat.lt_two_pow_self]
    exact h
  have hlow : ∀ j < y.ctz.toNat, y.getLsbD j = false := fun _ hj ↦
    BitVec.getLsbD_false_of_lt_ctz hj
  rcases Nat.lt_or_ge y.ctz.toNat n with hc | hc
  · rw [ProverX64V3Clmul.Pool.Fixups.find?_range_of_first n _ hc (hset (by omega)) hlow]
    rfl
  · rw [ProverX64V3Clmul.Pool.Fixups.find?_range_none fun j hj ↦ hlow j (by omega)]
    simp only [Option.getD_none]
    by_contra hne
    have := hlow n (by omega)
    rw [hbit (by omega)] at this
    exact absurd this (by decide)

theorem firstOr16_eq (f : Nat → Bool) :
    RawTable.firstOr16 f = ((List.range 16).find? f).getD 16 := rfl

/-- `find?` over a range sees only the range. -/
theorem find?_range_congr {f g : Nat → Bool} {n : Nat} (h : ∀ j < n, f j = g j) :
    (List.range n).find? f = (List.range n).find? g := by
  apply List.find?_congr
  intro j hj
  exact h j (List.mem_range.mp hj)

section
variable [Kraken.Labels] {env : Env}

/-- **The `EMPTY` mask, bit by bit**: bit `q` of `empS r` is set exactly when `q < 16` and byte
`q` at region `r` is `EMPTY`. -/
theorem empS_getLsbD {r : Nat} {t : RawTable Nat Cell} {p : Nat} (hm : CtrlAt env r t p)
    (q : Nat) :
    ((empS r).eval env).getLsbD q = (decide (q < 16) && (t.ctrl (p + q) == ctrlEmpty)) := by
  rw [empS, movmsk_cmpeq_getLsbD]
  by_cases hq : q < 16
  · have hff : byteV env [.lit 18446744073709551615, .lit 18446744073709551615] q = 255 := by
      have hl : vlaneAt [Sym.lit 18446744073709551615, .lit 18446744073709551615] (q / 8) =
          .lit 18446744073709551615 := by
        rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [h, vlaneAt]
      simp only [byteV, hl, Sym.eval]
      have hq8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
      generalize q % 8 = s at hq8
      rw [BitVec.toNat_ofNat]
      revert s
      decide
    rw [hff, byteV_grp hq, hm q hq, Option.getD_some]
    simp only [hq, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, eq_comm, ← UInt8.toNat_inj]
    rfl
  · simp [hq]

omit [Kraken.Labels] in
theorem empS_lt {x : BitVec 64} (hx : ∀ q, 16 ≤ q → x.getLsbD q = false) : x.toNat < 2 ^ 16 :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by rw [BitVec.testBit_toNat]; exact hx i hi

/-- **`leading_zeros`**: the run before bucket `i`, the group before at region `rb`. -/
theorem lz_eval {rb : Nat} {t : RawTable Nat Cell} {i : Nat}
    (hb : CtrlAt env rb t (RawTable.beforeOf t.mask i)) :
    (lzS rb).eval env = BitVec.ofNat 64 (t.runBefore i) := by
  have hE := empS_getLsbD hb
  -- The leading zeros of the 16-bit mask, as a search from its top bit.
  have hclz : (((empS rb).eval env).setWidth 16).clz.toNat = t.runBefore i := by
    rw [BitVec.clz_eq_reverse_ctz, ctz_eq_find _ (le_refl 16) (fun h ↦ absurd h (lt_irrefl _)),
      RawTable.runBefore, firstOr16_eq]
    congr 1
    apply find?_range_congr
    intro e he
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_setWidth, hE]
    simp [he, show 16 - 1 - e < 16 by omega]
  have hrun : t.runBefore i ≤ 16 := by
    rw [← hclz]
    have h := BitVec.clz_le (x := ((empS rb).eval env).setWidth 16)
    rw [BitVec.le_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat] at h
    exact Nat.le_trans h (Nat.mod_le _ _)
  simp only [lzS, Sym.eval, BinOp.apply, UnOp.apply, ext, low, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_replaceLow (by decide) _ _ hj, BitVec.getLsbD_ofNat]
  by_cases hj16 : j < 16
  · simp only [hj16, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and]
    rw [← BitVec.testBit_toNat, hclz]
  · have hlt : t.runBefore i < 2 ^ j := Nat.lt_of_le_of_lt hrun
      (Nat.lt_of_lt_of_le (show 16 < 2 ^ 5 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hj16, ↓reduceIte, hE, Nat.testBit_lt_two_pow hlt]
    simp

/-- **`trailing_zeros`**: the run from bucket `i`, its group at region `ra`. -/
theorem tz_eval {ra : Nat} {t : RawTable Nat Cell} {i : Nat} (ha : CtrlAt env ra t i) :
    (tzS ra).eval env = BitVec.ofNat 64 (t.runAfter i) := by
  have hE := empS_getLsbD ha
  set y : BitVec 32 := ((empS ra).eval env).setWidth 32 ||| (BitVec.ofNat 64 65536).setWidth 32
    with hy
  have hy16 : y.getLsbD 16 = true := by simp [hy]
  have hyj : ∀ j < 16, y.getLsbD j = (t.ctrl (i + j) == ctrlEmpty) := fun j hj ↦ by
    have h0 : (65536 : Nat).testBit j = false := by
      rw [show (65536 : Nat) = 2 ^ 16 from rfl, Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    rw [hy, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, hE,
      BitVec.getLsbD_ofNat, h0]
    simp [hj, show j < 32 by omega]
  have hctz : y.ctz.toNat = t.runAfter i := by
    rw [ctz_eq_find y (by decide) (fun _ ↦ hy16), RawTable.runAfter, firstOr16_eq]
    congr 1
    exact find?_range_congr hyj
  simp only [tzS, Sym.eval, BinOp.apply, UnOp.apply, ext, low, Width.bits]
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, ← hy]
  apply BitVec.eq_of_toNat_eq
  have h := hctz ▸ (BitVec.isLt y.ctz)
  rw [BitVec.toNat_setWidth, hctz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

/-- **The branch**: `EMPTY` exactly when `erase` does not mark the bucket `DELETED`. -/
theorem keep_eval {rb ra : Nat} {t : RawTable Nat Cell} {i : Nat}
    (hb : CtrlAt env rb t (RawTable.beforeOf t.mask i)) (ha : CtrlAt env ra t i) :
    (keepS rb ra).eval env = !t.eraseDel i := by
  have hB : t.runBefore i ≤ 16 := by
    unfold RawTable.runBefore; rw [firstOr16_eq]
    rcases h : (List.range 16).find? _ with _ | j
    · simp
    · simpa using List.mem_range.mp (List.mem_of_find?_eq_some h) |>.le
  have hA : t.runAfter i ≤ 16 := by
    unfold RawTable.runAfter; rw [firstOr16_eq]
    rcases h : (List.range 16).find? _ with _ | j
    · simp
    · simpa using List.mem_range.mp (List.mem_of_find?_eq_some h) |>.le
  simp only [keepS, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, lz_eval hb, tz_eval ha]
  rw [RawTable.eraseDel, BitVec.ult, Bool.eq_iff_iff]
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]
  rw [Nat.mod_eq_of_lt (show t.runBefore i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show t.runAfter i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show t.runBefore i < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t.runAfter i < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show t.runBefore i + t.runAfter i < 2 ^ 32 by omega)]
  omega

/-- **Ghost 93 is `growth_left` after `erase`**. -/
theorem grow_eval {rb ra : Nat} {t : RawTable Nat Cell} {i : Nat} (g : Sym)
    (hb : CtrlAt env rb t (RawTable.beforeOf t.mask i)) (ha : CtrlAt env ra t i) :
    (growS rb ra g).eval env = if t.eraseDel i then g.eval env else g.eval env + 1#64 := by
  simp only [growS, Sym.eval, keep_eval hb ha, BinOp.apply, low_W64, ext_W64]
  cases t.eraseDel i <;> rfl

/-- **Ghost 92's low byte is `eraseCtrl`**. -/
theorem ctrl_eval {rb ra : Nat} {t : RawTable Nat Cell} {i : Nat}
    (hb : CtrlAt env rb t (RawTable.beforeOf t.mask i)) (ha : CtrlAt env ra t i) :
    ((ctrlS rb ra).eval env).setWidth 8 = (t.eraseCtrl i).toBitVec := by
  simp only [ctrlS, Sym.eval, keep_eval hb ha, RawTable.eraseCtrl]
  cases t.eraseDel i <;> rfl

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
