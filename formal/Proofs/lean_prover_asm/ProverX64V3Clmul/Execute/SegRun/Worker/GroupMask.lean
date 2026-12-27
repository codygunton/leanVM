module

public import ProverX64V3Clmul.Pool.Fixups.Mask
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainSyms

/-!
# A control group's mask of full buckets

The bit arithmetic of a hash table's iteration by groups of 16 control bytes, as the pinned code computes it: the mask of
the top bits (`grpMaskS_getLsbD`), its complement on the low 16 bits (`getLsbD_replaceLow`), the next set bit
(`ctz32_spec`) and its removal (`iter_ctz`), the group's end (`cond_ne16`, `cond_merge16`); and the positions of a sorted
list below a bound (`get_filter_lt`, `filter_lt_eq`, `filter_lt_succ`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.Fixups (byteV movmskB_getLsbD)

@[expose] public section

/-! ## The mask -/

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

/-- A byte's top bit: set exactly when it is not a full one. -/
theorem testBit7_eq (b : UInt8) : b.toNat.testBit 7 = !decide (b.toNat < 0x80) := by
  have hb := b.toNat_lt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : b.toNat < 0x80
  · rw [Nat.div_eq_of_lt (by simpa using h)]; simp [h]
  · rw [show b.toNat / 2 ^ 7 = 1 by omega]; simp [h]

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

end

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
    · rw [hje, decide_eq_false (show ¬ b + 1 ≤ b by omega)]; simp
    · simp [hje, show j0 ≤ j by omega, show b + 1 ≤ j by omega]

/-! ## The conditions -/

section
variable {E : Env}

/-- The low 16 bits of a word, `low .W16`, as a number. -/
theorem low16_toNat (x : BitVec 64) : (low .W16 x).toNat = x.toNat % 2 ^ 16 :=
  BitVec.toNat_setWidth _ _

theorem low_ext16 (z : BitVec 16) : low .W16 (ext .W16 z) = z := by
  apply BitVec.eq_of_toNat_eq
  show ((z.setWidth 64).setWidth 16).toNat = z.toNat
  have := z.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show z.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt this]

theorem low16_zero (x : BitVec 64) :
    low .W16 x = low .W16 (BitVec.ofNat 64 0) ↔ x.toNat % 2 ^ 16 = 0 := by
  rw [← BitVec.toNat_inj, low16_toNat, low16_toNat]
  simp

variable [Kraken.Labels]

/-- **`test r16, r16`; `jne`**: the low 16 bits of `x` are not zero. -/
theorem cond_ne16 {x : Sym} {bb : Bool}
    (h : (SBool.not (.cmp .eq .W16 (.bin .and .W16 x x) (.lit 0))).eval E = bb) :
    (x.eval E).toNat % 2 ^ 16 ≠ 0 ↔ bb = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, BitVec.and_self, low_ext16]
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← BitVec.toNat_inj, low16_toNat,
    low16_toNat]
  simp

/-- **`xor r16, -1`; `je`**: the merged mask's low 16 bits are zero. -/
theorem cond_merge16 {X : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W16 (.bin .xor .W16 X (.lit 18446744073709551615)) (.lit 0)).eval E = bb) :
    ((Sym.bin .merge .W16 X (.bin .xor .W16 X (.lit 18446744073709551615))).eval E).toNat %
      2 ^ 16 = 0 ↔ bb = true := by
  have hlow : ∀ (x : BitVec 64) (y : BitVec 16), (x.replaceLow y).toNat % 2 ^ 16 = y.toNat :=
    fun x y ↦ by
      have : (x.replaceLow y).setWidth 16 = y := BitVec.eq_of_getLsbD_eq fun i hi ↦ by
        rw [BitVec.getLsbD_setWidth, getLsbD_replaceLow (by decide) _ _ (by omega)]
        simp [hi]
      rw [← BitVec.toNat_setWidth, this]
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]
  rw [hlow, low16_toNat, beq_iff_eq, ← BitVec.toNat_inj, low16_toNat, low16_toNat]
  simp

end

/-! ## Positions -/

section
variable {L : List Nat}

/-- **The element of a sorted list with `v` elements below it is its `v`-th.** -/
theorem get_filter_lt (hs : L.Pairwise (· < ·)) {i : Nat} (hi : i ∈ L) :
    L[(L.filter (· < i)).length]? = some i := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [List.pairwise_cons] at hs
    rcases Nat.lt_trichotomy a i with h | rfl | h
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons,
        List.getElem?_cons_succ]
      exact ih hs.2 ((List.mem_cons.mp hi).resolve_left (by omega))
    · rw [List.filter_cons_of_neg (by simp), List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simpa using Nat.le_of_lt (hs.1 x hx)]
      rfl
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact absurd (hs.1 i hi) (by omega)

/-- **No element in `[a, b)`**: as many elements below `b` as below `a`. -/
theorem filter_lt_eq {a b : Nat} (hab : a ≤ b) (h : ∀ x ∈ L, ¬(a ≤ x ∧ x < b)) :
    L.filter (· < b) = L.filter (· < a) :=
  List.filter_congr fun x hx ↦ by
    have := h x hx
    by_cases hxa : x < a
    · simp [hxa, Nat.lt_of_lt_of_le hxa hab]
    · simp only [hxa, decide_false, decide_eq_false_iff_not]; omega

/-- **One more element below `i + 1`**, `i` in the list. -/
theorem filter_lt_succ {i : Nat} (hi : i ∈ L) (hnd : L.Nodup) :
    (L.filter (· < i + 1)).length = (L.filter (· < i)).length + 1 := by
  induction L with
  | nil => cases hi
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp),
        List.length_cons]
      congr 1
      exact congrArg List.length (List.filter_congr fun x hx ↦ by
        have : x ≠ i := fun h ↦ hnd.1 (h ▸ hx)
        simp only [decide_eq_decide]
        omega)
    · have ih' := ih hi' hnd.2
      by_cases ha : a < i
      · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simpa using ha),
          List.length_cons, List.length_cons, ih']
      · have hai : a ≠ i := fun h ↦ hnd.1 (h ▸ hi')
        rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simpa using ha),
          ih']

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
