module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas
public import Elf.X64.Sym.ReplaceLow
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.X64.Topology.HashSet.Values

/-!
# The bucket count of `reserve_rehash`

The code sizes the new table for `x` entries, one more than the old one holds:

- `x < 15` (`smallS`): `4` buckets below `4`, else `8 + (x & 8)`;
- `x ≥ 15` (`bigS`): `next_power_of_two(x · 8 / 7)`, the division by the multiply-high by `M7`
  (`⌈2^67 / 7⌉ - 2^64`), the power by `bsr` of the quotient less one and a shift of all ones.

It checks `x ≤ 2^61 - 1` before, and that the block's size does not overflow after; so there are at most `2^58` buckets.
`bOk_big` and `bOk_small` are the counts' facts (`BOk`), `capB_eq` the `growth_left` the code writes, `sizeS_eq` the
block's size.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Commit.X64 ProverAsm.Runtime.HashTable

@[expose] public section
/-! ## The symbolic values -/

/-- The multiply-high constant of the division by `7`: `⌈2^67 / 7⌉ - 2^64`. -/
abbrev M7 : Nat := 2635249153387078803

/-- `x · 8`. -/
def yS (x : Sym) : Sym := .bin .shl .W64 x (.lit 3)

/-- `x · 8 · M7 / 2^64`. -/
def hS (x : Sym) : Sym := .bin .mulhi .W64 (yS x) (.lit M7)

/-- `x · 8 / 7`. -/
def tS (x : Sym) : Sym :=
  .bin .shr .W64 (.bin .add .W64 (hS x) (.bin .shr .W64 (.bin .sub .W64 (yS x) (hS x)) (.lit 1))) (.lit 2)

/-- The quotient less one. -/
def uS (x : Sym) : Sym := .bin .sub .W64 (tS x) (.lit 1)

/-- `bsr` of the quotient less one (RCX kept, `M7`, where it is zero). -/
def cS (x : Sym) : Sym := .ite (.cmp .eq .W64 (uS x) (.lit 0)) (.lit M7) (.un .bsr .W64 (uS x))

/-- All ones shifted right by `63 - bsr`: the power of two less one. -/
def rS (x : Sym) : Sym := .bin .shr .W64 (.lit 18446744073709551615) (.un .not .W32 (cS x))

/-- The bucket count for `x ≥ 15`. -/
def bigS (x : Sym) : Sym := .bin .add .W64 (rS x) (.lit 1)

/-- The bucket count for `x < 15`. -/
def smallS (x : Sym) : Sym :=
  .ite (SBool.cmp .ult .W64 x (.lit 4)).not
    (.bin .add .W64 (.lit 8) (.bin .and .W32 (.un .trunc .W32 x) (.lit 8))) (.lit 4)

/-- `bucket_mask_to_capacity(b - 1)` as the code computes it. -/
def capS (b : Sym) : Sym :=
  .ite (.cmp .ult .W64 b (.lit 9)) (.bin .add .W64 b (.lit 18446744073709551615))
    (.bin .sub .W64 (.bin .and .W64 b (.lit 18446744073709551608)) (.bin .shr .W64 b (.lit 3)))

/-! ## Their values -/

/-- `yS`'s value. -/
def yB (x : BitVec 64) : BitVec 64 := BinOp.apply .shl .W64 x (BitVec.ofNat 64 3)

/-- `hS`'s value. -/
def hB (x : BitVec 64) : BitVec 64 := BinOp.apply .mulhi .W64 (yB x) (BitVec.ofNat 64 M7)

/-- `tS`'s value. -/
def tB (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W64 (BinOp.apply .add .W64 (hB x)
    (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (yB x) (hB x)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 2)

/-- `uS`'s value. -/
def uB (x : BitVec 64) : BitVec 64 := BinOp.apply .sub .W64 (tB x) (BitVec.ofNat 64 1)

/-- `cS`'s value. -/
def cB (x : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .eq .W64 (uB x) (BitVec.ofNat 64 0) then BitVec.ofNat 64 M7
  else UnOp.apply .bsr .W64 (uB x)

/-- `rS`'s value. -/
def rB (x : BitVec 64) : BitVec 64 :=
  BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615) (UnOp.apply .not .W32 (cB x))

/-- `smallS`'s value. -/
def smallB (x : BitVec 64) : BitVec 64 :=
  if (!CmpOp.apply .ult .W64 x (BitVec.ofNat 64 4)) then
    BinOp.apply .add .W64 (BitVec.ofNat 64 8)
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 8))
  else BitVec.ofNat 64 4

/-- `capS`'s value. -/
def capB (b : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .ult .W64 b (BitVec.ofNat 64 9) then
    BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)
  else BinOp.apply .sub .W64 (BinOp.apply .and .W64 b (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 b (BitVec.ofNat 64 3))

section
variable [Kraken.Labels] (env : Env)

theorem rS_eval (x : Sym) : (rS x).eval env = rB (x.eval env) := rfl

theorem bigS_eval (x : Sym) :
    (bigS x).eval env = BinOp.apply .add .W64 (rB (x.eval env)) (BitVec.ofNat 64 1) := rfl

theorem smallS_eval (x : Sym) : (smallS x).eval env = smallB (x.eval env) := rfl

theorem capS_eval (b : Sym) : (capS b).eval env = capB (b.eval env) := rfl

end

/-! ## The bucket count -/

/-- **The buckets hold `add` entries**: a power of two of at least `4` and at most `2^62`, whose
capacity (`capOf`) is at least `add`. -/
def BOk (add : Nat) (b : BitVec 64) : Prop :=
  (∃ e, b.toNat = 2 ^ e ∧ 2 ≤ e) ∧ b.toNat ≤ 2 ^ 62 ∧ add ≤ capOf (b.toNat - 1)

private theorem mulhi64 (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

/-- `(2^64 - 1) / 2^(63 - L) = 2^(L + 1) - 1`. -/
private theorem ones_div {L : Nat} (hL : L < 64) :
    (2 ^ 64 - 1) / 2 ^ (63 - L) = 2 ^ (L + 1) - 1 := by
  have hpq : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq : 1 ≤ 2 ^ (63 - L) := Nat.one_le_two_pow
  have hp : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, hpq, Nat.one_mul]; omega
  · rw [Nat.sub_add_cancel hp, hpq]; omega

/-- **`capacity_to_buckets(x)` for `x ≥ 15`**: with `x ≤ 2^61 - 1` (the code's
check), a power `2^e` of at least `32` and at most `2^62` above `8 x / 7`, and below `4 x`. -/
theorem rB_spec {x : BitVec 64} (h15 : 15 ≤ x.toNat) (h61 : x.toNat ≤ 2305843009213693951) :
    ∃ e, (rB x).toNat + 1 = 2 ^ e ∧ 5 ≤ e ∧ e ≤ 62 ∧ 8 * x.toNat < 7 * 2 ^ e + 7 ∧ 2 ^ e < 4 * x.toNat := by
  have e1 : (yB x).toNat = 8 * x.toNat := by
    simp only [yB, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have hy0 : 0 < 8 * x.toNat := by omega
  -- the multiply-high, between `8 x / 7` and `8 x`
  obtain ⟨hn, hhn⟩ : ∃ hn, hn = 8 * x.toNat * M7 / 2 ^ 64 := ⟨_, rfl⟩
  have hhlt : hn < 8 * x.toNat := by
    rw [hhn]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr ((Nat.mul_lt_mul_left hy0).mpr (by decide))
  have hlo : 8 * x.toNat / 7 ≤ hn := by
    rw [hhn, Nat.le_div_iff_mul_le (by decide)]
    calc 8 * x.toNat / 7 * 2 ^ 64 ≤ 8 * x.toNat / 7 * (7 * M7) := Nat.mul_le_mul_left _ (by decide)
      _ = 8 * x.toNat / 7 * 7 * M7 := by rw [Nat.mul_assoc]
      _ ≤ 8 * x.toNat * M7 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have e2 : (hB x).toNat = hn := by
    have hM : (BitVec.ofNat 64 M7).toNat = M7 := by rw [BitVec.toNat_ofNat]; decide
    rw [hB, mulhi64, e1, hM, BitVec.toNat_ofNat, ← hhn, Nat.mod_eq_of_lt (by omega)]
  -- the quotient `8 x / 7`
  have e3 : (BinOp.apply .sub .W64 (yB x) (hB x)).toNat = 8 * x.toNat - hn := by
    rw [sub_toNat (by omega), e1, e2]
  have e4 : (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (yB x) (hB x)) (BitVec.ofNat 64 1)).toNat =
      (8 * x.toNat - hn) / 2 := by
    rw [shr_toNat _ (by decide), e3]
    show (8 * x.toNat - hn) >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have e5 : (BinOp.apply .add .W64 (hB x)
      (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (yB x) (hB x)) (BitVec.ofNat 64 1))).toNat =
      hn + (8 * x.toNat - hn) / 2 := by
    rw [add_toNat (by rw [e2, e4]; omega), e2, e4]
  have e6 : (tB x).toNat = (hn + (8 * x.toNat - hn) / 2) / 4 := by
    rw [tB, shr_toNat _ (by decide), e5]
    show _ >>> 2 = _
    rw [Nat.shiftRight_eq_div_pow]
  generalize htn : (hn + (8 * x.toNat - hn) / 2) / 4 = tn at e6
  have hq : 8 * x.toNat / 7 ≤ tn := by omega
  have h17 : 17 ≤ tn := by omega
  -- `bsr` of `tn - 1`
  have e7 : (uB x).toNat = tn - 1 := by
    have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
    rw [uB, sub_toNat (by rw [e6, h1]; omega), e6, h1]
  have hun : tn - 1 ≠ 0 := by omega
  have hu0 : CmpOp.apply .eq .W64 (uB x) (BitVec.ofNat 64 0) = false := by
    rw [eq_toNat, e7]
    simp only [decide_eq_false_iff_not]
    show ¬tn - 1 = 0
    exact hun
  have e8 : (cB x).toNat = Nat.log2 (tn - 1) := by
    rw [cB, hu0, ite_eq_right Bool.false_ne_true]
    rw [bsr_toNat (fun h ↦ hun (by rw [← e7, h]; rfl)), e7]
  generalize hL : Nat.log2 (tn - 1) = L at e8
  have hL4 : 4 ≤ L := by rw [← hL]; exact (Nat.le_log2 hun).mpr (by omega)
  have hL63 : L < 64 := by rw [← hL]; exact (Nat.log2_lt hun).mpr (by omega)
  have hlt : tn - 1 < 2 ^ (L + 1) := by rw [← hL]; exact Nat.lt_log2_self
  -- the shift by `63 - L`
  have hcount : shiftCount .W64 (UnOp.apply .not .W32 (cB x)) = 63 - L := by
    unfold shiftCount shiftMask
    rw [toNat_low]
    simp only [UnOp.apply, toNat_ext, BitVec.toNat_not, toNat_low, e8, Width.bits]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e9 : (rB x).toNat = 2 ^ (L + 1) - 1 := by
    simp only [rB, BinOp.apply, low_W64, ext_W64]
    rw [hcount]
    refine (BitVec.toNat_ushiftRight _ _).trans ?_
    show (2 ^ 64 - 1) >>> (63 - L) = _
    rw [Nat.shiftRight_eq_div_pow, ones_div hL63]
  rw [e9]
  have hp1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  -- `M7 < 2^62`, so the multiply-high is below `2^62`, and the quotient below `2^62`.
  have hh62 : hn < 2 ^ 62 := by
    rw [hhn]
    refine (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_
    rw [Nat.mul_comm (2 ^ 62)]
    exact Nat.mul_lt_mul'' (show 8 * x.toNat < 2 ^ 64 by omega) (show M7 < 2 ^ 62 by decide)
  have he : L + 1 ≤ 62 := by
    have h1 : tn - 1 < 2 ^ 62 := by omega
    have h2 : Nat.log2 (tn - 1) < 62 := (Nat.log2_lt hun).mpr h1
    omega
  have hge : 2 ^ L ≤ tn - 1 := by rw [← hL]; exact Nat.log2_self_le hun
  refine ⟨L + 1, by omega, by omega, he, by omega, by rw [Nat.pow_succ]; omega⟩

/-- The bucket count for `x ≥ 15` is below `4 x`. -/
theorem big_lt {x : BitVec 64} (h15 : 15 ≤ x.toNat) (h61 : x.toNat ≤ 2305843009213693951) :
    (BinOp.apply .add .W64 (rB x) (BitVec.ofNat 64 1)).toNat < 4 * x.toNat := by
  obtain ⟨e, he, h5, h58, h7, h8⟩ := rB_spec h15 h61
  have h58' : 2 ^ e ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) h58
  rw [add_toNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  exact he ▸ h8

/-- **The bucket count for `x ≥ 15`** holds `x` entries. -/
theorem bOk_big {x : BitVec 64} (h15 : 15 ≤ x.toNat) (h61 : x.toNat ≤ 2305843009213693951) :
    BOk x.toNat (BinOp.apply .add .W64 (rB x) (BitVec.ofNat 64 1)) := by
  obtain ⟨e, he, h5, h58, h7, -⟩ := rB_spec h15 h61
  have hb : (BinOp.apply .add .W64 (rB x) (BitVec.ofNat 64 1)).toNat = 2 ^ e := by
    have h58' : 2 ^ e ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) h58
    rw [add_toNat (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    exact he
  rw [BOk, hb]
  have h8 : 2 ^ e = 8 * 2 ^ (e - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  have h32 : 4 ≤ 2 ^ (e - 3) := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (e - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨e, rfl, by omega⟩, Nat.pow_le_pow_right (by decide) h58, ?_⟩
  unfold capOf
  rw [ite_eq_right (show ¬(2 ^ e - 1 < 8) by omega)]
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, h8, Nat.mul_div_cancel_left _ (by decide)]
  omega

/-- The small bucket counts, checked. -/
private theorem small_table : ∀ n : Fin 15, 1 ≤ n.val →
    ((smallB (BitVec.ofNat 64 n.val)).toNat = 4 ∨ (smallB (BitVec.ofNat 64 n.val)).toNat = 8 ∨
      (smallB (BitVec.ofNat 64 n.val)).toNat = 16) ∧
    n.val ≤ capOf ((smallB (BitVec.ofNat 64 n.val)).toNat - 1) := by
  decide +kernel

/-- **The bucket count for `1 ≤ x < 15`** holds `x` entries. -/
theorem bOk_small {x : BitVec 64} (h1 : 1 ≤ x.toNat) (h15 : x.toNat < 15) :
    BOk x.toNat (smallB x) := by
  obtain ⟨h, hc⟩ := small_table ⟨x.toNat, h15⟩ h1
  have hx : BitVec.ofNat 64 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  rw [hx] at h hc
  refine ⟨?_, by rcases h with h | h | h <;> rw [h] <;> decide, hc⟩
  rcases h with h | h | h
  · exact ⟨2, h, by decide⟩
  · exact ⟨3, h, by decide⟩
  · exact ⟨4, h, by decide⟩

/-- The bucket count for `1 ≤ x < 15` is 16 or less. -/
theorem small_le {x : BitVec 64} (h1 : 1 ≤ x.toNat) (h15 : x.toNat < 15) : (smallB x).toNat ≤ 16 := by
  obtain ⟨h, -⟩ := small_table ⟨x.toNat, h15⟩ h1
  have hx : BitVec.ofNat 64 x.toNat = x := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
  rw [hx] at h
  omega

/-- The code's `growth_left` and mask, checked for each power of two from `4` to `2^62`. -/
private theorem cap_table : ∀ e : Fin 61,
    (capB (BitVec.ofNat 64 (2 ^ (e.val + 2)))).toNat = capOf (2 ^ (e.val + 2) - 1) ∧
    (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ (e.val + 2))) (BitVec.ofNat 64 18446744073709551615)).toNat =
      2 ^ (e.val + 2) - 1 := by
  decide +kernel

/-- **The `growth_left` the code writes** is `capOf` of the mask, and the mask `buckets - 1`. -/
theorem capB_eq {add : Nat} {b : BitVec 64} (h : BOk add b) :
    (capB b).toNat = capOf (b.toNat - 1) ∧
      (BinOp.apply .add .W64 b (BitVec.ofNat 64 18446744073709551615)).toNat = b.toNat - 1 := by
  obtain ⟨⟨e, he, h2⟩, h58, -⟩ := h
  have hle : e ≤ 62 := by
    by_contra hc
    have : 2 ^ 63 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlt : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hb : b = BitVec.ofNat 64 (2 ^ e) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, he, Nat.mod_eq_of_lt hlt]
  have ht := cap_table ⟨e - 2, by omega⟩
  simp only [Nat.sub_add_cancel h2] at ht
  subst hb
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ht


/-! ## The block's size -/

section
variable [Kraken.Labels] {env : Env} {b : Sym}

/-- No carry of a product: it is exact. -/
theorem mulC64 {a b : Sym} (h : (SBool.cmp .mulC .W64 a b).eval env = false) :
    ((Sym.bin .mul .W64 a b).eval env).toNat = (a.eval env).toNat * (b.eval env).toNat := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.unsigned, bne_eq_false_iff_eq] at h
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact Int.ofNat_inj.mp (h.trans (Int.natCast_mul _ _).symm)

/-- A carry of the product: there are `2 ^ 59` buckets or more. -/
theorem mul_big (h : (SBool.cmp .mulC .W64 b (.lit 24)).eval env = true) : 2 ^ 59 ≤ (b.eval env).toNat := by
  refine Classical.byContradiction fun hc ↦ ?_
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.unsigned, bne_iff_ne] at h
  refine h ?_
  have h24 : ((Sym.lit 24).eval env).toNat = 24 := rfl
  rw [BitVec.toNat_mul, h24, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
  exact Int.natCast_mul _ _

/-- `24 b` rounded up to a multiple of 16: the control bytes' place in the block. -/
def offS (b : Sym) : Sym :=
  .bin .and .W64 (.bin .add .W64 (.lit 8) (.bin .mul .W64 b (.lit 24))) (.lit 18446744073709551600)

/-- The block's size: the buckets, the control bytes and the trailing group. -/
def sizeS (b : Sym) : Sym := .bin .add .W64 (.bin .add .W64 b (.lit 16)) (offS b)

/-- **The block of `b` buckets**, if `24 b` does not overflow: the entries, then the control bytes. -/
theorem size_eq {e : Nat} (hb : (b.eval env).toNat = 2 ^ e) (he : 2 ≤ e)
    (hm : (SBool.cmp .mulC .W64 b (.lit 24)).eval env = false) :
    (b.eval env).toNat ≤ 2 ^ 59 ∧ ((offS b).eval env).toNat = 24 * (b.eval env).toNat ∧
      ((Sym.bin .add .W64 b (.lit 16)).eval env).toNat = (b.eval env).toNat + 16 ∧
      ((sizeS b).eval env).toNat = 25 * (b.eval env).toNat + 16 := by
  have h1 := mulC64 hm
  have h24 : ((Sym.lit 24).eval env).toNat = 24 := rfl
  rw [h24] at h1
  have h2 := ((Sym.bin .mul .W64 b (.lit 24)).eval env).isLt
  rw [h1, hb] at h2
  have h59 : e ≤ 59 := by
    by_contra hc
    have : 2 ^ 60 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hle : 2 ^ e ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) h59
  have h4 : 2 ^ e = 4 * 2 ^ (e - 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have h16 : ((Sym.lit 16).eval env).toNat = 16 := rfl
  have h8 : ((Sym.lit 8).eval env).toNat = 8 := rfl
  have a1 : ((Sym.bin .add .W64 (.lit 8) (.bin .mul .W64 b (.lit 24))).eval env).toNat = 8 + 24 * 2 ^ e := by
    rw [add64, BitVec.toNat_add, h1, h8, hb, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have a2 : ((offS b).eval env).toNat = 24 * 2 ^ e := by
    have h3 := and_high (c := 4) (N := 18446744073709551600) (by decide)
      ((Sym.bin .add .W64 (.lit 8) (.bin .mul .W64 b (.lit 24))).eval env)
    rw [a1] at h3
    have h5 : (offS b).eval env = (Sym.bin .add .W64 (.lit 8) (.bin .mul .W64 b (.lit 24))).eval env &&&
        BitVec.ofNat 64 18446744073709551600 := by
      rw [offS, Sym.eval]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    rw [h5, h3]
    omega
  have a3 : ((Sym.bin .add .W64 b (.lit 16)).eval env).toNat = 2 ^ e + 16 := by
    rw [add64, BitVec.toNat_add, h16, hb, Nat.mod_eq_of_lt (by omega)]
  rw [hb]
  refine ⟨hle, a2, a3, ?_⟩
  rw [sizeS, add64, BitVec.toNat_add, a3, a2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The size's check** fails only for `2 ^ 59` buckets or more. -/
theorem size_big {x y : Sym} {e : Nat} (hb : (b.eval env).toNat = 2 ^ e) (he : 2 ≤ e)
    (hm : (SBool.cmp .mulC .W64 b (.lit 24)).eval env = false)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite (.and (.not (.cmp .ult .W64 (sizeS b) (.lit 9223372036854775792)))
      (.not (.cmp .eq .W64 (sizeS b) (.lit 9223372036854775792)))) (.lit 1) (.lit 0))) (.bin .merge .W8 y
      (.ite (.cmp .addC .W64 (.bin .add .W64 b (.lit 16)) (offS b)) (.lit 1) (.lit 0)))) (.lit 0)).eval env = false) :
    2 ^ 59 ≤ (b.eval env).toNat := by
  obtain ⟨-, z2, z3, z4⟩ := size_eq hb he hm
  refine Classical.byContradiction fun hc ↦ ?_
  have h58 : e ≤ 58 := by
    by_contra hc'
    exact hc (hb ▸ Nat.pow_le_pow_right (by decide) (by omega))
  have hle : (b.eval env).toNat ≤ 2 ^ 58 := hb ▸ Nat.pow_le_pow_right (by decide) h58
  rw [or_flags, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at h
  rcases h with h | h
  · have h2 := max_lt h
    rw [z4, show ((Sym.lit 9223372036854775792).eval env).toNat = 2 ^ 63 - 16 by
      show (BitVec.ofNat 64 9223372036854775792).toNat = _; decide] at h2
    omega
  · have h2 := addC_big h
    omega

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
