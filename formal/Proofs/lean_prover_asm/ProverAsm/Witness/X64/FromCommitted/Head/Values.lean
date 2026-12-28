module

public import ProverAsm.Witness.X64.FromCommitted.Head.Walks

/-!
# `from_committed` up to the tasks: the values

What the ghosts' expressions and the branches' conditions are, for the numbers that the code computes with.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.FromCommitted.Tail (ult_eval eq_eval)

public section

variable [Kraken.Labels] {env : Env}

/-! ## Arithmetic of symbols -/

theorem add_eval {a b : Sym} : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem sub_eval {a b : Sym} : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem mul_eval {a b : Sym} : (Sym.bin .mul .W64 a b).eval env = a.eval env * b.eval env := by
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem lit_eval (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

omit [Kraken.Labels] in
theorem shl_apply (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = BitVec.ofNat 64 (x.toNat * 2 ^ n) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
    revert n; decide
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

omit [Kraken.Labels] in
theorem shr_apply (x : BitVec 64) {n : Nat} (hn : n < 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = BitVec.ofNat 64 (x.toNat / 2 ^ n) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
    revert n; decide
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have h2 : x.toNat / 2 ^ n ≤ x.toNat := Nat.div_le_self _ _
  show (x >>> n).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem shl_eval {a : Sym} {n : Nat} (hn : n < 64) :
    (Sym.bin .shl .W64 a (.lit n)).eval env = BitVec.ofNat 64 ((a.eval env).toNat * 2 ^ n) := shl_apply _ hn

theorem shr_eval {a : Sym} {n : Nat} (hn : n < 64) :
    (Sym.bin .shr .W64 a (.lit n)).eval env = BitVec.ofNat 64 ((a.eval env).toNat / 2 ^ n) := shr_apply _ hn

/-- `c << n_log`. -/
theorem shlx_eval {n : Nat} (h : env.vars 4 = BitVec.ofNat 64 n) (hn : n < 60) :
    (Sym.bin .shl .W64 (.lit 1) (.var 4)).eval env = BitVec.ofNat 64 (2 ^ n) ∧
      (Sym.bin .shl .W64 (.lit 25) (.var 4)).eval env = BitVec.ofNat 64 (25 * 2 ^ n) := by
  simp only [Sym.eval, h]
  rw [shl_apply _ (by omega), shl_apply _ (by omega)]
  simp

/-- `test x, x`. -/
theorem test_eval {a : Sym} :
    (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = decide (a.eval env = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.and_self]
  rfl

omit [Kraken.Labels] in
theorem zero32 {r : Nat} (h : r < 2 ^ 32) : ((BitVec.ofNat 64 r).setWidth 32 == (0 : BitVec 32)) = decide (r = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show ((0 : BitVec 32)).toNat = 0 from rfl]
  omega

theorem ite_t {c : SBool} {a b : Sym} (h : c.eval env = true) : (Sym.ite c a b).eval env = a.eval env := by
  simp only [Sym.eval, h, ↓reduceIte]

theorem ite_f {c : SBool} {a b : Sym} (h : c.eval env = false) : (Sym.ite c a b).eval env = b.eval env := by
  simp only [Sym.eval, h, Bool.false_eq_true, ↓reduceIte]

/-! ## The entry's `assert!`s and the extent's size -/

/-- Two flags in the low bytes of registers, `and`ed. -/
theorem andb_eval {u v : Sym} {p q : SBool} :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 u (.ite p (.lit 1) (.lit 0)))
      (.bin .merge .W8 v (.ite q (.lit 1) (.lit 0)))) (.lit 0)).eval env = !(p.eval env && q.eval env) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]
  cases h1 : p.eval env <;> cases h2 : q.eval env <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide

/-- The product `a · b` does not overflow. -/
theorem mulC_eval {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m) (hb : b.eval env = BitVec.ofNat 64 n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : m * n < 2 ^ 64) : (SBool.cmp .mulC .W64 a b).eval env = false := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, ha, hb, bne_eq_false_iff_eq]
  show ((BitVec.ofNat 64 m * BitVec.ofNat 64 n).toNat : Int) = (BitVec.ofNat 64 m).toNat * (BitVec.ofNat 64 n).toNat
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt h, Int.natCast_mul]

/-! ## `written` -/

theorem and32_eval {a : Sym} {n m : Nat} (hm : m ≤ 32) (ha : a.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .and .W32 a (.lit (2 ^ m - 1))).eval env = BitVec.ofNat 64 (n % 2 ^ 32 % 2 ^ m) := by
  have h : (Sym.bin .and .W32 a (.lit (2 ^ m - 1))).eval env =
      ((a.eval env).setWidth 32 &&& (BitVec.ofNat 64 (2 ^ m - 1)).setWidth 32).setWidth 64 := rfl
  rw [h, ha]
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hm
  have hp0 : 0 < 2 ^ m := Nat.two_pow_pos m
  have hr : n % 2 ^ 32 % 2 ^ m < 2 ^ m := Nat.mod_lt _ hp0
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ m - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ m - 1 < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod,
    show n % 2 ^ 64 % 2 ^ 32 = n % 2 ^ 32 by omega]

theorem rem_quo {n : Nat} (h : env.vars 2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) :
    remS.eval env + quoS.eval env = BitVec.ofNat 64 ((n + 511) / 512) := by
  have hq : quoS.eval env = BitVec.ofNat 64 (n / 512) := by
    unfold quoS
    rw [shr_eval (by decide), show (Sym.var 2).eval env = _ from h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 2) (.lit 511)) (.lit 0)).eval env = decide (n % 512 = 0) := by
    have e := and32_eval (env := env) (a := .var 2) (m := 9) (by decide) h
    have h1 : (SBool.cmp .eq .W32 (.bin .and .W32 (.var 2) (.lit 511)) (.lit 0)).eval env =
      ((BitVec.ofNat 64 (n % 2 ^ 32 % 2 ^ 9)).setWidth 32 == (0 : BitVec 32)) := by rw [← e]; rfl
    rw [h1, show n % 2 ^ 32 % 2 ^ 9 = n % 512 by omega]
    exact zero32 (by omega)
  have hr : remS.eval env = BitVec.ofNat 64 (if n % 512 = 0 then 0 else 1) := by
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (Sym.eval env (.ite (.not _) (.lit 1) (.lit 0))) = _
    by_cases h0 : n % 512 = 0
    · rw [ite_f (by show (!_) = false; rw [hc, decide_eq_true h0]; rfl), ite_eq_left h0]
      show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = _
      decide
    · rw [ite_t (by show (!_) = true; rw [hc, decide_eq_false h0]; rfl), ite_eq_right h0]
      show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = _
      decide
  rw [hr, hq, ← BitVec.ofNat_add]
  congr 1
  split <;> omega

/-! ## The loops -/

/-- The least of `written` and `written - 1`. -/
theorem less_eval {w : Nat} (h : env.vars 37 + env.vars 38 = BitVec.ofNat 64 w) (h30 : env.vars 30 = BitVec.ofNat 64 w)
    (h0 : 0 < w) (hw : w < 2 ^ 64) : lessS.eval env = BitVec.ofNat 64 (w - 1) := by
  have e : (Sym.bin .sub .W64 (.bin .add .W64 (.var 37) (.var 38)) (.lit 1)).eval env = BitVec.ofNat 64 (w - 1) := by
    rw [sub_eval, add_eval]
    show env.vars 37 + env.vars 38 - 1#64 = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hc := ult_eval (env := env) (b := .var 30) e h30 (by omega) hw
  unfold lessS
  rw [ite_f (by show (!_) = false; rw [hc, decide_eq_true (by omega : w - 1 < w)]; rfl)]
  exact e

/-- The vector loop's slots. -/
def vecN (w : Nat) : Nat := w - (if w % 16 = 0 then 16 else w % 16)

omit [Kraken.Labels] in
theorem vecN_ok {w : Nat} (h : 16 < w) : vecN w % 16 = 0 ∧ 16 ≤ vecN w ∧ vecN w < w := by
  unfold vecN; split <;> omega

theorem vec_eval {w : Nat} (h : env.vars 58 = BitVec.ofNat 64 (w - 1)) (h0 : 16 < w) (hw : w < 2 ^ 64) :
    vecS.eval env = BitVec.ofNat 64 (vecN w) := by
  have e : (Sym.bin .add .W64 (.var 58) (.lit 1)).eval env = BitVec.ofNat 64 w := by
    rw [add_eval]
    show env.vars 58 + 1#64 = _
    rw [h, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  have ha : (Sym.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15)).eval env =
      BitVec.ofNat 64 (w % 16) := by
    have ht : (Sym.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))).eval env = BitVec.ofNat 64 (w % 2 ^ 32) := by
      show ((Sym.eval env _).setWidth 32).setWidth 64 = _
      rw [e]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [and32_eval (m := 4) (by decide) ht]
    congr 1
    omega
  have hc : (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15))
      (.lit 0)).eval env = decide (w % 16 = 0) := by
    have h1 : (SBool.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15))
      (.lit 0)).eval env = ((BitVec.ofNat 64 (w % 16)).setWidth 32 == (0 : BitVec 32)) := by rw [← ha]; rfl
    rw [h1]
    exact zero32 (by omega)
  have hi : (Sym.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15))
      (.lit 0))) (.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 58) (.lit 1))) (.lit 15)) (.lit 16)).eval env =
      BitVec.ofNat 64 (if w % 16 = 0 then 16 else w % 16) := by
    by_cases h0 : w % 16 = 0
    · rw [ite_f (by show (!_) = false; rw [hc, decide_eq_true h0]; rfl), ite_eq_left h0]; rfl
    · rw [ite_t (by show (!_) = true; rw [hc, decide_eq_false h0]; rfl), ite_eq_right h0]; exact ha
  unfold vecS
  rw [sub_eval, e, hi]
  apply BitVec.eq_of_toNat_eq
  unfold vecN
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split <;> omega

theorem join_eval {a : Sym} : (joinS a).eval env = a.eval env := by
  have h : (joinS a).eval env = BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (a.eval env))
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (a.eval env) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) := rfl
  rw [h]
  generalize a.eval env = x
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem and_eval {a : Sym} {m : Nat} (hm : m < 64) :
    (Sym.bin .and .W64 a (.lit (2 ^ m - 1))).eval env = BitVec.ofNat 64 ((a.eval env).toNat % 2 ^ m) := by
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  generalize Sym.eval env a = x
  have hp : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hm
  have hr : x.toNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp),
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hr hp)]

omit [Kraken.Labels] in
/-- `v` shifted left, as a product. -/
theorem ofNat_shift (v : BitVec 64) (n : Nat) : BitVec.ofNat 64 (v.toNat * n) = v * BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- A product by the halves of `x`, for any constants. -/
theorem halves (x e c p q lo hi : BitVec 64) (hq : hi * q = p) (hx : lo + p = x) :
    lo * c + e + hi * c * q = e + x * c := by
  rw [← hx, ← hq, BitVec.add_mul, BitVec.mul_assoc hi c q, BitVec.mul_comm c q, ← BitVec.mul_assoc hi q c,
    BitVec.add_comm (lo * c) e, BitVec.add_assoc]

theorem mulS_eval {j : Nat} : (mulS j).eval env = env.vars 33 + env.vars j * BitVec.ofNat 64 102400 := by
  have hj : (Sym.var j).eval env = env.vars j := rfl
  have h33 : (Sym.var 33).eval env = env.vars 33 := rfl
  have e32 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  unfold mulS
  rw [e32, add_eval, add_eval, mul_eval, shl_eval (by decide), mul_eval, and_eval (by decide), and_eval (by decide),
    shr_eval (by decide), lit_eval, hj, h33, ofNat_shift]
  generalize env.vars j = x
  have hx := x.isLt
  have hd : x.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := x.toNat / 2 ^ 32) (Nat.lt_trans hd (by decide)), Nat.mod_eq_of_lt hd]
  refine halves x _ _ _ _ _ _ (BitVec.ofNat_mul ..).symm ?_
  rw [← BitVec.ofNat_add, Nat.mul_comm, Nat.mod_add_div, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A slot's address and length**, `16` slots an iteration, the lanes `i` to `i + 3`. -/
theorem slot_eval {i L : Nat} (h50 : ∀ l < 4, env.vars (50 + l) = BitVec.ofNat 64 (i + l))
    (h39 : env.vars 39 = BitVec.ofNat 64 L) (q : Nat) :
    (slotS q).eval env = env.vars 33 + BitVec.ofNat 64 (102400 * (i + q)) ∧ (lenQ q).eval env = BitVec.ofNat 64 L := by
  have hb : (if q / 4 = 0 then mulS (50 + q % 4) else
      .bin .add .W64 (mulS (50 + q % 4)) (.lit (409600 * (q / 4)))).eval env =
      env.vars 33 + BitVec.ofNat 64 (102400 * (i + q)) := by
    have hm : (mulS (50 + q % 4)).eval env = env.vars 33 + BitVec.ofNat 64 (102400 * (i + q % 4)) := by
      rw [mulS_eval, h50 _ (Nat.mod_lt _ (by decide)),
        ← BitVec.ofNat_mul, Nat.mul_comm]
    split
    · next h => rw [hm, show q % 4 = q by omega]
    · rw [add_eval, hm, lit_eval, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
  constructor
  · unfold slotS
    simp only
    split
    · exact hb
    · rw [join_eval]; exact hb
  · unfold lenQ
    split
    · exact h39
    · rw [join_eval]; exact h39

end

end ProverAsm.Witness.X64.FromCommitted.Head
