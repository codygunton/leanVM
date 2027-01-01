module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Terms
public import ProverAsm.Model.KeccakGkr.Clmul.PowerBasis

/-!
# A sum's product with the weight (x86-64)

`add_mul(sum, term, weight)` on words: `term`'s six words times the weight's three, added into the sum's nine
(`addMul 6 3`). The machine adds, at word `k`, the low words of the products `a · b` with `a + b = k` and the high
ones with `a + b = k - 1` (`mlOut`; its value `mlVal`): `mlVal_toNat`.

`ebS t n`: limb `t` of the sum of the first `n` basis tables' entries at the bytes of `eq`, as `to_poly`'s loop
computes it; `ebS_val`: with 24 it is `PowerBasis.toPoly`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open Polynomial BinaryField ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Field (toPoly_clmul)

@[expose] public section

/-- The pairs `(a, b)` with `a < 6`, `b < 3`, `a + b = t`. -/
def mlPairs (t : ℕ) : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun a ↦ (List.range 3).filterMap fun b ↦ if a + b = t then some (a, b) else none

/-- Slot `t` of six words times three. -/
def mlSlot (q w : ℕ → BitVec 64) (t : ℕ) : BitVec 128 :=
  (mlPairs t).foldl (fun acc p ↦ acc ^^^ BitVec.clmul (q p.1) (w p.2)) 0#128

/-- Word `k` of the sum plus the product. -/
def mlVal (q w s : ℕ → BitVec 64) (k : ℕ) : BitVec 64 := s k ^^^ carry 8 (mlSlot q w) k

/-- Slot `t`, its low or high word, as terms. -/
def mlSlotS (q w : ℕ → Sym) (op : BinOp) (t : ℕ) : Sym :=
  (mlPairs t).foldl (fun acc p ↦ xorS acc (.bin op .W64 (q p.1) (w p.2))) (.lit 0)

/-- `mlVal` as a term. -/
def mlOut (q w s : ℕ → Sym) (k : ℕ) : Sym :=
  xorS (s k) (xorS (if k < 8 then mlSlotS q w .clmul k else .lit 0)
    (if 0 < k ∧ k ≤ 8 then mlSlotS q w .clmulhi (k - 1) else .lit 0))

/-- Byte `j` of `eq` (region 3), and three times it: the index of basis table `j`. -/
def ebZ (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 3 (8 * (j / 8)) 8) (.lit (8 * (j % 8))))
def ebI (j : Nat) : Sym := .bin .add .W64 (ebZ j) (.bin .mul .W64 (ebZ j) (.lit 2))
/-- Limb `t` of table `j`'s entry (region 2), and the sum of the first `n`. -/
def ebL (t j : Nat) : Sym := .loadx 2 (6144 * j + 8 * t) (.bin .mul .W64 (ebI j) (.lit 8)) 8
def ebS (t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (ebS t j) (ebL t j)

end

public section

/-! ## The product -/

theorem mlSlots_poly (q w : ℕ → BitVec 64) :
    ∑ t ∈ Finset.range 8, X ^ (64 * t) * toPoly (mlSlot q w t) = wordsPoly 6 q * wordsPoly 3 w := by
  have h0 : mlPairs 0 = [(0, 0)] := by decide
  have h1 : mlPairs 1 = [(0, 1), (1, 0)] := by decide
  have h2 : mlPairs 2 = [(0, 2), (1, 1), (2, 0)] := by decide
  have h3 : mlPairs 3 = [(1, 2), (2, 1), (3, 0)] := by decide
  have h4 : mlPairs 4 = [(2, 2), (3, 1), (4, 0)] := by decide
  have h5 : mlPairs 5 = [(3, 2), (4, 1), (5, 0)] := by decide
  have h6 : mlPairs 6 = [(4, 2), (5, 1)] := by decide
  have h7 : mlPairs 7 = [(5, 2)] := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mlSlot, h0, h1, h2, h3, h4, h5, h6, h7,
    List.foldl_cons, List.foldl_nil, toPoly_xor', toPoly_clmul, toPoly_zero', wordsPoly]
  ring

/-- **The machine's word is `add_mul`'s.** -/
theorem mlVal_toNat {q w s : ℕ → BitVec 64} {q' w' s' : ℕ → ℕ} (hq : ∀ k < 6, (q k).toNat = q' k)
    (hw : ∀ k < 3, (w k).toNat = w' k) (hs : ∀ k < 9, (s k).toNat = s' k) :
    ∀ k < 9, (mlVal q w s k).toNat = addMul 6 3 q' w' s' k := by
  have wq : Words 6 q' := fun k hk ↦ hq k hk ▸ (q k).isLt
  have ww : Words 3 w' := fun k hk ↦ hw k hk ▸ (w k).isLt
  have ws : Words 9 s' := fun k hk ↦ hs k hk ▸ (s k).isLt
  refine wordsAt_X_inj (words_toNat 9 _) (words_addMul wq ww ws) ?_
  have eq : wordsAt 6 q' x = wordsPoly 6 q := by rw [wordsPoly_eq_wordsAt]; exact wordsAt_congr (fun k hk ↦ (hq k hk).symm) x
  have ew : wordsAt 3 w' x = wordsPoly 3 w := by rw [wordsPoly_eq_wordsAt]; exact wordsAt_congr (fun k hk ↦ (hw k hk).symm) x
  have es : wordsAt 9 s' x = wordsPoly 9 s := by rw [wordsPoly_eq_wordsAt]; exact wordsAt_congr (fun k hk ↦ (hs k hk).symm) x
  rw [← wordsPoly_eq_wordsAt, wordsAt_addMul (by norm_num) wq ww, eq, ew, es, ← mlSlots_poly, ← wordsPoly_carry]
  simp only [wordsPoly, mlVal, toPoly_xor', mul_add, Finset.sum_add_distrib]

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem mlPairs_lt {t : ℕ} : ∀ p ∈ mlPairs t, p.1 < 6 ∧ p.2 < 3 := by
  intro p hp
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
  split_ifs at h
  cases h
  exact ⟨List.mem_range.mp ha, List.mem_range.mp hb⟩

theorem eval_mlSlotS {q w : ℕ → Sym} {q' w' : ℕ → BitVec 64} (hq : ∀ k < 6, (q k).eval env = q' k)
    (hw : ∀ k < 3, (w k).eval env = w' k) (t : ℕ) :
    (mlSlotS q w .clmul t).eval env = lo (mlSlot q' w' t) ∧ (mlSlotS q w .clmulhi t).eval env = hi (mlSlot q' w' t) := by
  have key : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 < 6 ∧ p.2 < 3) → ∀ (a b : Sym) (z : BitVec 128),
      a.eval env = lo z → b.eval env = hi z →
      (l.foldl (fun acc p ↦ xorS acc (.bin .clmul .W64 (q p.1) (w p.2))) a).eval env =
          lo (l.foldl (fun acc p ↦ acc ^^^ BitVec.clmul (q' p.1) (w' p.2)) z) ∧
        (l.foldl (fun acc p ↦ xorS acc (.bin .clmulhi .W64 (q p.1) (w p.2))) b).eval env =
          hi (l.foldl (fun acc p ↦ acc ^^^ BitVec.clmul (q' p.1) (w' p.2)) z) := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ ha hb ↦ ⟨ha, hb⟩
    | cons p l ih =>
      intro hl a b z ha hb
      obtain ⟨h1, h2⟩ := hl p List.mem_cons_self
      refine ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) _ _ _ ?_ ?_
      · rw [lo_xor, ← ha, ← hq _ h1, ← hw _ h2, ← apply_clmul_lo]; rfl
      · rw [hi_xor, ← hb, ← hq _ h1, ← hw _ h2, ← apply_clmul_hi]; rfl
  exact key _ mlPairs_lt _ _ 0#128 (by simp [Sym.eval, lo]) (by simp [Sym.eval, hi])

theorem eval_mlOut {q w s : ℕ → Sym} {q' w' s' : ℕ → BitVec 64} (hq : ∀ k < 6, (q k).eval env = q' k)
    (hw : ∀ k < 3, (w k).eval env = w' k) {k : ℕ} (hs : (s k).eval env = s' k) :
    (mlOut q w s k).eval env = mlVal q' w' s' k := by
  have h := fun t ↦ eval_mlSlotS hq hw (env := env) t
  rw [mlOut, mlVal, carry_eq, ← hs]
  show (s k).eval env ^^^ ((if k < 8 then mlSlotS q w .clmul k else Sym.lit 0).eval env ^^^
    (if 0 < k ∧ k ≤ 8 then mlSlotS q w .clmulhi (k - 1) else Sym.lit 0).eval env) = _
  congr 2
  · split_ifs with h1
    · exact (h k).1
    · rfl
  · split_ifs with h1
    · exact (h (k - 1)).2
    · rfl

/-! ## `to_poly` -/

omit [Kraken.Labels] in
theorem zext8_toNat (x : BitVec 64) : ((UnOp.zext .W8).apply .W32 x).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  simp [BitVec.toNat_setWidth]
  omega

omit [Kraken.Labels] in
theorem tri_toNat {a : BitVec 64} (h : a.toNat < 256) :
    (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 a (BitVec.ofNat 64 2))).toNat = 3 * a.toNat ∧
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 a (BinOp.apply .mul .W64 a (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat =
      24 * a.toNat := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The byte `j` of the element `e`. -/
theorem ebZ_val {e : F192} (hv : ∀ t < 3, env.load 3 (8 * t) 8 = toLimbs e t) {j : Nat} (hj : j < 24) :
    ((ebZ j).eval env).toNat = (toLimbs e (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff := by
  show ((UnOp.zext .W8).apply .W32 (BinOp.apply .shr .W64 (env.load 3 (8 * (j / 8)) 8) (BitVec.ofNat 64 (8 * (j % 8))))).toNat = _
  have hc : shiftCount .W64 (BitVec.ofNat 64 (8 * (j % 8))) = 8 * (j % 8) :=
    (by decide : ∀ j < 24, shiftCount .W64 (BitVec.ofNat 64 (8 * (j % 8))) = 8 * (j % 8)) j hj
  have hs : ∀ x : BitVec 64, BinOp.apply .shr .W64 x (BitVec.ofNat 64 (8 * (j % 8))) = x >>> (8 * (j % 8)) := fun x ↦ by
    simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq, hc]
    rfl
  rw [zext8_toNat, hv _ (by omega), hs]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).symm

theorem ebI_lt {e : F192} (hv : ∀ t < 3, env.load 3 (8 * t) 8 = toLimbs e t) {j : Nat} (hj : j < 24) :
    ((ebI j).eval env).toNat < 766 := by
  have hz := ebZ_val hv hj
  have hb : (toLimbs e (j / 8) >>> (8 * (j % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
  have := (tri_toNat (a := (ebZ j).eval env) (by rw [hz]; exact hb)).1
  show (BinOp.apply .add .W64 ((ebZ j).eval env) (BinOp.apply .mul .W64 ((ebZ j).eval env) (BitVec.ofNat 64 2))).toNat < 766
  rw [this, hz]; omega

/-- **The sum of the 24 entries is `to_poly`'s.** -/
theorem ebS_val {e : F192} {tb : ℕ → ℕ → Limbs} (hv : ∀ t < 3, env.load 3 (8 * t) 8 = toLimbs e t)
    (ht : ∀ k < 24, ∀ b < 256, ∀ t < 3, env.load 2 (6144 * k + 24 * b + 8 * t) 8 = tb k b t) :
    ∀ t < 3, (ebS t 24).eval env = PowerBasis.toPoly tb e t := by
  have key : ∀ t < 3, ∀ n ≤ 24, (ebS t n).eval env = ((List.range n).foldl (fun p k ↦
      xorL p (tb k (((toLimbs e (k / 8)) >>> (8 * (k % 8))).toNat &&& 0xff))) fun _ ↦ 0#64) t := by
    intro t ht3 n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      have hz := ebZ_val hv (j := n) (by omega)
      have hb256 : (toLimbs e (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff < 256 := lt_of_le_of_lt Nat.and_le_right (by decide)
      have hidx : ((Sym.bin .mul .W64 (ebI n) (.lit 8)).eval env).toNat =
          24 * ((toLimbs e (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) := by
        rw [← hz]; exact (tri_toNat (by rw [hz]; exact hb256)).2
      have hl : (ebL t n).eval env = tb n ((toLimbs e (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) t := by
        show env.load 2 (6144 * n + 8 * t + ((Sym.bin .mul .W64 (ebI n) (.lit 8)).eval env).toNat) 8 = _
        rw [hidx, show 6144 * n + 8 * t + 24 * ((toLimbs e (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) =
          6144 * n + 24 * ((toLimbs e (n / 8) >>> (8 * (n % 8))).toNat &&& 0xff) + 8 * t by omega]
        exact ht n (by omega) _ hb256 t ht3
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, xorL, ← ih (by omega), ← hl]
      rfl
  exact fun t ht3 ↦ key t ht3 24 (Nat.le_refl _)

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
