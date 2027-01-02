module

public import ProverAsm.Bus.X64.LeafFns.Mul

/-!
# `decompose_prove`'s products of two elements of `E`

An owned block multiplies its weight `eq_hi` by `β` and by each `w[i]`: six carry-less products (each limb's, and those of the sums of two limbs), summed into the three limbs' words (`prodS`), then each reduced
by the nibble table, here read from memory (`tab7`, region 7). `limbE`: limb `l` as the code computes it, `limbEk` with a limb added. `eval_limbE`, `eval_limbEk`: their values are the product's limbs.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.LeafFns.Mul (xo xor64 add64 clmul64 clmulhi64 shr64 shl64 mul8 nib_lt)

@[expose] public section

/-- The nibble table's two words, in region 7. -/
def tab7 : List Sym := [.load 7 0 8, .load 7 8 8]

/-- Limb `l`'s word of the carry-less products `o` of `a` and `b`, `sxy` the sum of `a`'s limbs `x` and `y`. -/
def prodS (o : BinOp) (a0 a1 a2 s01 s12 s02 b0 b1 b2 : Sym) (l : Nat) : Sym :=
  let p (x y : Sym) : Sym := .bin o .W64 x y
  if l = 0 then xo (p a2 b2) (xo (p a1 b1) (xo (p s12 (xo b2 b1)) (p a0 b0)))
  else if l = 1 then xo (p s01 (xo b1 b0)) (xo (p s12 (xo b2 b1)) (p a0 b0))
  else xo (xo (p a0 b0) (p a1 b1)) (p s02 (xo b2 b0))

/-- `2 h ^ h`. -/
def zP (h : Sym) : Sym := xo (.bin .add .W64 h h) h

/-- The high word's top nibble, and the same in both dwords of a lane. -/
def nibP (h : Sym) : Sym := .bin .shr .W64 h (.lit 60)
def nib2P (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (nibP h)) (.bin .shl .W64 (.bin .shr .W64 (nibP h) (.lit 32)) (.lit 32))

/-- The word `lo`, `h` reduced, before the last sum: the table looked up for limb `l`, the limbs' high words `h0`, `h1`, `h2`. -/
def redP (lo h h0 h1 h2 : Sym) (l : Nat) : Sym :=
  if l = 2 then xo (xo lo (shufLaneSym tab7 [nib2P h2, nib2P h2] 0)) (.bin .mul .W64 (zP h) (.lit 8))
  else xo (xo lo (shufLaneSym tab7 [nibP h0, nibP h1] l)) (.bin .shl .W64 (zP h) (.lit 3))

/-- **Limb `l` of the product** `a · b`, as the code computes it. -/
def limbE (a0 a1 a2 s01 s12 s02 b0 b1 b2 : Sym) (l : Nat) : Sym :=
  let h := prodS .clmulhi a0 a1 a2 s01 s12 s02 b0 b1 b2
  xo (redP (prodS .clmul a0 a1 a2 s01 s12 s02 b0 b1 b2 l) (h l) (h 0) (h 1) (h 2) l) (zP (h l))

/-- **Limb `l` of `k + a · b`**. -/
def limbEk (a0 a1 a2 s01 s12 s02 b0 b1 b2 k : Sym) (l : Nat) : Sym :=
  let h := prodS .clmulhi a0 a1 a2 s01 s12 s02 b0 b1 b2
  xo (xo (redP (prodS .clmul a0 a1 a2 s01 s12 s02 b0 b1 b2 l) (h l) (h 0) (h 1) (h 2) l) k) (zP (h l))

/-- Limb `l` of `x`. -/
def lw (x : E) (l : Nat) : BitVec 64 := if l = 0 then lw0 x else if l = 1 then lw1 x else lw2 x

section
variable [Kraken.Labels] {env : Env} {a0 a1 a2 s01 s12 s02 b0 b1 b2 k : Sym} {a b : E}

/-- The symbols are `a`'s limbs and their sums, and `b`'s limbs. -/
structure LimbsOk (env : Env) (a0 a1 a2 s01 s12 s02 b0 b1 b2 : Sym) (a b : E) : Prop where
  a0 : a0.eval env = lw0 a
  a1 : a1.eval env = lw1 a
  a2 : a2.eval env = lw2 a
  s01 : s01.eval env = lw1 a ^^^ lw0 a
  s12 : s12.eval env = lw2 a ^^^ lw1 a
  s02 : s02.eval env = lw2 a ^^^ lw0 a
  b0 : b0.eval env = lw0 b
  b1 : b1.eval env = lw1 b
  b2 : b2.eval env = lw2 b

theorem eval_nib2P {h : Sym} : (nib2P h).eval env = h.eval env >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nib2P, nibP, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _
    (show 60 < 64 by decide), shiftCount_lit .W64 _ (show 32 < 64 by decide), Width.bits,
    BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    congr 1
    omega

theorem eval_nibP {h : Sym} : (nibP h).eval env = h.eval env >>> 60 := by
  show BinOp.apply .shr .W64 (h.eval env) (BitVec.ofNat 64 60) = _
  rw [shr64 _ (by decide)]

theorem eval_shuf7 (ht : VecOk env tab7 tabVec) {m : List Sym} {j : Nat} (hj : j < 2) {x : BitVec 64} (hx : (vlaneAt m j).eval env = x >>> 60) :
    (shufLaneSym tab7 m j).eval env = spill (x >>> 60) :=
  shuf_spill_of ht (vecOk_ofInt (k := 128) (by decide) m) hj ((vecOk_ofInt (env := env) (k := 128) (by decide) m j (by omega)).trans hx) (nib_lt x)

theorem eval_zP {h : Sym} : (zP h).eval env = (h.eval env + h.eval env) ^^^ h.eval env := by
  simp only [zP, xo, Sym.eval, xor64, add64]

/-- The reduction's value before the last sum. -/
theorem eval_redP (ht : VecOk env tab7 tabVec) {lo : Sym} {h : Nat → Sym} {l : Nat} (hl : l < 3) :
    (redP lo (h l) (h 0) (h 1) (h 2) l).eval env ^^^ (zP (h l)).eval env = red (lo.eval env) ((h l).eval env) := by
  rw [red_asm]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl with rfl | rfl | rfl
  · have hs := eval_shuf7 ht (m := [nibP (h 0), nibP (h 1)]) (j := 0) (by decide) (x := (h 0).eval env) eval_nibP
    simp only [redP, xo, Sym.eval, xor64, hs, eval_zP, show (0 = 2) = False from by simp, ite_false]
    rw [shl64 _ (by decide)]
    ac_rfl
  · have hs := eval_shuf7 ht (m := [nibP (h 0), nibP (h 1)]) (j := 1) (by decide) (x := (h 1).eval env) eval_nibP
    simp only [redP, xo, Sym.eval, xor64, hs, eval_zP, show (1 = 2) = False from by simp, ite_false]
    rw [shl64 _ (by decide)]
    ac_rfl
  · have hs := eval_shuf7 ht (m := [nib2P (h 2), nib2P (h 2)]) (j := 0) (by decide) (x := (h 2).eval env) eval_nib2P
    simp only [redP, xo, Sym.eval, xor64, hs, eval_zP, ite_true]
    rw [mul8]
    ac_rfl

/-- **The products' words reduced are the product's limbs.** -/
theorem eval_prodS (h : LimbsOk env a0 a1 a2 s01 s12 s02 b0 b1 b2 a b) {l : Nat} (hl : l < 3) :
    red ((prodS .clmul a0 a1 a2 s01 s12 s02 b0 b1 b2 l).eval env) ((prodS .clmulhi a0 a1 a2 s01 s12 s02 b0 b1 b2 l).eval env) = lw (a * b) l := by
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hl with rfl | rfl | rfl
  · show _ = lw0 (a * b)
    rw [mul_c0]
    simp only [prodS, xo, Sym.eval, xor64, clmul64, clmulhi64, h.a0, h.a1, h.a2, h.s12, h.b0, h.b1, h.b2, ite_true]
    rw [BitVec.xor_comm (lw2 a), BitVec.xor_comm (lw2 b)]
    congr 1 <;> ac_rfl
  · show _ = lw1 (a * b)
    rw [mul_c1]
    simp only [prodS, xo, Sym.eval, xor64, clmul64, clmulhi64, h.a0, h.s01, h.s12, h.b0, h.b1, h.b2, ite_true, show (1 = 0) = False from by simp, ite_false]
    rw [BitVec.xor_comm (lw2 a), BitVec.xor_comm (lw2 b), BitVec.xor_comm (lw1 a) (lw0 a), BitVec.xor_comm (lw1 b) (lw0 b)]
    congr 1 <;> ac_rfl
  · show _ = lw2 (a * b)
    rw [mul_c2]
    simp only [prodS, xo, Sym.eval, xor64, clmul64, clmulhi64, h.a0, h.a1, h.s02, h.b0, h.b1, h.b2, show (2 = 0) = False from by simp, show (2 = 1) = False from by simp, ite_false]
    rw [BitVec.xor_comm (lw2 a), BitVec.xor_comm (lw2 b)]

/-- **A product's limb.** -/
theorem eval_limbE (ht : VecOk env tab7 tabVec) (h : LimbsOk env a0 a1 a2 s01 s12 s02 b0 b1 b2 a b) {l : Nat} (hl : l < 3) :
    (limbE a0 a1 a2 s01 s12 s02 b0 b1 b2 l).eval env = lw (a * b) l := by
  rw [← eval_prodS h hl, ← eval_redP ht (h := prodS .clmulhi a0 a1 a2 s01 s12 s02 b0 b1 b2) hl]
  exact xor64 _ _

/-- **A product's limb added to `k`.** -/
theorem eval_limbEk (ht : VecOk env tab7 tabVec) (h : LimbsOk env a0 a1 a2 s01 s12 s02 b0 b1 b2 a b) {l : Nat} (hl : l < 3) {c : E} (hk : k.eval env = lw c l) :
    (limbEk a0 a1 a2 s01 s12 s02 b0 b1 b2 k l).eval env = lw (c + a * b) l := by
  have e : lw (c + a * b) l = lw c l ^^^ lw (a * b) l := by
    unfold lw
    split
    · exact k_add _ _
    · split
      · exact k_add _ _
      · exact k_add _ _
  rw [e, ← hk, ← eval_prodS h hl, ← eval_redP ht (h := prodS .clmulhi a0 a1 a2 s01 s12 s02 b0 b1 b2) hl]
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 _ _) _ = _
  rw [xor64, xor64]
  ac_rfl

end

end

end ProverAsm.Bus.X64.Balance.Decompose
