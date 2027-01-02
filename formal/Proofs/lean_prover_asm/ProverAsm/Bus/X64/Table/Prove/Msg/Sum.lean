module

public import ProverAsm.Bus.X64.Table.Prove.Product
import all ProverX64V3Clmul.Field.Powers.Mul
import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.FieldE.Equiv
import ProverAsm.Field.Clmul
import ProverAsm.Heavy

/-!
# A product added to a sum, as one expression

The code adds a product's reduced double word to what was there in the middle of the reduction. `accP`, `accQ`: such a limb, for the two ways of the reduction. `eval_acc`: a product of two elements and the sum.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters (E)

@[expose] public section

/-- Number `j` of two double words (the low word `lo`, the high words `h0`, `h1`) reduced, and `s`. -/
def accP (j : Nat) (lo h0 h1 s : Sym) : Sym :=
  let h := if j = 0 then h0 else h1
  xr (xr (xr lo (shufLaneSym tableLanes [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] j)) (.bin .shl .W64 (zS h) (.lit 3))) (xr (zS h) s)

/-- The double word `lo`, `h` reduced alone, and `s`. -/
def accQ (lo h s : Sym) : Sym := xr (xr (xr lo (.bin .shl .W64 (zS h) (.lit 3))) (xr (spQ h) s)) (zS h)

/-- The last double word of a product, its terms in the other order. -/
def d2R (op : BinOp) (a b c x y xz : Sym) : Sym := xr (cl op (xr c a) xz) (xr (cl op a x) (cl op b y))

/-- The limbs of `s + p * q`, for `p` with the limbs `a`, `b`, `c` and `q` with `x`, `y`, `z` and their sums. -/
def a0 (a b c x y z xy yz s : Sym) : Sym := accP 0 (d0P .clmul a b c x y z yz) (d0P .clmulhi a b c x y z yz) (d1P .clmulhi a b c x xy yz) s
def a1 (a b c x y z xy yz s : Sym) : Sym := accP 1 (d1P .clmul a b c x xy yz) (d0P .clmulhi a b c x y z yz) (d1P .clmulhi a b c x xy yz) s

/-- The first two double words with the terms in another order, and the limbs with them. -/
def d0L (op : BinOp) (a b c x y z yz : Sym) : Sym := xr (xr (cl op b y) (xr (cl op a x) (cl op (xr c b) yz))) (cl op c z)
def d1L (op : BinOp) (a b c x xy yz : Sym) : Sym := xr (cl op (xr b a) xy) (xr (cl op a x) (cl op (xr c b) yz))
def a0L (a b c x y z xy yz s : Sym) : Sym := accP 0 (d0L .clmul a b c x y z yz) (d0L .clmulhi a b c x y z yz) (d1L .clmulhi a b c x xy yz) s
def a1L (a b c x y z xy yz s : Sym) : Sym := accP 1 (d1L .clmul a b c x xy yz) (d0L .clmulhi a b c x y z yz) (d1L .clmulhi a b c x xy yz) s
def a2 (a b c x y xz s : Sym) : Sym := accQ (d2R .clmul a b c x y xz) (d2R .clmulhi a b c x y xz) s

end

public section

variable [Kraken.Labels] (env : Env)

theorem eval_accP (j : Nat) (lo h0 h1 s : Sym) : (accP j lo h0 h1 s).eval env = (rdP j lo h0 h1).eval env ^^^ s.eval env := by
  simp only [accP, rdP, eval_xr]
  ac_rfl

theorem eval_accQ (lo h s : Sym) : (accQ lo h s).eval env = (rdQ lo h).eval env ^^^ s.eval env := by
  rw [eval_rdQ, ← reduce_asm]
  simp only [accQ, eval_xr, eval_spQ, eval_zS]
  rw [show ∀ s : Sym, (Sym.bin .shl .W64 s (.lit 3)).eval env = s.eval env <<< 3 from fun s ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl, eval_zS]
  ac_rfl

theorem eval_d2R {op : BinOp} (a b c x y xz : Sym) : (d2R op a b c x y xz).eval env = (d2P op a b c x y xz).eval env := by
  simp only [d2R, d2P, eval_xr]
  exact BitVec.xor_comm _ _

theorem eval_d0L {op : BinOp} (a b c x y z yz : Sym) : (d0L op a b c x y z yz).eval env = (d0P op a b c x y z yz).eval env := by
  simp only [d0L, d0P, eval_xr]
  ac_rfl

theorem eval_d1L {op : BinOp} (a b c x xy yz : Sym) : (d1L op a b c x xy yz).eval env = (d1P op a b c x xy yz).eval env := by
  simp only [d1L, d1P, eval_xr]
  ac_rfl

theorem eval_a01 (a b c x y z xy yz s : Sym) : (a0L a b c x y z xy yz s).eval env = (a0 a b c x y z xy yz s).eval env ∧ (a1L a b c x y z xy yz s).eval env = (a1 a b c x y z xy yz s).eval env := by
  constructor
  · rw [a0L, a0, eval_accP, eval_accP, eval_rdP env (by decide), eval_rdP env (by decide)]
    simp only [ite_true, eval_d0L]
  · rw [a1L, a1, eval_accP, eval_accP, eval_rdP env (by decide), eval_rdP env (by decide)]
    simp only [show ¬ (1 = 0) by decide, ite_false, eval_d1L]

/-- **A sum and a product**, from the limbs of the factors and the sums of the second's. -/
theorem eval_acc {a b c x y z xy yz xz s0 s1 s2 : Sym} {p q t : E} (ha : a.eval env = (F192.ofE p).c0) (hb : b.eval env = (F192.ofE p).c1) (hc : c.eval env = (F192.ofE p).c2) (hx : x.eval env = (F192.ofE q).c0)
    (hy : y.eval env = (F192.ofE q).c1) (hz : z.eval env = (F192.ofE q).c2) (hxy : xy.eval env = (F192.ofE q).c0 ^^^ (F192.ofE q).c1) (hyz : yz.eval env = (F192.ofE q).c1 ^^^ (F192.ofE q).c2)
    (hxz : xz.eval env = (F192.ofE q).c0 ^^^ (F192.ofE q).c2) (h0 : s0.eval env = (F192.ofE t).c0) (h1 : s1.eval env = (F192.ofE t).c1) (h2 : s2.eval env = (F192.ofE t).c2) :
    (a0 a b c x y z xy yz s0).eval env = (F192.ofE (t + p * q)).c0 ∧ (a1 a b c x y z xy yz s1).eval env = (F192.ofE (t + p * q)).c1 ∧ (a2 a b c x y xz s2).eval env = (F192.ofE (t + p * q)).c2 := by
  obtain ⟨e0, e1, e2⟩ := eval_prod env ha hb hc hx hy hz hxy hyz hxz
  obtain ⟨l0, l1, l2⟩ := limbs_add t (p * q)
  rw [l0, l1, l2, a0, a1, a2, eval_accP, eval_accP, eval_accQ, h0, h1, h2, ← e0, ← e1, ← e2, p0, p1, p2, eval_rdQ, eval_rdQ, eval_d2R, eval_d2R]
  exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩

end

#guard_axioms eval_acc

end ProverAsm.Bus.X64.Table.Prove
