module

public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverAsm.Mle.Eq
import all ProverX64V3Clmul.Field.Powers.Mul
import ProverAsm.FieldE.Equiv
import ProverAsm.Field.Clmul
import ProverAsm.Heavy

/-!
# A product of two elements in line, as one expression

`Field.Powers` has the product's double words and their reduction over fixed ghosts. Here they are for any operands, so a walk need not be cut inside a product.

- `rdP`, `rdQ`: a reduced double word, looked up together with another one or alone. `eval_rdP`, `eval_rdQ`.
- `d0P`, `d1P`, `d2P`: a product's double words by Karatsuba's rule, the second factor's sums given. `p0`, `p1`, `p2`: the product's limbs. `eval_prod`.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters (E)

@[expose] public section

/-- The word `lo` and the words `h0`, `h1` of two double words: number `j` of them reduced. -/
def rdP (j : Nat) (lo h0 h1 : Sym) : Sym :=
  let h := if j = 0 then h0 else h1
  xr (xr (xr lo (shufLaneSym tableLanes [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] j)) (.bin .shl .W64 (zS h) (.lit 3))) (zS h)

/-- The shifted word `h` as `vpshufd` copies it. -/
def copyS (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 h (.lit 60))) (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 h (.lit 60)) (.lit 32)) (.lit 32))

/-- A double word reduced alone: the spill. -/
def spQ (h : Sym) : Sym := shufLaneSym tableLanes [copyS h, copyS h] 0

/-- The double word `lo`, `h` reduced alone. -/
def rdQ (lo h : Sym) : Sym := xr (xr (xr lo (spQ h)) (.bin .mul .W64 (zS h) (.lit 8))) (zS h)

/-- The double words of the product of `a`, `b`, `c` and `x`, `y`, `z`; `yz`, `xy`, `xz` are the sums. -/
def d0P (op : BinOp) (a b c x y z yz : Sym) : Sym := xr (cl op c z) (xr (cl op b y) (xr (cl op (xr c b) yz) (cl op a x)))
def d1P (op : BinOp) (a b c x xy yz : Sym) : Sym := xr (cl op (xr b a) xy) (xr (cl op (xr c b) yz) (cl op a x))
def d2P (op : BinOp) (a b c x y xz : Sym) : Sym := xr (xr (cl op a x) (cl op b y)) (cl op (xr c a) xz)

/-- The limbs of the product. -/
def p0 (a b c x y z xy yz : Sym) : Sym := rdP 0 (d0P .clmul a b c x y z yz) (d0P .clmulhi a b c x y z yz) (d1P .clmulhi a b c x xy yz)
def p1 (a b c x y z xy yz : Sym) : Sym := rdP 1 (d1P .clmul a b c x xy yz) (d0P .clmulhi a b c x y z yz) (d1P .clmulhi a b c x xy yz)
def p2 (a b c x y xz : Sym) : Sym := rdQ (d2P .clmul a b c x y xz) (d2P .clmulhi a b c x y xz)

end

public section

variable [Kraken.Labels] (env : Env)

theorem eval_shr (h : Sym) : (Sym.bin .shr .W64 h (.lit 60)).eval env = h.eval env >>> 60 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

/-- The lookup of two spills. -/
theorem eval_look {j : Nat} (hj : j < 2) (h0 h1 : Sym) :
    (shufLaneSym tableLanes [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] j).eval env = gSpillOf ((if j = 0 then h0 else h1).eval env >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] (n := 128) (pair (h0.eval env >>> 60) (h1.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr env h0).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr env h1).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at h
  rw [← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

theorem eval_copyS (h : Sym) : (copyS h).eval env = h.eval env >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [copyS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 92 + (i - 32) = 60 + i by omega]

theorem eval_spQ (h : Sym) : (spQ h).eval env = gSpillOf (h.eval env >>> 60) := by
  have hM : VecOk env [copyS h, copyS h] (n := 128) (pair (h.eval env >>> 60) (h.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_copyS env h).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_copyS env h).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at h
  rw [spQ, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- **A double word reduced beside another.** -/
theorem eval_rdP {j : Nat} (hj : j < 2) (lo h0 h1 : Sym) : (rdP j lo h0 h1).eval env = ProverAsm.Field.reduceHalves (lo.eval env) ((if j = 0 then h0 else h1).eval env) := by
  rw [← reduce_asm]
  simp only [rdP, eval_xr, eval_look env hj, eval_zS]
  rw [show ∀ s : Sym, (Sym.bin .shl .W64 s (.lit 3)).eval env = s.eval env <<< 3 from fun s ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl, eval_zS]

/-- **A double word reduced alone.** -/
theorem eval_rdQ (lo h : Sym) : (rdQ lo h).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (h.eval env) := by
  rw [← reduce_asm]
  simp only [rdQ, eval_xr, eval_spQ, eval_zS]
  rw [show ∀ s : Sym, (Sym.bin .mul .W64 s (.lit 8)).eval env = s.eval env * 8#64 from fun s ↦ by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64], eval_zS, mul8_eq]

omit [Kraken.Labels] in
/-- The reduction of a product, by words. -/
theorem reduce_halves (u : F192Unreduced) : u.reduce = ⟨ProverAsm.Field.reduceHalves (lo64 u.d0) (hi64 u.d0), ProverAsm.Field.reduceHalves (lo64 u.d1) (hi64 u.d1), ProverAsm.Field.reduceHalves (lo64 u.d2) (hi64 u.d2)⟩ := by
  have h (p : BitVec 128) : ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by rw [reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]
  rw [F192Unreduced.reduce_eq, h, h, h]

/-- **The product of two elements**, from the limbs of its factors and the sums of the second's. -/
theorem eval_prod {a b c x y z xy yz xz : Sym} {p q : E} (ha : a.eval env = (F192.ofE p).c0) (hb : b.eval env = (F192.ofE p).c1) (hc : c.eval env = (F192.ofE p).c2) (hx : x.eval env = (F192.ofE q).c0)
    (hy : y.eval env = (F192.ofE q).c1) (hz : z.eval env = (F192.ofE q).c2) (hxy : xy.eval env = (F192.ofE q).c0 ^^^ (F192.ofE q).c1) (hyz : yz.eval env = (F192.ofE q).c1 ^^^ (F192.ofE q).c2)
    (hxz : xz.eval env = (F192.ofE q).c0 ^^^ (F192.ofE q).c2) :
    (p0 a b c x y z xy yz).eval env = (F192.ofE (p * q)).c0 ∧ (p1 a b c x y z xy yz).eval env = (F192.ofE (p * q)).c1 ∧ (p2 a b c x y xz).eval env = (F192.ofE (p * q)).c2 := by
  have h : (mulUnreduced (F192.ofE p) (F192.ofE q)).reduce = F192.ofE (p * q) := by
    have h : (FieldE.mul (F192.ofE p) (F192.ofE q)).toE = p * q := toE_mul _ _
    rw [← h]
    rfl
  rw [← h, reduce_halves, p0, p1, p2, eval_rdP env (by decide), eval_rdP env (by decide), eval_rdQ]
  simp only [ite_true, show ¬ (1 = 0) by decide, ite_false]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [d0P, d1P, d2P, eval_xr, eval_cl_lo, eval_cl_hi, mulUnreduced_eq, lo64_xor, hi64_xor, ha, hb, hc, hx, hy, hz, hxy, hyz, hxz] <;>
    simp only [BitVec.xor_comm (F192.ofE p).c2, BitVec.xor_comm (F192.ofE p).c1 (F192.ofE p).c0] <;> ac_rfl

end

#guard_axioms eval_prod

end ProverAsm.Bus.X64.Table.Prove
