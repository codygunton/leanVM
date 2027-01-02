module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
import all ProverX64V3Clmul.Field.Powers.Mul
import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.FieldE.Equiv
import ProverAsm.Field.Clmul
import ProverAsm.Heavy

/-!
# Two products added to a sum, as one expression

The code adds the reduced double words of two products in the middle of their reductions. `mix0`, `mix1`, `mix2`: the limbs, for the factors `1 + z`, `p` and `z`, `q`. `eval_mix`: their values. `pickS`: a word that `vblendvpd` chose.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers
open ProverAsm.Mle (F192.ofE)
open LeanVM.Parameters (E)

@[expose] public section

/-- A word as `vpshufd` copies it. -/
def cpS (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h (.lit 32)) (.lit 32))

/-- The spills of two double words, looked up; number `j`. -/
def spS (h0 h1 : Sym) (j : Nat) : Sym := shufLaneSym tableLanes [.bin .shr .W64 h0 (.lit 60), .bin .shr .W64 h1 (.lit 60)] j

/-- `zS h`, shifted by three. -/
def s3 (h : Sym) : Sym := .bin .shl .W64 (zS h) (.lit 3)

/-- Two reduced double words and `s`: number `j` of the pairs. -/
def mixP (j : Nat) (lo h0 h1 lo' h0' h1' s : Sym) : Sym :=
  let h := if j = 0 then h0 else h1
  let h' := if j = 0 then h0' else h1'
  xr (xr (xr (xr lo (spS h0 h1 j)) (s3 h)) (xr (xr (xr (xr lo' (spS h0' h1' j)) (s3 h')) (zS h')) (zS h))) s

/-- The last two double words. -/
def mixQ (lo h lo' h' s : Sym) : Sym := xr (xr (xr lo s) (xr (xr lo' (spQ h)) (spQ h'))) (xr (xr (zS h) (s3 h)) (cpS (xr (zS h') (s3 h'))))

/-- The double words of the first product. -/
def e0 (op : BinOp) (a b c x y z : Sym) : Sym := xr (xr (cl op c z) (cl op b y)) (xr (cl op (xr c b) (xr y z)) (cl op a x))
def e1 (op : BinOp) (a b c x y z : Sym) : Sym := xr (cl op (xr a b) (xr y x)) (xr (cl op (xr c b) (xr y z)) (cl op a x))
def e2 (op : BinOp) (a b c x y z : Sym) : Sym := xr (xr (cl op a x) (cl op b y)) (cl op (xr c a) (xr x z))

/-- The double words of the second product. -/
def f0 (op : BinOp) (a b c x y z : Sym) : Sym := xr (xr (cl op b y) (cl op c z)) (xr (cl op a x) (cl op (xr b c) (xr y (cpS z))))
def f1 (op : BinOp) (a b c x y z : Sym) : Sym := xr (cl op (xr b a) (xr y x)) (xr (cl op a x) (cl op (xr b c) (xr y (cpS z))))
def f2 (op : BinOp) (a b c x y z : Sym) : Sym := xr (cl op (xr a c) (xr x (cpS z))) (xr (cl op a x) (cl op b y))

/-- The limbs of `s + (1 + (a, b, c)) * (x, y, z) + (a, b, c) * (u, v, w)`. -/
def mix0 (a b c x y z u v w s : Sym) : Sym := let a' := xr a (.lit 1)
  mixP 0 (e0 .clmul a' b c x y z) (e0 .clmulhi a' b c x y z) (e1 .clmulhi a' b c x y z) (f0 .clmul a b c u v w) (f0 .clmulhi a b c u v w) (f1 .clmulhi a b c u v w) s
def mix1 (a b c x y z u v w s : Sym) : Sym := let a' := xr a (.lit 1)
  mixP 1 (e1 .clmul a' b c x y z) (e0 .clmulhi a' b c x y z) (e1 .clmulhi a' b c x y z) (f1 .clmul a b c u v w) (f0 .clmulhi a b c u v w) (f1 .clmulhi a b c u v w) s
def mix2 (a b c x y z u v w s : Sym) : Sym := let a' := xr a (.lit 1)
  mixQ (e2 .clmul a' b c x y z) (e2 .clmulhi a' b c x y z) (f2 .clmul a b c u v w) (f2 .clmulhi a b c u v w) s

/-- The test that the limbs `a`, `b`, `c` are zero. -/
def zeroS (a b c : Sym) : SBool := .cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 b a) c) (.lit 0)

/-- The mask of `vblendvpd`: the answer's bit in the sign. -/
def maskS (a b c : Sym) : Sym :=
  let t : Sym := .un .trunc .W8 (.un .trunc .W32 (.bin .merge .W8 a (.ite (zeroS a b c) (.lit 1) (.lit 0))))
  let t2 : Sym := .bin .or .W64 t (.bin .shl .W64 t (.lit 8))
  let t4 : Sym := .bin .or .W64 t2 (.bin .shl .W64 t2 (.lit 16))
  .bin .shl .W64 (.bin .or .W64 t4 (.bin .shl .W64 t4 (.lit 32))) (.lit 63)

/-- The word that it chose: `y` if the limbs are zero, else `x`. -/
def pickS (a b c x y : Sym) : Sym := .ite (.cmp .ult .W64 (maskS a b c) (.lit 9223372036854775808)) x y

end

public section

variable [Kraken.Labels] (env : Env)

theorem eval_cpS (h : Sym) : (cpS h).eval env = h.eval env := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [cpS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega]

theorem eval_mixP (j : Nat) (lo h0 h1 lo' h0' h1' s : Sym) : (mixP j lo h0 h1 lo' h0' h1' s).eval env = s.eval env ^^^ ((rdP j lo h0 h1).eval env ^^^ (rdP j lo' h0' h1').eval env) := by
  simp only [mixP, rdP, spS, s3, eval_xr]
  ac_rfl

theorem eval_s3 (h : Sym) : (s3 h).eval env = (zS h).eval env <<< 3 := by simp only [s3, Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

theorem eval_mixQ (lo h lo' h' s : Sym) : (mixQ lo h lo' h' s).eval env = s.eval env ^^^ ((rdQ lo h).eval env ^^^ (rdQ lo' h').eval env) := by
  rw [eval_rdQ, eval_rdQ, ← reduce_asm, ← reduce_asm]
  simp only [mixQ, eval_xr, eval_spQ, eval_cpS, eval_s3, eval_zS]
  ac_rfl

/-- **Two products and a sum.** -/
theorem eval_mix {a b c x y z u v w s0 s1 s2 : Sym} {g p q t : E} (ha : a.eval env = (F192.ofE g).c0) (hb : b.eval env = (F192.ofE g).c1) (hc : c.eval env = (F192.ofE g).c2) (hx : x.eval env = (F192.ofE p).c0)
    (hy : y.eval env = (F192.ofE p).c1) (hz : z.eval env = (F192.ofE p).c2) (hu : u.eval env = (F192.ofE q).c0) (hv : v.eval env = (F192.ofE q).c1) (hw : w.eval env = (F192.ofE q).c2)
    (h0 : s0.eval env = (F192.ofE t).c0) (h1 : s1.eval env = (F192.ofE t).c1) (h2 : s2.eval env = (F192.ofE t).c2) :
    (mix0 a b c x y z u v w s0).eval env = (F192.ofE (t + ((1 + g) * p + g * q))).c0 ∧ (mix1 a b c x y z u v w s1).eval env = (F192.ofE (t + ((1 + g) * p + g * q))).c1 ∧
      (mix2 a b c x y z u v w s2).eval env = (F192.ofE (t + ((1 + g) * p + g * q))).c2 := by
  obtain ⟨o0, o1, o2⟩ := limbs_one
  obtain ⟨k0, k1, k2⟩ := limbs_add 1 g
  have ha' : (xr a (.lit 1)).eval env = (F192.ofE (1 + g)).c0 := by rw [k0, o0, eval_xr, ha, BitVec.xor_comm]; rfl
  have hb' : b.eval env = (F192.ofE (1 + g)).c1 := by rw [k1, o1, hb, BitVec.zero_xor]
  have hc' : c.eval env = (F192.ofE (1 + g)).c2 := by rw [k2, o2, hc, BitVec.zero_xor]
  obtain ⟨p0', p1', p2'⟩ := eval_prod env (xy := xr y x) (yz := xr y z) (xz := xr x z) ha' hb' hc' hx hy hz (by rw [eval_xr, hx, hy, BitVec.xor_comm]) (by rw [eval_xr, hy, hz]) (by rw [eval_xr, hx, hz])
  obtain ⟨q0', q1', q2'⟩ := eval_prod env (xy := xr v u) (yz := xr v (cpS w)) (xz := xr u (cpS w)) ha hb hc hu hv hw (by rw [eval_xr, hu, hv, BitVec.xor_comm]) (by rw [eval_xr, eval_cpS, hv, hw]) (by rw [eval_xr, eval_cpS, hu, hw])
  obtain ⟨m0, m1, m2⟩ := limbs_add ((1 + g) * p) (g * q)
  obtain ⟨l0, l1, l2⟩ := limbs_add t ((1 + g) * p + g * q)
  have n10 : ¬ (1 = 0) := by decide
  rw [l0, l1, l2, m0, m1, m2, ← p0', ← p1', ← p2', ← q0', ← q1', ← q2', mix0, mix1, mix2, eval_mixP, eval_mixP, eval_mixQ, h0, h1, h2]
  simp only [p0, p1, p2, eval_rdP env (show 0 < 2 by decide), eval_rdP env (show 1 < 2 by decide), eval_rdQ, ite_true, n10, ite_false]
  refine ⟨congrArg₂ _ rfl (congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)), congrArg₂ _ rfl (congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)), congrArg₂ _ rfl (congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_))⟩ <;>
    simp only [e0, e1, e2, f0, f1, f2, d0P, d1P, d2P, eval_xr, eval_cl_lo, eval_cl_hi, eval_cpS] <;>
    simp only [BitVec.xor_comm (c.eval env) (b.eval env), BitVec.xor_comm (b.eval env) (a.eval env), BitVec.xor_comm (c.eval env) (a.eval env), BitVec.xor_comm (b.eval env) (a.eval env ^^^ (Sym.lit 1).eval env)] <;> ac_rfl

/-- The test for zero, of an element. -/
theorem eval_zeroS {a b c : Sym} {g : E} (ha : a.eval env = (F192.ofE g).c0) (hb : b.eval env = (F192.ofE g).c1) (hc : c.eval env = (F192.ofE g).c2) : (zeroS a b c).eval env = decide (g = 0) := by
  have e : g = 0 ↔ (F192.ofE g).c0 = 0#64 ∧ (F192.ofE g).c1 = 0#64 ∧ (F192.ofE g).c2 = 0#64 := by
    have z : F192.ofE 0 = ⟨0, 0, 0⟩ := rfl
    constructor
    · rintro rfl
      rw [z]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      have : F192.ofE g = F192.ofE 0 := by rw [z]; cases h : F192.ofE g; rw [h] at h1 h2 h3; simp_all
      have := congrArg (·.toE) this
      simpa using this
  show CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.or.apply .W64 (b.eval env) (a.eval env)) (c.eval env)) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, ha, hb, hc]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, e]
  show _ = 0#64 ↔ _
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  tauto

theorem eval_pickS {a b c x y : Sym} {g : E} (ha : a.eval env = (F192.ofE g).c0) (hb : b.eval env = (F192.ofE g).c1) (hc : c.eval env = (F192.ofE g).c2) : (pickS a b c x y).eval env = if g = 0 then y.eval env else x.eval env := by
  have hz := eval_zeroS env ha hb hc
  have ht : (Sym.un .trunc .W8 (.un .trunc .W32 (.bin .merge .W8 a (.ite (zeroS a b c) (.lit 1) (.lit 0))))).eval env = if g = 0 then 1#64 else 0#64 := by
    show UnOp.trunc.apply .W8 (UnOp.trunc.apply .W32 (BinOp.merge.apply .W8 (a.eval env) (if (zeroS a b c).eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) = _
    have key : ∀ x y : BitVec 64, UnOp.trunc.apply .W8 (UnOp.trunc.apply .W32 (BinOp.merge.apply .W8 x y)) = (y.setWidth 8).setWidth 64 := fun x y ↦ by
      have h : (x.replaceLow (y.setWidth 8)).setWidth 8 = y.setWidth 8 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth]
        change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y.setWidth 8).getLsbD i)) = _
        rw [BitVec.getLsbD_append]
        simp [hi, show i < 64 by omega]
      have h' : UnOp.trunc.apply .W8 (UnOp.trunc.apply .W32 (BinOp.merge.apply .W8 x y)) = ((x.replaceLow (y.setWidth 8)).setWidth 8).setWidth 64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases h8 : i < 8
        · simp [BinOp.apply, UnOp.apply, ext, low, Width.bits, h8]
        · simp [BinOp.apply, UnOp.apply, ext, low, Width.bits, h8]
      rw [h', h]
    rw [key, hz]
    by_cases h : g = 0 <;> simp [h]
  have hm : CmpOp.ult.apply .W64 ((maskS a b c).eval env) (BitVec.ofNat 64 9223372036854775808) = !decide (g = 0) := by
    have e : (maskS a b c).eval env = (fun t : BitVec 64 ↦ let t2 := BinOp.or.apply .W64 t (BinOp.shl.apply .W64 t (BitVec.ofNat 64 8)); let t4 := BinOp.or.apply .W64 t2 (BinOp.shl.apply .W64 t2 (BitVec.ofNat 64 16))
      BinOp.shl.apply .W64 (BinOp.or.apply .W64 t4 (BinOp.shl.apply .W64 t4 (BitVec.ofNat 64 32))) (BitVec.ofNat 64 63)) (if g = 0 then 1#64 else 0#64) := by rw [← ht]; rfl
    rw [e]
    by_cases h : g = 0
    · simp only [h, ite_true]; decide
    · simp only [h, ite_false]; decide
  show (if CmpOp.ult.apply .W64 ((maskS a b c).eval env) (BitVec.ofNat 64 9223372036854775808) = true then _ else _) = _
  rw [hm]
  by_cases h : g = 0 <;> simp [h]

end

#guard_axioms eval_mix
#guard_axioms eval_pickS

end ProverAsm.Bus.X64.Table.Prove
