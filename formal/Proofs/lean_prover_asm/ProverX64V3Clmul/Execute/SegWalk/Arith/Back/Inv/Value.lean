module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Cuts
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverAsm.Field.Clmul

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's value

The edges' ghosts (`Inv.Cuts`) as the model's `F192` arithmetic (`ProverAsm.FieldE`):

- `m`'s product (`σ1`) is `mulUnreduced` of `φ(k)` and `φ²(k)` (`eval_mD…`), the norm's `y^0`
  coefficient (`σ2`) `mulUnreduced` of `k` and `m` (`eval_nD0…`), `F64::inv`'s argument (`nRed`) its
  reduction (`eval_nRed`), `t`'s product (`σ3`) `mulBaseUnreduced` of `m` and the inverse
  (`eval_σ3`), the quotient's (`σ4`) `mulUnreduced` of `c` and `t` (`eval_qD…`);
- a product's reductions (`σB`, then `σR`) are `F192Unreduced.reduce`'s limbs (`red_of`,
  `limbs_of`), as in `Field.Powers`' loop body.

`quot_toE`: the three products and `F64::inv` give `c · k⁻¹`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr eval_cT
  eval_c2T reduce_asm mul8_eq zS c2T vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt)

@[expose] public section

/-! ## The elements -/

/-- Three ghosts as an `F192`. -/
def f3 (g : Nat → BitVec 64) (a b c : Nat) : F192 := ⟨g a, g b, g c⟩

/-- `k`: its lanes R13, `144(%rsp)`, R14. -/
abbrev kG (g : Nat → BitVec 64) : F192 := f3 g 13 23 14

/-- `φ²(k)` as the code forms it: `(k0, k1 + k2, k1)`. -/
def phi2 (g : Nat → BitVec 64) : F192 := ⟨g 13, g 23 ^^^ g 14, g 23⟩

/-- A product's unreduced qwords in the ghosts 31 to 36. -/
structure UnredAt (g : Nat → BitVec 64) (u : F192Unreduced) : Prop where
  l0 : g 31 = lo64 u.d0
  l1 : g 32 = lo64 u.d1
  h0 : g 33 = hi64 u.d0
  h1 : g 34 = hi64 u.d1
  l2 : g 35 = lo64 u.d2
  h2 : g 36 = hi64 u.d2

/-- A product's `y^0`, `y^1` limbs reduced (37, 38), `y^2`'s qwords (35, 36). -/
structure RedAt (g : Nat → BitVec 64) (u : F192Unreduced) : Prop where
  c0 : g 37 = ProverAsm.Field.reduce u.d0
  c1 : g 38 = ProverAsm.Field.reduce u.d1
  l2 : g 35 = lo64 u.d2
  h2 : g 36 = hi64 u.d2

end

public section

/-- `gf2_64::reduce` by its qwords. -/
theorem reduce_halves (p : BitVec 128) :
    ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by
  rw [ProverAsm.FieldE.reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]

/-- `φ²` of an element is `phi2`'s form of its limbs. -/
theorem frobenius_frobenius (a : F192) :
    a.frobenius.frobenius = ⟨a.c0, a.c1 ^^^ a.c2, a.c1⟩ := by
  simp only [F192.frobenius, F192.mk.injEq, true_and]
  rw [BitVec.xor_comm a.c1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `xor`'s left commutativity, for `simp`'s normal form of the products' operands. -/
theorem xor_left_comm {w : Nat} (x y z : BitVec w) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x, BitVec.xor_assoc]

theorem phi2_eq (g : Nat → BitVec 64) : phi2 g = (kG g).frobenius.frobenius := by
  rw [frobenius_frobenius]; rfl

variable [Kraken.Labels] (env : Env)

/-! ## The reductions -/

/-- **`σB`**: a product's unreduced qwords reduce to its `y^0`, `y^1` limbs. -/
theorem red_of {u : F192Unreduced} (h : UnredAt env.vars u) {g' : Nat → BitVec 64}
    (hg : ∀ j, g' j = (sv σB j).eval env) : RedAt g' u where
  c0 := by
    rw [hg 37, reduce_halves, ← h.l0, ← h.h0]
    exact eval_cT env (j := 0) (by decide)
  c1 := by
    rw [hg 38, reduce_halves, ← h.l1, ← h.h1]
    exact eval_cT env (j := 1) (by decide)
  l2 := (hg 35).trans h.l2
  h2 := (hg 36).trans h.h2

/-- **`σR j`**: the reduced limbs and `y^2` reduced are the product's, in the ghosts `j` to
`j + 2`. -/
theorem limbs_of {u : F192Unreduced} (h : RedAt env.vars u) {j : Nat}
    {g' : Nat → BitVec 64} (hg : ∀ i, g' i = (sv (σR j) i).eval env) :
    f3 g' j (j + 1) (j + 2) = u.reduce := by
  have n1 : (j + 1 == j) = false := by simp
  have n2 : (j + 2 == j) = false := by simp
  have n3 : (j + 2 == j + 1) = false := by simp
  have e0 : g' j = env.vars 37 := by
    rw [hg j]; simp [σR, sv, Sym.eval]
  have e1 : g' (j + 1) = env.vars 38 := by
    rw [hg (j + 1)]; simp [σR, sv, List.lookup, Sym.eval, n1]
  have e2 : g' (j + 2) = c2T.eval env := by
    rw [hg (j + 2)]; simp [σR, sv, List.lookup, n2, n3]
  rw [F192Unreduced.reduce_eq, f3, e0, e1, e2, eval_c2T, h.c0, h.c1, h.l2, h.h2, reduce_halves u.d2]

/-! ## `m` -/

theorem eval_mD0_lo : (mD0 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d0 := by
  simp only [mD0, mP0, mP1, mP2, mP12, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_mD0_hi : (mD0 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d0 := by
  simp only [mD0, mP0, mP1, mP2, mP12, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_mD1_lo : (mD1 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d1 := by
  simp only [mD1, mP0, mP01, mP12, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_mD1_hi : (mD1 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d1 := by
  simp only [mD1, mP0, mP01, mP12, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_mD2_lo : (mD2 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d2 := by
  simp only [mD2, mP0, mP1, mP02, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_mD2_hi : (mD2 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d2 := by
  simp only [mD2, mP0, mP1, mP02, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm]

/-- **`σ1`**: `m`'s unreduced product, `φ(k) · φ²(k)`. -/
theorem unred_m {g' : Nat → BitVec 64} (hg : ∀ j, g' j = (sv σ1 j).eval env) :
    UnredAt g' (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)) where
  l0 := (hg 31).trans (eval_mD0_lo env)
  l1 := (hg 32).trans (eval_mD1_lo env)
  h0 := (hg 33).trans (eval_mD0_hi env)
  h1 := (hg 34).trans (eval_mD1_hi env)
  l2 := (hg 35).trans (eval_mD2_lo env)
  h2 := (hg 36).trans (eval_mD2_hi env)

/-! ## The norm -/

theorem eval_nD0_lo :
    (nD0 .clmul).eval env = lo64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 := by
  simp only [nD0, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_nD0_hi :
    (nD0 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 := by
  simp only [nD0, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

/-- `nMask`: the high qword's top nibble. -/
theorem eval_nMask : nMask.eval env = env.vars 33 >>> 60 := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  have h60 : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := rfl
  simp only [nMask, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs, h60]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega]

/-- The lookup of the norm's top nibble. -/
theorem eval_nShuf :
    (shufLaneSym ProverX64V3Clmul.Field.Powers.tableLanes [nMask, nMask] 0).eval env =
      gSpillOf (env.vars 33 >>> 60) := by
  have hM : VecOk env [nMask, nMask] (n := 128) (pair (env.vars 33 >>> 60) (env.vars 33 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_nMask env).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_nMask env).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at h
  rw [← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- **`F64::inv`'s argument**: the norm's `y^0` coefficient reduced. -/
theorem eval_nRed : nRed.eval env = ProverAsm.Field.reduceHalves (env.vars 31) (env.vars 33) := by
  rw [← reduce_asm]
  simp only [nRed, Field.Powers.xr, zS, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_nShuf, mul8_eq]
  ac_rfl

/-- **`σ2`**: the norm's unreduced `y^0` coefficient. -/
theorem norm_of {g' : Nat → BitVec 64} (hg : ∀ j, g' j = (sv σ2 j).eval env) :
    g' 31 = lo64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 ∧
      g' 33 = hi64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 :=
  ⟨(hg 31).trans (eval_nD0_lo env), (hg 33).trans (eval_nD0_hi env)⟩

/-! ## `t` -/

/-- **`σ3`**: `t`'s unreduced product, `m` by the norm's inverse. -/
theorem unred_t {g' : Nat → BitVec 64} (hg : ∀ j, g' j = (sv σ3 j).eval env) :
    UnredAt g' (mulBaseUnreduced (f3 env.vars 44 45 46) (env.vars 47)) := by
  have s : ∀ {j : Nat} {v : Sym}, (sv σ3 j = v) → g' j = v.eval env := fun h ↦ (hg _).trans (by rw [h])
  rw [mulBaseUnreduced_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s (j := 31) (v := clv .clmul 44 47) (by simp [σ3, sv]), clv, eval_cl_lo]; simp only [Sym.eval, f3]
  · rw [s (j := 32) (v := clv .clmul 45 47) (by simp [σ3, sv, List.lookup_cons]), clv, eval_cl_lo]; simp only [Sym.eval, f3]
  · rw [s (j := 33) (v := clv .clmulhi 44 47) (by simp [σ3, sv, List.lookup_cons]), clv, eval_cl_hi]; simp only [Sym.eval, f3]
  · rw [s (j := 34) (v := clv .clmulhi 45 47) (by simp [σ3, sv, List.lookup_cons]), clv, eval_cl_hi]; simp only [Sym.eval, f3]
  · rw [s (j := 35) (v := clv .clmul 47 46) (by simp [σ3, sv, List.lookup_cons]), clv, eval_cl_lo]
    simp only [Sym.eval, f3]
    rw [ProverAsm.Field.clmul_comm]
  · rw [s (j := 36) (v := clv .clmulhi 47 46) (by simp [σ3, sv, List.lookup_cons]), clv, eval_cl_hi]
    simp only [Sym.eval, f3]
    rw [ProverAsm.Field.clmul_comm]

/-! ## `c · t` -/

theorem eval_qD0_lo : (qD0 .clmul).eval env = lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d0 := by
  simp only [qD0, qP0, qP1, qP2, qP12, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_qD0_hi : (qD0 .clmulhi).eval env = hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d0 := by
  simp only [qD0, qP0, qP1, qP2, qP12, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_qD1_lo : (qD1 .clmul).eval env = lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d1 := by
  simp only [qD1, qP0, qP01, qP12, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_qD1_hi : (qD1 .clmulhi).eval env = hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d1 := by
  simp only [qD1, qP0, qP01, qP12, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm]

theorem eval_qD2_lo : (qD2 .clmul).eval env = lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d2 := by
  simp only [qD2, qP0, qP1, qP02, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm]

theorem eval_qD2_hi : (qD2 .clmulhi).eval env = hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d2 := by
  simp only [qD2, qP0, qP1, qP02, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm]

/-- **`σ4`**: the quotient's unreduced product, `c · t`. -/
theorem unred_q {g' : Nat → BitVec 64} (hg : ∀ j, g' j = (sv σ4 j).eval env) :
    UnredAt g' (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)) where
  l0 := (hg 31).trans (eval_qD0_lo env)
  l1 := (hg 32).trans (eval_qD1_lo env)
  h0 := (hg 33).trans (eval_qD0_hi env)
  h1 := (hg 34).trans (eval_qD1_hi env)
  l2 := (hg 35).trans (eval_qD2_lo env)
  h2 := (hg 36).trans (eval_qD2_hi env)

end

/-! ## The quotient -/

public section

/-- A `K` word's lane, read back. -/
theorem lane_kOf (w : BitVec 64) : (kOf w).lane.toBitVec = w := rfl

/-- **The quotient**: `m = φ(k) · φ²(k)`, the inverse of the norm `k · m`'s `c0`, `t = m · n⁻¹`,
then `c · t`, is `c · k⁻¹`. -/
theorem quot_toE {k c m t q : F192} {i : BitVec 64}
    (hm : m = mul k.frobenius k.frobenius.frobenius) (hi : i = inv64 (mul k m).c0)
    (ht : t = mulBase m i) (hq : q = mul c t) : q.toE = c.toE * k.toE⁻¹ := by
  have ht' : t = ProverAsm.FieldE.inv inv64 k := by rw [ht, hi, hm]; rfl
  rw [hq, toE_mul, ht', toE_inv inv64 kOf_inv64 k]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
