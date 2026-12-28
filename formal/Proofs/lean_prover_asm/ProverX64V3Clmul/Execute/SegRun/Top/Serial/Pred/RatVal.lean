module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.RatCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Model
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverAsm.Field.Clmul
public import ProverAsm.FieldE.Model
public import ProverAsm.FieldE.Equiv

/-!
# `segments::run`'s serial part (x86-64): `predict`'s ratio, its value

The terms of `RatCuts` as the model's `F192` arithmetic (`ProverAsm.FieldE`): `m = φ(k) · φ²(k)`, `F64::inv`'s argument
the norm's `c0`, `t = m · n⁻¹`, the quotient `c · t = c · k⁻¹` (`quot_toE`), and the code's two limb tests (`q1_ev`,
`q2_ev`). As `walk::<Mem>`'s back-solve proves them for its copy of the inlined code.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr eval_cT
  eval_c2T reduce_asm mul8_eq zS cT c2T vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt)

@[expose] public section

/-! ## Ghosts replaced -/

section
variable [Kraken.Labels]

/-- The environment whose ghosts are `σ`'s values in `env`. -/
def substEnv (σ : Nat → Sym) (env : Env) : Env := { env with vars := fun i ↦ (σ i).eval env }

mutual

theorem symSubst_eval (σ : Nat → Sym) (env : Env) :
    ∀ t : Sym, (symSubst σ t).eval env = t.eval (substEnv σ env)
  | .lit _ => rfl
  | .reg _ => rfl
  | .var _ => rfl
  | .ptr _ _ => rfl
  | .label _ => rfl
  | .load _ _ _ => rfl
  | .loadx r o idx n => by
    simp only [symSubst, Sym.eval, symSubst_eval σ env idx]
    rfl
  | .retAddr => rfl
  | .vreg _ _ => rfl
  | .bin op w a b => by simp only [symSubst, Sym.eval, symSubst_eval σ env a, symSubst_eval σ env b]
  | .un op w a => by simp only [symSubst, Sym.eval, symSubst_eval σ env a]
  | .tern op w a b c => by
    simp only [symSubst, Sym.eval, symSubst_eval σ env a, symSubst_eval σ env b,
      symSubst_eval σ env c]
  | .ite c a b => by
    simp only [symSubst, Sym.eval, boolSubst_eval σ env c, symSubst_eval σ env a,
      symSubst_eval σ env b]

theorem boolSubst_eval (σ : Nat → Sym) (env : Env) :
    ∀ b : SBool, (boolSubst σ b).eval env = b.eval (substEnv σ env)
  | .lit _ => rfl
  | .not b => by simp only [boolSubst, SBool.eval, boolSubst_eval σ env b]
  | .and b c => by simp only [boolSubst, SBool.eval, boolSubst_eval σ env b, boolSubst_eval σ env c]
  | .or b c => by simp only [boolSubst, SBool.eval, boolSubst_eval σ env b, boolSubst_eval σ env c]
  | .beq b c => by simp only [boolSubst, SBool.eval, boolSubst_eval σ env b, boolSubst_eval σ env c]
  | .ite c a b => by
    simp only [boolSubst, SBool.eval, boolSubst_eval σ env c, boolSubst_eval σ env a,
      boolSubst_eval σ env b]
  | .cmp op w a b => by simp only [boolSubst, SBool.eval, symSubst_eval σ env a, symSubst_eval σ env b]
  | .msb w a => by simp only [boolSubst, SBool.eval, symSubst_eval σ env a]
  | .flagCF => rfl
  | .flagZF => rfl
  | .flagSF => rfl
  | .flagOF => rfl

end

/-- Three lanes' values. -/
def opF (t : Fin 3 → Sym) (env : Env) : F192 := ⟨(t 0).eval env, (t 1).eval env, (t 2).eval env⟩

end

/-- A word's lanes. -/
def laneF (v : E) : F192 := ⟨v.c0.lane.toBitVec, v.c1.lane.toBitVec, v.c2.lane.toBitVec⟩

theorem ofNat_lane (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [show x.toNat = x.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A product's lanes**: `F192`'s `mul` of the factors'. -/
theorem laneF_mul (va vb : E) : laneF (va * vb) = mul (laneF va) (laneF vb) := by
  have h := toE_mul (laneF va) (laneF vb)
  have ha : (laneF va).toE = va := rfl
  have hb : (laneF vb).toE = vb := rfl
  rw [ha, hb] at h
  rw [← h]
  rfl

/-- `gf2_64::reduce` of a 128-bit coefficient, by its qwords. -/
theorem reduce_halves (p : BitVec 128) :
    ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by
  rw [ProverAsm.FieldE.reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]

/-! ## The algebra -/

/-- `φ²` of an element by its limbs. -/
theorem frobenius_frobenius (a : F192) :
    a.frobenius.frobenius = ⟨a.c0, a.c1 ^^^ a.c2, a.c1⟩ := by
  simp only [F192.frobenius, F192.mk.injEq, true_and]
  rw [BitVec.xor_comm a.c1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- `xor`'s left commutativity, for `simp`'s normal form of the products' operands. -/
theorem xor_left_comm' {w : Nat} (x y z : BitVec w) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x, BitVec.xor_assoc]

/-- **The quotient**: `m = φ(k) · φ²(k)`, the inverse of the norm `k · m`'s `c0`, `t = m · n⁻¹`,
then `c · t`, is `c · k⁻¹`. -/
theorem quot_toE {k c m t q : F192} {i : BitVec 64}
    (hm : m = mul k.frobenius k.frobenius.frobenius) (hi : i = inv64 (mul k m).c0)
    (ht : t = mulBase m i) (hq : q = mul c t) : q.toE = c.toE * k.toE⁻¹ := by
  have ht' : t = ProverAsm.FieldE.inv inv64 k := by rw [ht, hi, hm]; rfl
  rw [hq, toE_mul, ht', toE_inv inv64 kOf_inv64 k]

/-- A product's unreduced qwords in the ghosts 31 to 36. -/
structure UnredAt (g : Nat → BitVec 64) (u : F192Unreduced) : Prop where
  l0 : g 31 = lo64 u.d0
  l1 : g 32 = lo64 u.d1
  h0 : g 33 = hi64 u.d0
  h1 : g 34 = hi64 u.d1
  l2 : g 35 = lo64 u.d2
  h2 : g 36 = hi64 u.d2

section
variable [Kraken.Labels]

/-- **A product's lanes** (`BQ.red`) from its unreduced qwords. -/
theorem red_eval {E : Env} {u : F192Unreduced} (h : UnredAt E.vars u) :
    opF BQ.red E = u.reduce := by
  rw [F192Unreduced.reduce_eq]
  show (⟨(cT 0 (.var (31 + 0)) (.var (33 + 0))).eval E, (cT 1 (.var (31 + 1)) (.var (33 + 1))).eval E,
    c2T.eval E⟩ : F192) = _
  rw [eval_cT E (j := 0) (by decide), eval_cT E (j := 1) (by decide), eval_c2T, reduce_halves u.d0,
    reduce_halves u.d1, reduce_halves u.d2]
  show (⟨ProverAsm.Field.reduceHalves (E.vars 31) (E.vars 33),
    ProverAsm.Field.reduceHalves (E.vars 32) (E.vars 34),
    ProverAsm.Field.reduceHalves (E.vars 35) (E.vars 36)⟩ : F192) = _
  rw [h.l0, h.h0, h.l1, h.h1, h.l2, h.h2]

namespace BQ

/-- Three ghosts as an `F192`. -/
def f3 (g : Nat → BitVec 64) (a b c : Nat) : F192 := ⟨g a, g b, g c⟩

/-- `k`: the ghosts 13, 23, 14. -/
abbrev kG (g : Nat → BitVec 64) : F192 := f3 g 13 23 14

/-- `φ²(k)` as the code forms it: `(k0, k1 + k2, k1)`. -/
def phi2 (g : Nat → BitVec 64) : F192 := ⟨g 13, g 23 ^^^ g 14, g 23⟩

omit [Kraken.Labels] in
theorem phi2_eq (g : Nat → BitVec 64) : phi2 g = (kG g).frobenius.frobenius := by
  rw [frobenius_frobenius]; rfl

variable (env : Env)

theorem eval_mD0_lo :
    (mD0 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d0 := by
  simp only [mD0, mP0, mP1, mP2, mP12, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_mD0_hi :
    (mD0 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d0 := by
  simp only [mD0, mP0, mP1, mP2, mP12, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_mD1_lo :
    (mD1 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d1 := by
  simp only [mD1, mP0, mP01, mP12, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_mD1_hi :
    (mD1 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d1 := by
  simp only [mD1, mP0, mP01, mP12, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_mD2_lo :
    (mD2 .clmul).eval env = lo64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d2 := by
  simp only [mD2, mP0, mP1, mP02, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_mD2_hi :
    (mD2 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars).frobenius (phi2 env.vars)).d2 := by
  simp only [mD2, mP0, mP1, mP02, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3, phi2, F192.frobenius]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_nD0_lo :
    (nD0 .clmul).eval env = lo64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 := by
  simp only [nD0, clv, k12, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_nD0_hi :
    (nD0 .clmulhi).eval env = hi64 (mulUnreduced (kG env.vars) (f3 env.vars 44 45 46)).d0 := by
  simp only [nD0, clv, k12, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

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
  simp only [nRed, ProverX64V3Clmul.Field.Powers.xr, zS, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_nShuf, mul8_eq]
  ac_rfl

theorem eval_qD0_lo : (qD0 .clmul).eval env =
    lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d0 := by
  simp only [qD0, qP0, qP1, qP2, qP12, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor,
    Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_qD0_hi : (qD0 .clmulhi).eval env =
    hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d0 := by
  simp only [qD0, qP0, qP1, qP2, qP12, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor,
    Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_qD1_lo : (qD1 .clmul).eval env =
    lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d1 := by
  simp only [qD1, qP0, qP01, qP12, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_qD1_hi : (qD1 .clmulhi).eval env =
    hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d1 := by
  simp only [qD1, qP0, qP01, qP12, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm, xor_left_comm']

theorem eval_qD2_lo : (qD2 .clmul).eval env =
    lo64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d2 := by
  simp only [qD2, qP0, qP1, qP02, clv, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm]

theorem eval_qD2_hi : (qD2 .clmulhi).eval env =
    hi64 (mulUnreduced (f3 env.vars 40 41 42) (f3 env.vars 48 49 50)).d2 := by
  simp only [qD2, qP0, qP1, qP02, clv, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, Sym.eval, f3]
  simp only [BitVec.xor_comm]

end BQ

/-! ## The lanes -/

/-- `k = c1.word`'s lanes. -/
def kOfEnv (env : Env) : F192 := ⟨env.vars 159, env.vars 160, env.vars 161⟩

/-- `m`'s lanes. -/
def mOfEnv (env : Env) : F192 := ⟨env.vars 251, env.vars 252, env.vars 250⟩

/-- `c = c2.word`'s lanes. -/
def cOfEnv (env : Env) : F192 := ⟨env.vars 184, env.vars 185, env.vars 183⟩

/-- `t`'s lanes. -/
def tOfEnv (env : Env) : F192 := ⟨env.vars 253, env.vars 254, env.vars 255⟩

variable (env : Env)

/-- **`m`'s lanes** are `φ(k) · φ²(k)`. -/
theorem mT_eval : opF BQ.mT env = mul (kOfEnv env).frobenius (kOfEnv env).frobenius.frobenius := by
  set E1 := substEnv BQ.σk env
  have hk : BQ.kG E1.vars = kOfEnv env := rfl
  have hp : BQ.phi2 E1.vars = (kOfEnv env).frobenius.frobenius := by rw [BQ.phi2_eq, hk]
  have h : UnredAt (substEnv BQ.σm E1).vars
      (mulUnreduced (kOfEnv env).frobenius (kOfEnv env).frobenius.frobenius) := by
    rw [← hp, ← hk]
    exact ⟨BQ.eval_mD0_lo E1, BQ.eval_mD1_lo E1, BQ.eval_mD0_hi E1, BQ.eval_mD1_hi E1,
      BQ.eval_mD2_lo E1, BQ.eval_mD2_hi E1⟩
  show (⟨(BQ.mT 0).eval env, (BQ.mT 1).eval env, (BQ.mT 2).eval env⟩ : F192) = _
  simp only [BQ.mT, symSubst_eval]
  exact red_eval h

/-- **`F64::inv`'s argument** is the norm `k · m`'s `c0`. -/
theorem rdiT_eval : BQ.rdiT.eval env = (mul (kOfEnv env) (mOfEnv env)).c0 := by
  simp only [BQ.rdiT, symSubst_eval]
  rw [BQ.eval_nRed, mul, F192Unreduced.reduce_eq]
  show _ = ProverAsm.Field.reduce (mulUnreduced (kOfEnv env) (mOfEnv env)).d0
  rw [reduce_halves]
  exact congrArg₂ _ (BQ.eval_nD0_lo (substEnv BQ.σkm env)) (BQ.eval_nD0_hi (substEnv BQ.σkm env))

/-- **`t`'s lanes** are `mul_base` of `m` and the inverse in RAX. -/
theorem tT_eval : opF BQ.tT env = mulBase (mOfEnv env) (env.vars 173) := by
  set E1 := substEnv BQ.σi env
  have v44 : (Sym.var 44).eval E1 = (mOfEnv env).c0 := rfl
  have v45 : (Sym.var 45).eval E1 = (mOfEnv env).c1 := rfl
  have v46 : (Sym.var 46).eval E1 = (mOfEnv env).c2 := rfl
  have v47 : (Sym.var 47).eval E1 = env.vars 173 := rfl
  have hc : ∀ a b : Nat, (BQ.clv .clmul a b).eval E1 =
      lo64 (BitVec.clmul ((Sym.var a).eval E1) ((Sym.var b).eval E1)) := fun a b ↦ eval_cl_lo E1 _ _
  have hh : ∀ a b : Nat, (BQ.clv .clmulhi a b).eval E1 =
      hi64 (BitVec.clmul ((Sym.var a).eval E1) ((Sym.var b).eval E1)) := fun a b ↦ eval_cl_hi E1 _ _
  have g : ∀ j, (substEnv BQ.σt E1).vars j = (BQ.σt j).eval E1 := fun _ ↦ rfl
  have h : UnredAt (substEnv BQ.σt E1).vars (mulBaseUnreduced (mOfEnv env) (env.vars 173)) := by
    rw [mulBaseUnreduced_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g, show BQ.σt 31 = BQ.clv .clmul 44 47 from rfl, hc, v44, v47]
    · rw [g, show BQ.σt 32 = BQ.clv .clmul 45 47 from rfl, hc, v45, v47]
    · rw [g, show BQ.σt 33 = BQ.clv .clmulhi 44 47 from rfl, hh, v44, v47]
    · rw [g, show BQ.σt 34 = BQ.clv .clmulhi 45 47 from rfl, hh, v45, v47]
    · rw [g, show BQ.σt 35 = BQ.clv .clmul 47 46 from rfl, hc, v46, v47,
        ProverAsm.Field.clmul_comm]
    · rw [g, show BQ.σt 36 = BQ.clv .clmulhi 47 46 from rfl, hh, v46, v47,
        ProverAsm.Field.clmul_comm]
  show (⟨(BQ.tT 0).eval env, (BQ.tT 1).eval env, (BQ.tT 2).eval env⟩ : F192) = _
  simp only [BQ.tT, symSubst_eval]
  exact red_eval h

/-- **The quotient's lanes** are `c · t`. -/
theorem qT_eval : opF BQ.qT env = mul (cOfEnv env) (tOfEnv env) := by
  set E1 := substEnv BQ.σct env
  have h : UnredAt (substEnv BQ.σq E1).vars (mulUnreduced (cOfEnv env) (tOfEnv env)) :=
    ⟨BQ.eval_qD0_lo E1, BQ.eval_qD1_lo E1, BQ.eval_qD0_hi E1, BQ.eval_qD1_hi E1,
      BQ.eval_qD2_lo E1, BQ.eval_qD2_hi E1⟩
  show (⟨(BQ.qT 0).eval env, (BQ.qT 1).eval env, (BQ.qT 2).eval env⟩ : F192) = _
  simp only [BQ.qT, symSubst_eval]
  exact red_eval h

/-- **The second limb's test.** -/
theorem q1_ev : BQ.q1C.eval env = !((mul (cOfEnv env) (tOfEnv env)).c1 == 0) := by
  have h : (BQ.qT 1).eval env = (mul (cOfEnv env) (tOfEnv env)).c1 := congrArg F192.c1 (qT_eval env)
  simp only [BQ.q1C, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h, BitVec.and_self]
  rfl

/-- **The third limb's test.** -/
theorem q2_ev : BQ.q2C.eval env = !((mul (cOfEnv env) (tOfEnv env)).c2 == 0) := by
  have h : (BQ.qT 2).eval env = (mul (cOfEnv env) (tOfEnv env)).c2 := congrArg F192.c2 (qT_eval env)
  rw [← h]
  have key : ∀ x y : BitVec 64, (x == y) = ((x ^^^ y) == 0) := fun x y ↦ by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h ↦ by rw [h, BitVec.xor_self]; rfl, fun h ↦ by
      have : x ^^^ y ^^^ y = 0 ^^^ y := by rw [h]
      rwa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, show (0 : BitVec 64) ^^^ y = y from BitVec.zero_xor] at this⟩
  show (!(_ == _)) = _
  rw [low_W64, low_W64, key]
  simp only [BQ.qT, BQ.red, c2T, symSubst, Sym.eval, BinOp.apply, low_W64, ext_W64]

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
