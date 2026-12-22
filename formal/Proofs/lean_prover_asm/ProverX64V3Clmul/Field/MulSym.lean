module

public import ProverX64V3Clmul.Field.XorCanon
public import ProverAsm.FieldE.Equiv

/-!
# `F192`'s inlined kernels as symbolic values (x86-64)

The symbolic values of `F192`'s product as `gf2_64x3.rs`'s x86 kernels compute it, over the limbs
of the operands as symbolic values, in the form `XorCanon.canon` compares (`xor`, `clmul`,
`clmulhi`, shifts by a literal, the `G_SPILL` lookup as the executor writes `vpshufb`):

- `unredS a b op`: `x86_64::mul_unreduced`'s coefficients' qwords (`op = .clmul` the low ones,
  `.clmulhi` the high ones), Karatsuba's six products folded (`FieldE.karatsuba`);
- `redS lo hi`: `x86_64::reduce_lanes128`'s qword on the qwords `lo`, `hi`, its lookup a byte
  shuffle of `G_SPILL_256`'s 16 bytes by `hi >>> 60` (`shufLaneSym`);
- `mulS`, `addS`, `interpS`: the product, the sum, `multilinear::interp`.

A site's symbolic value is checked against these by `XorCanon.xeq`.
-/

namespace ProverX64V3Clmul.MulSym

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- An `F192` as three symbolic limbs. -/
structure F3 where
  s0 : Sym
  s1 : Sym
  s2 : Sym

def xr (a b : Sym) : Sym := .bin .xor .W64 a b
def shlS (a : Sym) (k : Nat) : Sym := .bin .shl .W64 a (.lit k)
def shrS (a : Sym) (k : Nat) : Sym := .bin .shr .W64 a (.lit k)

/-- The sum: the limbs' `xor`. -/
def addS (a b : F3) : F3 := ⟨xr a.s0 b.s0, xr a.s1 b.s1, xr a.s2 b.s2⟩

/-- `mul_unreduced`'s three coefficients' qwords, the low (`op = .clmul`) or the high
(`.clmulhi`) ones. -/
def unredS (op : BinOp) (a b : F3) : F3 :=
  let cl (x y : Sym) : Sym := .bin op .W64 x y
  let p0 := cl a.s0 b.s0
  let p1 := cl a.s1 b.s1
  let p2 := cl a.s2 b.s2
  let p01 := cl (xr a.s0 a.s1) (xr b.s0 b.s1)
  let p02 := cl (xr a.s0 a.s2) (xr b.s0 b.s2)
  let p12 := cl (xr a.s1 a.s2) (xr b.s1 b.s2)
  let q := xr p0 p12
  ⟨xr (xr q p1) p2, xr q p01, xr (xr p0 p1) p02⟩

/-- `G_SPILL_256`'s low 16 bytes, two qwords. -/
def gSpillLo : Nat := 0x6c77415a362d1b00
def gSpillHi : Nat := 0xc3d8eef59982b4af
def tbl : List Sym := [.lit gSpillLo, .lit gSpillHi]

/-- `z = y ^ y << 1`. -/
def zS (y : Sym) : Sym := xr (shlS y 1) y

/-- `reduce_lanes128`'s qword: `lo ^ g(hi) ^ spill`, `g(y) = z ^ z << 3`. -/
def redS (lo hi spill : Sym) : Sym := xr (xr lo (xr (zS hi) (shlS (zS hi) 3))) spill

/-- The lookup of lane `j` of the index lanes `idx`. -/
def spillS (idx : List Sym) (j : Nat) : Sym := shufLaneSym tbl idx j

/-- **The product**: `mul_unreduced`, then `reduce`. -/
def mulS (a b : F3) : F3 :=
  let lo := unredS .clmul a b
  let hi := unredS .clmulhi a b
  let i01 := [shrS hi.s0 60, shrS hi.s1 60]
  let i2 := [shrS hi.s2 60, shrS hi.s2 60]
  ⟨redS lo.s0 hi.s0 (spillS i01 0), redS lo.s1 hi.s1 (spillS i01 1), redS lo.s2 hi.s2 (spillS i2 0)⟩

/-- `multilinear::interp`: `lo + t·(lo + hi)`. -/
def interpS (lo hi t : F3) : F3 := addS lo (mulS t (addS lo hi))

end

/-! ## Soundness -/

public section

open ProverAsm.FieldE
open NativeRustcX64.Sym.Lin (xor_apply shl_apply shr_apply)
open ProverX64V3Clmul.XorCanon (clmul_apply clmulhi_apply)

variable [Kraken.Labels] (env : Env)

/-- The `F192` of three symbolic limbs. -/
@[expose] def F3.eval (a : F3) : F192 := ⟨a.s0.eval env, a.s1.eval env, a.s2.eval env⟩

theorem eval_xr (a b : Sym) : (xr a b).eval env = a.eval env ^^^ b.eval env := xor_apply _ _

theorem eval_addS (a b : F3) : (addS a b).eval env = (a.eval env).add (b.eval env) := by
  simp only [addS, F3.eval, eval_xr, F192.add]

/-- The low qwords of `mul_unreduced`'s coefficients. -/
theorem eval_unredS_lo (a b : F3) :
    (unredS .clmul a b).eval env = let u := mulUnreduced (a.eval env) (b.eval env)
      ⟨u.d0.setWidth 64, u.d1.setWidth 64, u.d2.setWidth 64⟩ := by
  simp only [unredS, F3.eval, eval_xr, mulUnreduced_eq]
  show (⟨_, _, _⟩ : F192) = _
  simp only [show ∀ x y : Sym, (Sym.bin .clmul .W64 x y).eval env = BinOp.apply .clmul .W64 (x.eval env)
    (y.eval env) from fun _ _ ↦ rfl, clmul_apply, BitVec.setWidth_xor]
  simp only [eval_xr]

/-- The high qwords. -/
theorem eval_unredS_hi (a b : F3) :
    (unredS .clmulhi a b).eval env = let u := mulUnreduced (a.eval env) (b.eval env)
      ⟨(u.d0 >>> 64).setWidth 64, (u.d1 >>> 64).setWidth 64, (u.d2 >>> 64).setWidth 64⟩ := by
  simp only [unredS, F3.eval, eval_xr, mulUnreduced_eq]
  show (⟨_, _, _⟩ : F192) = _
  simp only [show ∀ x y : Sym, (Sym.bin .clmulhi .W64 x y).eval env = BinOp.apply .clmulhi .W64
    (x.eval env) (y.eval env) from fun _ _ ↦ rfl, clmulhi_apply, BitVec.ushiftRight_xor_distrib,
    BitVec.setWidth_xor]
  simp only [eval_xr]

omit [Kraken.Labels] in
theorem toNat_shr60_lt (h : BitVec 64) : (h >>> 60).toNat < 16 := by
  have := h.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem vecOk_tbl : VecOk env tbl (n := 128) gSpill := by
  intro j hj
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, hj => omega

/-- **The lookup** of the top nibbles of `h0`, `h1`'s values. -/
theorem eval_spillS (h0 h1 : Sym) {j : Nat} (hj : j < 2) :
    (spillS [shrS h0 60, shrS h1 60] j).eval env =
      [gSpillOf (h0.eval env >>> 60), gSpillOf (h1.eval env >>> 60)].getD j 0 := by
  have hM : VecOk env [shrS h0 60, shrS h1 60] (n := 128)
      (pair (h0.eval env >>> 60) (h1.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => exact (lane_pair_zero _ _).trans (shr_apply _ (by decide)).symm
    | 1, _ => exact (lane_pair_one _ _).trans (shr_apply _ (by decide)).symm
    | k + 2, hk => omega
  have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_tbl env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left_of_eq_true _ _ (eq_true (by simp [vlanes]; omega))] at h
  rw [spillS, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane_pair_zero _ _
  | 1, _ => exact lane_pair_one _ _

omit [Kraken.Labels] in
/-- One qword of the reduction, as `redS` writes it. -/
theorem redS_eq (l h : BitVec 64) :
    l ^^^ ((h <<< 1 ^^^ h) ^^^ (h <<< 1 ^^^ h) <<< 3) ^^^ gSpillOf (h >>> 60) =
      ProverAsm.Field.reduceHalves l h := by
  have hs : ∀ x : BitVec 64, x >>> 60 >>> 1 = x >>> 61 ∧ x >>> 60 >>> 3 = x >>> 63 := fun x ↦
    ⟨XorCanon.shr_shr x 60 1, XorCanon.shr_shr x 60 3⟩
  simp only [gSpillOf, ProverAsm.Field.reduceHalves, (hs h).1, (hs h).2, BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftLeft_add]
  ac_rfl

theorem eval_shlS (y : Sym) {k : Nat} (hk : k < 64) : (shlS y k).eval env = y.eval env <<< k :=
  shl_apply _ hk

theorem eval_zS (y : Sym) : (zS y).eval env = y.eval env <<< 1 ^^^ y.eval env := by
  rw [zS, eval_xr, eval_shlS env y (by decide)]

theorem eval_redS (lo hi sp : Sym) (hsp : sp.eval env = gSpillOf (hi.eval env >>> 60)) :
    (redS lo hi sp).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) := by
  rw [redS, eval_xr, eval_xr, eval_xr, eval_zS, eval_shlS env _ (by decide), eval_zS, hsp]
  exact redS_eq _ _

/-- **The product's limbs.** -/
theorem eval_mulS (a b : F3) : (mulS a b).eval env = mul (a.eval env) (b.eval env) := by
  have hlo := eval_unredS_lo env a b
  have hhi := eval_unredS_hi env a b
  simp only [F3.eval, F192.mk.injEq] at hlo hhi
  obtain ⟨l0, l1, l2⟩ := hlo
  obtain ⟨h0, h1, h2⟩ := hhi
  rw [mul, F192Unreduced.reduce_eq]
  simp only [mulS, F3.eval]
  rw [eval_redS env _ _ _ (by rw [eval_spillS env _ _ (by decide : 0 < 2)]; rfl),
    eval_redS env _ _ _ (by rw [eval_spillS env _ _ (by decide : 1 < 2)]; rfl),
    eval_redS env _ _ _ (by rw [eval_spillS env _ _ (by decide : 0 < 2)]; rfl),
    l0, l1, l2, h0, h1, h2, reduce_eq_lanes, reduce_eq_lanes, reduce_eq_lanes,
    ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one, ProverAsm.Field.lane_zero,
    ProverAsm.Field.lane_one, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]

/-- **`interp`'s limbs.** -/
theorem eval_interpS (lo hi t : F3) :
    (interpS lo hi t).eval env = (lo.eval env).add (mul (t.eval env) ((lo.eval env).add (hi.eval env))) := by
  rw [interpS, eval_addS, eval_mulS, eval_addS]

end

end ProverX64V3Clmul.MulSym
