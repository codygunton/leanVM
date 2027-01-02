module

public import ProverX64V3Clmul.KeccakGkr.SlotFold.NextExec
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Mul
public import ProverAsm.Model.KeccakGkr.Open.Model
public meta import ProverX64V3Clmul.KeccakGkr.SlotFold.NextExec
public meta import ProverX64V3Clmul.KeccakGkr.SlotWeights.Mul
public import ProverX64V3Clmul.Mle.EqEval.Facts

/-!
# `FlatMap::next`'s entry, as the symbolic executor writes it

At the entry's cut `nC`, `c` is in the iterator (region 2, offsets `8`, `16`, `24`), `lo` and `hi`
are regions 4 and 5. The walk to `aC` multiplies `c` by `d = lo + hi` with `F192`'s product inlined:
the unreduced product's qwords (`σA`, ghosts `44` to `49`) are `mulUnreduced c d`'s (`eval_d0L` …,
`mulUnreduced_eq`). The walk from `aC` reduces them (`gf2_64::reduce`, `Powers.reduce_asm`, the
`vpshufb` lookups `sL`, `tL`) and adds `lo`: the stored limbs are `lo + c · (lo + hi)`'s
(`stored_eq`), that is `interp lo hi c` (`ofE_interp`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (cl xr lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr
  reduce_asm vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt eval_shr60 tableLanes)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (zS maskOf eval_zS eval_maskOf)

@[expose] public section

/-- A word of region `r` at `o`. -/
abbrev ld (r o : Nat) : Sym := .load r o 8

/-- `d = lo + hi`'s limbs, as the walk xors them. -/
def dP0 : Sym := xr (ld 4 0) (ld 5 0)
def dP1 : Sym := xr (ld 4 8) (ld 5 8)
def dP2 : Sym := xr (ld 5 16) (ld 4 16)

/-- `d_0`'s qword (`op`): `p_2 + p_1 + p_0 + p_12`. -/
def d0L (op : BinOp) : Sym :=
  xr (cl op (ld 2 24) dP2) (xr (cl op (ld 2 16) dP1) (xr (cl op (ld 2 8) dP0)
    (cl op (xr (ld 2 24) (ld 2 16)) (xr dP2 dP1))))

/-- `d_1`'s qword (`op`): `p_01 + p_0 + p_12`. -/
def d1L (op : BinOp) : Sym :=
  xr (cl op (xr (ld 2 16) (ld 2 8)) (xr dP1 dP0)) (xr (cl op (ld 2 8) dP0)
    (cl op (xr (ld 2 24) (ld 2 16)) (xr dP2 dP1)))

/-- `d_2`'s qword (`op`): `p_0 + p_1 + p_02`. -/
def d2L (op : BinOp) : Sym :=
  xr (xr (cl op (ld 2 8) dP0) (cl op (ld 2 16) dP1)) (cl op (xr (ld 2 24) (ld 2 8)) (xr dP2 dP0))

/-- The unreduced product's qwords at `aC`. -/
def σA : List (Nat × Sym) :=
  [(25, ld 4 0), (26, ld 4 8), (27, ld 4 16), (44, laneOf wN.S0 .mm4 0), (45, laneOf wN.S0 .mm4 1), (46, laneOf wN.S0 .mm2 0),
    (47, laneOf wN.S0 .mm2 1), (48, laneOf wN.S0 .mm1 0), (49, laneOf wN.S0 .mm1 1)]

def σAx : List (Nat × Sym) :=
  [(25, ld 4 0), (26, ld 4 8), (27, ld 4 16), (44, d0L .clmul), (45, d1L .clmul), (46, d0L .clmulhi), (47, d1L .clmulhi), (48, d2L .clmul),
    (49, d2L .clmulhi)]

/-- `vpshufb`'s lookup of `d_0`'s and `d_1`'s top nibbles. -/
def sL (j : Nat) : Sym :=
  shufLaneSym tableLanes [.bin .shr .W64 (.var 46) (.lit 60), .bin .shr .W64 (.var 47) (.lit 60)] j

/-- `vpshufb`'s lookup of `d_2`'s top nibble. -/
def tL : Sym := shufLaneSym tableLanes [maskOf (.var 49), maskOf (.var 49)] 0

/-- Limb `j < 2` of the entry: `lo_j` plus `d_j` reduced. -/
def cL (j : Nat) : Sym :=
  xr (xr (xr (.var (44 + j)) (sL j)) (.bin .shl .W64 (zS (.var (46 + j))) (.lit 3)))
    (xr (zS (.var (46 + j))) (.var (25 + j)))

/-- Limb `2`: `lo_2` plus `d_2` reduced. -/
def c2L : Sym :=
  xr (xr (zS (.var 49)) (.var 27)) (xr (xr (.var 48) tL) (.bin .mul .W64 (zS (.var 49)) (.lit 8)))

end

public section

theorem σA_eq : σA = σAx := by heavy_decide

theorem ok_n : edgeOkF 18 σA nC aC 6 wN.S0 [(1, 0, 8)] = true ∧
    (nC.dirty ++ [(1, 0, 8)]).all (covered σA [] nC aC) = true ∧
    wN.S0.mem = [⟨1, 0, 8, .lit 1⟩] := by heavy_decide

/-- **The entry's stores**: the result's `8`, `16`, `24`. -/
theorem wA_store : wA.S0.mem = [⟨1, 24, 8, c2L⟩, ⟨1, 16, 8, cL 1⟩, ⟨1, 8, 8, cL 0⟩] := by
  heavy_decide

end

/-! ## The values -/

public section
variable [Kraken.Labels] (env : Env)

/-- `c` in the iterator. -/
@[expose] def cV : F192 := ⟨(ld 2 8).eval env, (ld 2 16).eval env, (ld 2 24).eval env⟩
/-- `lo`, `hi`. -/
@[expose] def loV : F192 := ⟨(ld 4 0).eval env, (ld 4 8).eval env, (ld 4 16).eval env⟩
@[expose] def hiV : F192 := ⟨(ld 5 0).eval env, (ld 5 8).eval env, (ld 5 16).eval env⟩

theorem eval_d0L_lo : (d0L .clmul).eval env = lo64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d0 := by
  simp only [d0L, dP0, dP1, dP2, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, cV, loV, hiV, F192.add]
  ac_rfl

theorem eval_d0L_hi : (d0L .clmulhi).eval env = hi64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d0 := by
  simp only [d0L, dP0, dP1, dP2, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, cV, loV, hiV, F192.add]
  ac_rfl

theorem eval_d1L_lo : (d1L .clmul).eval env = lo64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d1 := by
  simp only [d1L, dP0, dP1, dP2, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, cV, loV, hiV, F192.add]
  ac_rfl

theorem eval_d1L_hi : (d1L .clmulhi).eval env = hi64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d1 := by
  simp only [d1L, dP0, dP1, dP2, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, cV, loV, hiV, F192.add]
  ac_rfl

theorem eval_d2L_lo : (d2L .clmul).eval env = lo64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d2 := by
  simp only [d2L, dP0, dP1, dP2, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, cV, loV, hiV, F192.add]
  ac_rfl

theorem eval_d2L_hi : (d2L .clmulhi).eval env = hi64 (mulUnreduced (cV env) ((loV env).add (hiV env))).d2 := by
  simp only [d2L, dP0, dP1, dP2, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, cV, loV, hiV, F192.add]
  ac_rfl

/-- The ghosts at `aC`: `lo`'s limbs, the unreduced product's qwords. -/
structure AVals (v : Nat → BitVec 64) (lo : F192) (u : F192Unreduced) : Prop where
  g25 : v 25 = lo.c0
  g26 : v 26 = lo.c1
  g27 : v 27 = lo.c2
  g44 : v 44 = lo64 u.d0
  g45 : v 45 = lo64 u.d1
  g46 : v 46 = hi64 u.d0
  g47 : v 47 = hi64 u.d1
  g48 : v 48 = lo64 u.d2
  g49 : v 49 = hi64 u.d2

variable {env}

/-- The lookup of `d_0`'s and `d_1`'s top nibbles. -/
theorem eval_sL {j : Nat} (hj : j < 2) :
    (sL j).eval env = gSpillOf (env.vars (46 + j) >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 (.var 46) (.lit 60), .bin .shr .W64 (.var 47) (.lit 60)]
      (n := 128) (pair (env.vars 46 >>> 60) (env.vars 47 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60 env 46).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60 env 47).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at hv
  rw [sL, ← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

/-- The lookup of `d_2`'s top nibble. -/
theorem eval_tL : tL.eval env = gSpillOf (env.vars 49 >>> 60) := by
  have hM : VecOk env [maskOf (.var 49), maskOf (.var 49)] (n := 128)
      (pair (env.vars 49 >>> 60) (env.vars 49 >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ =>
      rw [lane64_pair_zero]
      show _ = (maskOf (.var 49)).eval env
      rw [eval_maskOf]; rfl
    | 1, _ =>
      rw [lane64_pair_one]
      show _ = (maskOf (.var 49)).eval env
      rw [eval_maskOf]; rfl
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at hv
  rw [tL, ← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- **Limbs `0`, `1`**: `lo_j` plus `d_j` reduced. -/
theorem eval_cL {j : Nat} (hj : j < 2) :
    (cL j).eval env = env.vars (25 + j) ^^^
      ProverAsm.Field.reduceHalves (env.vars (44 + j)) (env.vars (46 + j)) := by
  rw [← reduce_asm]
  simp only [cL, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_sL hj, eval_zS]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  ac_rfl

/-- **Limb `2`**: `lo_2` plus `d_2` reduced. -/
theorem eval_c2L : c2L.eval env = env.vars 27 ^^^
    ProverAsm.Field.reduceHalves (env.vars 48) (env.vars 49) := by
  rw [← reduce_asm]
  simp only [c2L, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_tL, eval_zS,
    ProverX64V3Clmul.Field.Powers.mul8_eq]
  ac_rfl

/-- **The stored entry is `lo + u` reduced.** -/
theorem stored_eq {lo : F192} {u : F192Unreduced} (h : AVals env.vars lo u) :
    (⟨(cL 0).eval env, (cL 1).eval env, c2L.eval env⟩ : F192) = lo.add u.reduce := by
  rw [eval_cL (by decide), eval_cL (by decide), eval_c2L, F192Unreduced.reduce_eq]
  simp only [ProverAsm.Field.reduce, Nat.add_zero, Nat.reduceAdd, h.g25, h.g26, h.g27, h.g44, h.g45,
    h.g46, h.g47, h.g48, h.g49, F192.add]

end

public section

/-- `interp lo hi c`'s limbs. -/
theorem ofE_interp (lo hi c : E) :
    ProverAsm.Mle.F192.ofE (ProverAsm.Model.KeccakGkr.interp lo hi c) =
      (ProverAsm.Mle.F192.ofE lo).add (mul (ProverAsm.Mle.F192.ofE c)
        ((ProverAsm.Mle.F192.ofE lo).add (ProverAsm.Mle.F192.ofE hi))) := by
  rw [← ProverX64V3Clmul.Mle.EqEval.ofE_toE (F192.add _ _), toE_add, toE_mul, toE_add,
    ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE]
  rfl

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Next
