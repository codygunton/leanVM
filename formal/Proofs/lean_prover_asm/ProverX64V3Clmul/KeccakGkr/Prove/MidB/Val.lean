module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
import all ProverX64V3Clmul.KeccakGkr.Prove.WalksMidP
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Seg
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Prove.WalksMidP
public meta import ProverX64V3Clmul.KeccakGkr.SlotWeights.Mul
public meta import ProverAsm.Heavy

/-!
# `Witness::prove`: the first claim's value (x86-64)

`w1669` multiplies `eq_table(&segment)[segments - 1]` (region `8`) by `output.value` (region `4`
at `72`) with `F192`'s product inlined, adds `cv` (ghosts `64`, `65`, `66`) and stores the sum at
code offset `1536` (`1552` to `1568` in the frame). `w1669_val`: at its leaf (`c1724`), the three
stored words are `valC 0`, `valC 1` and `valC2`: `cv`'s limbs `xor` the reduction of the
unreduced coefficients' qwords `valD`. `eval_valD`: those are `mulUnreduced e v`'s
(`mulUnreduced_eq`); `eval_valC`, `eval_valC2`: the reductions are `gf2_64::reduce`'s
(`Powers.reduce_asm`). So the stored element is `cv + e · v` (`val_ok`, `ValStmt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Field.Powers (cl xr zS lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi
  eval_xr reduce_asm mul8_eq vecOk_table lane64_pair_zero lane64_pair_one toNat_shr60_lt tableLanes)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (maskOf eval_maskOf mul_ofE)

@[expose] public section

/-- `e`'s limb at `o` (region `8`). -/
def ldE (o : Nat) : Sym := .load 8 o 8
/-- `v`'s limb at `o` (region `4`; `72`, `80`, `88`). -/
def ldV (o : Nat) : Sym := .load 4 o 8

/-- The unreduced product's coefficient `j`'s qword (`op`), as the walk forms it. -/
def valD (op : BinOp) : Nat → Sym
  | 0 => xr (cl op (ldE 16) (ldV 88)) (xr (cl op (ldE 8) (ldV 80))
      (xr (cl op (xr (ldE 16) (ldE 8)) (xr (ldV 88) (ldV 80))) (cl op (ldE 0) (ldV 72))))
  | 1 => xr (cl op (xr (ldE 8) (ldE 0)) (xr (ldV 80) (ldV 72)))
      (xr (cl op (xr (ldE 16) (ldE 8)) (xr (ldV 88) (ldV 80))) (cl op (ldE 0) (ldV 72)))
  | _ => xr (xr (cl op (ldE 0) (ldV 72)) (cl op (ldE 8) (ldV 80)))
      (cl op (xr (ldE 16) (ldE 0)) (xr (ldV 88) (ldV 72)))

/-- A qword's top nibble. -/
def shr60 (h : Sym) : Sym := .bin .shr .W64 h (.lit 60)

/-- `vpshufb`'s lookup of coefficients `0`'s and `1`'s high top nibbles, lane `j`. -/
def valSp (j : Nat) : Sym :=
  shufLaneSym tableLanes [shr60 (valD .clmulhi 0), shr60 (valD .clmulhi 1)] j

/-- Limb `j < 2` of the sum: `cv`'s limb `cv` and coefficient `j` reduced. -/
def valC (j : Nat) (cv : Sym) : Sym :=
  xr (xr (xr (valD .clmul j) (valSp j)) (.bin .shl .W64 (zS (valD .clmulhi j)) (.lit 3)))
    (xr (zS (valD .clmulhi j)) cv)

/-- Limb `2` of the sum: `cv`'s (ghost `66`) and coefficient `2` reduced. -/
def valC2 : Sym :=
  xr (xr (.var 66) (zS (valD .clmulhi 2)))
    (xr (xr (valD .clmul 2)
        (shufLaneSym tableLanes [maskOf (valD .clmulhi 2), maskOf (valD .clmulhi 2)] 0))
      (.bin .mul .W64 (zS (valD .clmulhi 2)) (.lit 8)))

end

public section

/-- **The stored words**: at `w1669`'s leaf, the sum's limbs. -/
theorem w1669_val : ∀ S ∈ [w1669.S0],
    wOf S 0 1552 = valC 0 (.var 64) ∧ wOf S 0 1560 = valC 1 (.var 65) ∧ wOf S 0 1568 = valC2 := by
  decide +kernel

end

/-! ## The values -/

public section

variable [Kraken.Labels] {env : Env}

/-- The factors' limbs: `e` in region `8`, `v` in region `4`. -/
@[expose] def eL (env : Env) : F192 := ⟨(ldE 0).eval env, (ldE 8).eval env, (ldE 16).eval env⟩
@[expose] def vL (env : Env) : F192 := ⟨(ldV 72).eval env, (ldV 80).eval env, (ldV 88).eval env⟩

/-- **The unreduced coefficients' qwords** are `mulUnreduced e v`'s. -/
theorem eval_valD :
    (valD .clmul 0).eval env = lo64 (mulUnreduced (eL env) (vL env)).d0 ∧
      (valD .clmulhi 0).eval env = hi64 (mulUnreduced (eL env) (vL env)).d0 ∧
      (valD .clmul 1).eval env = lo64 (mulUnreduced (eL env) (vL env)).d1 ∧
      (valD .clmulhi 1).eval env = hi64 (mulUnreduced (eL env) (vL env)).d1 ∧
      (valD .clmul 2).eval env = lo64 (mulUnreduced (eL env) (vL env)).d2 ∧
      (valD .clmulhi 2).eval env = hi64 (mulUnreduced (eL env) (vL env)).d2 := by
  simp only [valD, eval_xr, eval_cl_lo, eval_cl_hi, mulUnreduced_eq, lo64_xor, hi64_xor, eL, vL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ac_rfl

theorem eval_shr60 (h : Sym) : (shr60 h).eval env = h.eval env >>> 60 := by
  simp only [shr60, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

/-- The lookup of coefficients `0`'s and `1`'s high top nibbles. -/
theorem eval_valSp {j : Nat} (hj : j < 2) :
    (valSp j).eval env = gSpillOf ((valD .clmulhi j).eval env >>> 60) := by
  have hM : VecOk env [shr60 (valD .clmulhi 0), shr60 (valD .clmulhi 1)] (n := 128)
      (pair ((valD .clmulhi 0).eval env >>> 60) ((valD .clmulhi 1).eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_shr60 _).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_shr60 _).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j
    (by simp [AvxWidth.bits]; omega)
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at hv
  rw [valSp, ← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  match j, hj with
  | 0, _ => exact lane64_pair_zero _ _
  | 1, _ => exact lane64_pair_one _ _

/-- The lookup of coefficient `2`'s high top nibble. -/
theorem eval_valSp2 :
    (shufLaneSym tableLanes [maskOf (valD .clmulhi 2), maskOf (valD .clmulhi 2)] 0).eval env =
      gSpillOf ((valD .clmulhi 2).eval env >>> 60) := by
  have hM : VecOk env [maskOf (valD .clmulhi 2), maskOf (valD .clmulhi 2)] (n := 128)
      (pair ((valD .clmulhi 2).eval env >>> 60) ((valD .clmulhi 2).eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_maskOf _).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_maskOf _).symm
    | k + 2, hk => omega
  have hv := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at hv
  rw [← hv, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

/-- **Limbs `0` and `1`**: `cv`'s `xor` coefficient `j` reduced. -/
theorem eval_valC {j : Nat} (hj : j < 2) (cv : Sym) :
    (valC j cv).eval env = cv.eval env ^^^
      ProverAsm.Field.reduceHalves ((valD .clmul j).eval env) ((valD .clmulhi j).eval env) := by
  rw [← reduce_asm]
  simp only [valC, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_valSp hj, zS]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  ac_rfl

/-- **Limb `2`**: `cv`'s `xor` coefficient `2` reduced. -/
theorem eval_valC2 :
    valC2.eval env = env.vars 66 ^^^
      ProverAsm.Field.reduceHalves ((valD .clmul 2).eval env) ((valD .clmulhi 2).eval env) := by
  rw [← reduce_asm]
  simp only [valC2, eval_xr, Sym.eval, BinOp.apply, low_W64, ext_W64, eval_valSp2, zS,
    mul8_eq]
  -- `z = h + h ^ h` an atom, which `ac_rfl` would reorder under the shift on one side only.
  generalize (valD .clmulhi 2).eval env + (valD .clmulhi 2).eval env ^^^
    (valD .clmulhi 2).eval env = z
  ac_rfl

/-- The product's limbs: the coefficients reduced. -/
theorem mul_eLvL : mul (eL env) (vL env) =
    ⟨ProverAsm.Field.reduceHalves ((valD .clmul 0).eval env) ((valD .clmulhi 0).eval env),
      ProverAsm.Field.reduceHalves ((valD .clmul 1).eval env) ((valD .clmulhi 1).eval env),
      ProverAsm.Field.reduceHalves ((valD .clmul 2).eval env) ((valD .clmulhi 2).eval env)⟩ := by
  obtain ⟨h0, h0', h1, h1', h2, h2'⟩ := eval_valD (env := env)
  rw [mul, F192Unreduced.reduce_eq, h0, h0', h1, h1', h2, h2']
  rfl

omit [Kraken.Labels] in
/-- The limbs of a sum of elements: the `xor` of their limbs. -/
theorem ofE_add (a b : E) :
    ProverAsm.Mle.F192.ofE (a + b) = (ProverAsm.Mle.F192.ofE a).add (ProverAsm.Mle.F192.ofE b) := by
  have h := congrArg ProverAsm.Mle.F192.ofE
    (toE_add (ProverAsm.Mle.F192.ofE a) (ProverAsm.Mle.F192.ofE b))
  rw [ProverAsm.Mle.F192.toE_ofE, ProverAsm.Mle.F192.toE_ofE] at h
  exact h.symm

omit [Kraken.Labels] in
theorem bv_of_toNat {x : BitVec 64} {k : K} (h : x.toNat = k.lane.toNat) : x = k.lane.toBitVec :=
  BitVec.eq_of_toNat_eq h

end

/-! ## The statement -/

public section

/-- **(b) The first claim's value**: the words `w1669` stores at code offset `1536` are
`cv + e · v`'s limbs. -/
theorem val_ok [Kraken.Labels] : ValStmt := by
  intro env e v cv he0 he8 he16 hv0 hv8 hv16 hc0 hc1 hc2 S hS
  have hE : eL env = ProverAsm.Mle.F192.ofE e := by
    simp only [eL, ProverAsm.Mle.F192.ofE, ldE, bv_of_toNat he0, bv_of_toNat he8,
      bv_of_toNat he16]
  have hV : vL env = ProverAsm.Mle.F192.ofE v := by
    simp only [vL, ProverAsm.Mle.F192.ofE, ldV, bv_of_toNat hv0, bv_of_toNat hv8,
      bv_of_toNat hv16]
  -- The sum's limbs: `cv`'s `xor` the product's.
  have key : ProverAsm.Mle.F192.ofE (cv + e * v) =
      (⟨env.vars 64, env.vars 65, env.vars 66⟩ : F192).add (mul (eL env) (vL env)) := by
    rw [hE, hV, mul_ofE, ofE_add, bv_of_toNat hc0, bv_of_toNat hc1, bv_of_toNat hc2]
    rfl
  have hk := key
  rw [mul_eLvL] at hk
  have h0 := congrArg F192.c0 hk
  have h1 := congrArg F192.c1 hk
  have h2 := congrArg F192.c2 hk
  simp only [F192.add] at h0 h1 h2
  obtain ⟨hw0, hw1, hw2⟩ := w1669_val S hS
  rw [hw0, hw1, hw2, eval_valC (by decide), eval_valC (by decide), eval_valC2]
  exact ⟨congrArg BitVec.toNat h0.symm, congrArg BitVec.toNat h1.symm,
    congrArg BitVec.toNat h2.symm⟩

end

#guard_axioms val_ok

end ProverX64V3Clmul.KeccakGkr.Prove
