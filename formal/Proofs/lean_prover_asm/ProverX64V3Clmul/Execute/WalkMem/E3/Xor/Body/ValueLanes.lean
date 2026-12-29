module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ValueWalks
public import ProverX64V3Clmul.Field.Powers.Mul

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the value's lanes

- `symSubst_eval`: a term with its ghosts replaced is the term in the environment whose ghosts are
  the replacements' values.
- `valT_eval`: the value's lanes (`xorT`, `mulT`) are `arithVal`'s, `Xor`'s by `K.lane_add`,
  `Mul`'s by `Field.Powers`' reduction (`eval_cT`, `eval_c2T`) of the carry-less products
  (`FieldE.toE_mul`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Field.Powers (cT c2T cl xr lo64 hi64 eval_xr eval_cl_lo eval_cl_hi lo64_xor
  hi64_xor eval_cT eval_c2T)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load mem_load slot_above)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_call rsp_R reg_ma reg_kept atR atR_rsp
  grow_used)
open ProverAsm.FieldE (F192 F192Unreduced mul mulUnreduced mulUnreduced_eq toE_mul)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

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

/-! ## The lanes -/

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

/-- **A sum's lanes**: the summands' `xor`ed. -/
theorem laneF_add (va vb : E) : laneF (va + vb) =
    ⟨va.c0.lane.toBitVec ^^^ vb.c0.lane.toBitVec, va.c1.lane.toBitVec ^^^ vb.c1.lane.toBitVec,
      va.c2.lane.toBitVec ^^^ vb.c2.lane.toBitVec⟩ := rfl

/-- `gf2_64::reduce` of a 128-bit coefficient, by its qwords. -/
theorem reduce_halves (p : BitVec 128) :
    ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by
  rw [ProverAsm.FieldE.reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]

section
variable [Kraken.Labels] (env : Env)

theorem d0L_lo : (d0L .clmul).eval env = lo64 (mulUnreduced (opF opA env) (opF opB env)).d0 := by
  simp only [d0L, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, opF]
  ac_rfl

theorem d0L_hi : (d0L .clmulhi).eval env = hi64 (mulUnreduced (opF opA env) (opF opB env)).d0 := by
  simp only [d0L, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, opF]
  ac_rfl

theorem d1L_lo : (d1L .clmul).eval env = lo64 (mulUnreduced (opF opA env) (opF opB env)).d1 := by
  simp only [d1L, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, opF]
  ac_rfl

theorem d1L_hi : (d1L .clmulhi).eval env = hi64 (mulUnreduced (opF opA env) (opF opB env)).d1 := by
  simp only [d1L, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, opF]
  ac_rfl

theorem d2L_lo : (d2L .clmul).eval env = lo64 (mulUnreduced (opF opA env) (opF opB env)).d2 := by
  simp only [d2L, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor, opF]
  ac_rfl

theorem d2L_hi : (d2L .clmulhi).eval env = hi64 (mulUnreduced (opF opA env) (opF opB env)).d2 := by
  simp only [d2L, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor, opF]
  ac_rfl

/-- **`Mul`'s lanes** are `F192`'s `mul` of the operands'. -/
theorem mulT_eval : opF mulT env = mul (opF opA env) (opF opB env) := by
  rw [mul, ProverAsm.FieldE.F192Unreduced.reduce_eq]
  show (⟨(symSubst σM (cT 0 (.var 31) (.var 33))).eval env,
    (symSubst σM (cT 1 (.var 32) (.var 34))).eval env, (symSubst σM c2T).eval env⟩ : F192) = _
  rw [symSubst_eval, symSubst_eval, symSubst_eval,
    show cT 0 (.var 31) (.var 33) = cT 0 (.var (31 + 0)) (.var (33 + 0)) from rfl,
    show cT 1 (.var 32) (.var 34) = cT 1 (.var (31 + 1)) (.var (33 + 1)) from rfl,
    eval_cT _ (j := 0) (by decide), eval_cT _ (j := 1) (by decide), eval_c2T, reduce_halves,
    reduce_halves, reduce_halves]
  congr 1
  · exact congrArg₂ _ (d0L_lo env) (d0L_hi env)
  · exact congrArg₂ _ (d1L_lo env) (d1L_hi env)
  · exact congrArg₂ _ (d2L_lo env) (d2L_hi env)

end

/-- The value's lanes: `Xor`'s or `Mul`'s. -/
def valT (isXor : Bool) : Fin 3 → Sym := cond isXor xorT mulT

/-- **The value's lanes are `arithVal`'s**, from the operands'. -/
theorem valT_eval [Kraken.Labels] {env : Env} {va vb : E} (hA : opF opA env = laneF va)
    (hB : opF opB env = laneF vb) (isXor : Bool) :
    opF (valT isXor) env = laneF (arithVal isXor va vb) := by
  cases isXor
  · show opF mulT env = laneF (va * vb)
    rw [mulT_eval, hA, hB, laneF_mul]
  · show opF xorT env = laneF (va + vb)
    have e : ∀ j, (xorT j).eval env = (opB j).eval env ^^^ (opA j).eval env := fun j ↦
      eval_xr env _ _
    show (⟨(xorT 0).eval env, (xorT 1).eval env, (xorT 2).eval env⟩ : F192) = _
    rw [e, e, e, laneF_add, show (opA 0).eval env = _ from congrArg F192.c0 hA,
      show (opA 1).eval env = _ from congrArg F192.c1 hA,
      show (opA 2).eval env = _ from congrArg F192.c2 hA,
      show (opB 0).eval env = _ from congrArg F192.c0 hB,
      show (opB 1).eval env = _ from congrArg F192.c1 hB,
      show (opB 2).eval env = _ from congrArg F192.c2 hB]
    simp only [laneF, BitVec.xor_comm]

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
