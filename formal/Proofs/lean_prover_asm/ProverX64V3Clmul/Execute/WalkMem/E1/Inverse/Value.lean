module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Inverse.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotValue

/-!
# `walk::<Mem>`'s `Inverse` handler (x86-64): the inverse's value

The terms of `Inverse.Walks` (`BI.mT`, `BI.rdiT`, `BI.tT`) as the model's `F192` arithmetic, as
`E3.Xor`'s quotient (`BackQuotValue`) has them with the word in R15, RBX, R14:

- `mI_eval`: `m`'s lanes are `φ(k) · φ²(k)`;
- `rdiI_eval`: `F64::inv`'s argument is the norm `k · m`'s `c0`;
- `tI_eval`: `t` is `mul_base` of `m` and the inverse;
- `inv_toE`: together, `k⁻¹`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1.Inverse

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (opF substEnv symSubst_eval red_eval UnredAt)
open ProverX64V3Clmul.Field.Powers (lo64 hi64 eval_cl_lo eval_cl_hi)

@[expose] public section

section
variable [Kraken.Labels]

/-- `k`'s lanes at `1325`: R15, RBX, R14. -/
def kOf (env : Env) : F192 := ⟨env.regs .r15, env.regs .rbx, env.regs .r14⟩

/-- `k`'s lanes at `1383`: XMM0's lane `0`, RBX, R14. -/
def kOfC (env : Env) : F192 := ⟨(Sym.vreg .mm0 0).eval env, env.regs .rbx, env.regs .r14⟩

/-- `m`'s lanes at `1383`: XMM7's lanes, RSI. -/
def mOfC (env : Env) : F192 := ⟨(Sym.vreg .mm7 0).eval env, (Sym.vreg .mm7 1).eval env, env.regs .rsi⟩

/-- `m`'s lanes at `1412`: `112(%rsp)`, `120(%rsp)`, `96(%rsp)`. -/
def mOfEnv (env : Env) : F192 := ⟨env.load 0 120 8, env.load 0 128 8, env.load 0 104 8⟩

variable (env : Env)

/-- **`m`'s lanes** are `φ(k) · φ²(k)`. -/
theorem mI_eval : opF BI.mT env = mul (kOf env).frobenius (kOf env).frobenius.frobenius := by
  set E1 := substEnv BI.σk env
  have hk : E3.Xor.BQ.kG E1.vars = kOf env := rfl
  have hp : E3.Xor.BQ.phi2 E1.vars = (kOf env).frobenius.frobenius := by
    rw [E3.Xor.BQ.phi2_eq, hk]
  have h : UnredAt (substEnv E3.Xor.BQ.σm E1).vars
      (mulUnreduced (kOf env).frobenius (kOf env).frobenius.frobenius) := by
    rw [← hp, ← hk]
    exact ⟨E3.Xor.BQ.eval_mD0_lo E1, E3.Xor.BQ.eval_mD1_lo E1, E3.Xor.BQ.eval_mD0_hi E1,
      E3.Xor.BQ.eval_mD1_hi E1, E3.Xor.BQ.eval_mD2_lo E1, E3.Xor.BQ.eval_mD2_hi E1⟩
  show (⟨(BI.mT 0).eval env, (BI.mT 1).eval env, (BI.mT 2).eval env⟩ : F192) = _
  simp only [BI.mT, symSubst_eval]
  exact red_eval h

/-- **`F64::inv`'s argument** is the norm `k · m`'s `c0`. -/
theorem rdiI_eval : BI.rdiT.eval env = (mul (kOfC env) (mOfC env)).c0 := by
  simp only [BI.rdiT, symSubst_eval]
  rw [E3.Xor.BQ.eval_nRed, mul, F192Unreduced.reduce_eq]
  show _ = ProverAsm.Field.reduce (mulUnreduced (kOfC env) (mOfC env)).d0
  rw [E3.Xor.reduce_halves]
  exact congrArg₂ _ (E3.Xor.BQ.eval_nD0_lo (substEnv BI.σkm env))
    (E3.Xor.BQ.eval_nD0_hi (substEnv BI.σkm env))

/-- **`t`'s lanes** are `mul_base` of `m` and the inverse in RAX. -/
theorem tI_eval : opF BI.tT env = mulBase (mOfEnv env) (env.regs .rax) := by
  set E1 := substEnv BI.σi env
  have v44 : (Sym.var 44).eval E1 = (mOfEnv env).c0 := rfl
  have v45 : (Sym.var 45).eval E1 = (mOfEnv env).c1 := rfl
  have v46 : (Sym.var 46).eval E1 = (mOfEnv env).c2 := rfl
  have v47 : (Sym.var 47).eval E1 = env.regs .rax := rfl
  have hc : ∀ a b : Nat, (E3.Xor.BQ.clv .clmul a b).eval E1 =
      lo64 (BitVec.clmul ((Sym.var a).eval E1) ((Sym.var b).eval E1)) := fun a b ↦ eval_cl_lo E1 _ _
  have hh : ∀ a b : Nat, (E3.Xor.BQ.clv .clmulhi a b).eval E1 =
      hi64 (BitVec.clmul ((Sym.var a).eval E1) ((Sym.var b).eval E1)) := fun a b ↦ eval_cl_hi E1 _ _
  have g : ∀ j, (substEnv E3.Xor.BQ.σt E1).vars j = (E3.Xor.BQ.σt j).eval E1 := fun _ ↦ rfl
  have h : UnredAt (substEnv E3.Xor.BQ.σt E1).vars (mulBaseUnreduced (mOfEnv env) (env.regs .rax)) := by
    rw [mulBaseUnreduced_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g, show E3.Xor.BQ.σt 31 = E3.Xor.BQ.clv .clmul 44 47 from rfl, hc, v44, v47]
    · rw [g, show E3.Xor.BQ.σt 32 = E3.Xor.BQ.clv .clmul 45 47 from rfl, hc, v45, v47]
    · rw [g, show E3.Xor.BQ.σt 33 = E3.Xor.BQ.clv .clmulhi 44 47 from rfl, hh, v44, v47]
    · rw [g, show E3.Xor.BQ.σt 34 = E3.Xor.BQ.clv .clmulhi 45 47 from rfl, hh, v45, v47]
    · rw [g, show E3.Xor.BQ.σt 35 = E3.Xor.BQ.clv .clmul 47 46 from rfl, hc, v46, v47,
        ProverAsm.Field.clmul_comm]
    · rw [g, show E3.Xor.BQ.σt 36 = E3.Xor.BQ.clv .clmulhi 47 46 from rfl, hh, v46, v47,
        ProverAsm.Field.clmul_comm]
  show (⟨(BI.tT 0).eval env, (BI.tT 1).eval env, (BI.tT 2).eval env⟩ : F192) = _
  simp only [BI.tT, symSubst_eval]
  exact red_eval h

end

/-- **The inverse**: `m = φ(k) · φ²(k)`, the inverse of the norm `k · m`'s `c0`, `t = m · n⁻¹`,
is `k⁻¹`. -/
theorem inv_toE {k m t : F192} {i : BitVec 64} (hm : m = mul k.frobenius k.frobenius.frobenius)
    (hi : i = inv64 (mul k m).c0) (ht : t = mulBase m i) : t.toE = k.toE⁻¹ := by
  have ht' : t = ProverAsm.FieldE.inv inv64 k := by rw [ht, hi, hm]; rfl
  rw [ht', toE_inv64]

end

end ProverX64V3Clmul.Execute.WalkMem.E1.Inverse
