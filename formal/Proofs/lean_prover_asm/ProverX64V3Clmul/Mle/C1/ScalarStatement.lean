module

public import ProverAsm.FieldE.Equiv
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# C1.02, the scalar products of the prover: the statements

`C102Scalar` (`eq_eval` directives 20 to 68) and `C102BaseScale` (`mle_eval` directives 199 to 223).
-/

namespace Deployment.C1
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

@[expose] public section

/-- C1.02 (scalar), `gf2_64x3.rs` and `multilinear.rs`: the product at `eq_eval` directives
20–68. XMM1 holds limbs 0/1 and R8 limb 2; the factor is in R9–R11. The caller supplies
exactly the spill table in XMM0 and reaches this cut with the live operands, not just an
algebraic equality about a reconstructed product. Existing local proof: `EqEval.Site.lean`,
`ProverX64V3Clmul.Mle.EqEval.mul_spec`; the actual use is `EqEval.Proof.lean` (`iter`). -/
def C102Scalar [Host] : Prop :=
  ∀ k (m : MachineData) (a b : ProverAsm.FieldE.F192),
    Placed MultilinearEqEval.code k →
    (m.zmms.get512 .mm1).lane 64 0 = a.c0 →
    (m.zmms.get512 .mm1).lane 64 1 = a.c1 →
    reg m .r8 = a.c2 → reg m .r9 = b.c0 → reg m .r10 = b.c1 → reg m .r11 = b.c2 →
    (m.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 69) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk ((s.data.zmms.get512 .mm1).lane 64 0)
        ((s.data.zmms.get512 .mm1).lane 64 1) (reg s.data .r8)).toE = a.toE * b.toE)
      ⟨m, Host.addrOf (k + 20)⟩

/-- C1.02 (scalar mixed product), `mle_eval::fold_low_k` at directives 199–223.
The coordinate occupies XMM6 and XMM0; the base-field input is the low word of
XMM2. The native `MleEval.Site.k_spec` checks this sequence and its table; this
form binds the sequence to the placed body and its live output limbs. -/
def C102BaseScale [Host] : Prop :=
  ∀ k (m : MachineData) (a : ProverAsm.FieldE.F192) (b : BitVec 64),
    Placed MultilinearMleEval.code k →
    (m.zmms.get512 .mm6).lane 64 0 = a.c0 →
    (m.zmms.get512 .mm6).lane 64 1 = a.c1 →
    (m.zmms.get512 .mm0).lane 64 0 = a.c2 → (m.zmms.get512 .mm0).lane 64 1 = 0 →
    (m.zmms.get512 .mm2).lane 64 0 = b → (m.zmms.get512 .mm2).lane 64 1 = 0 →
    (m.zmms.get512 .mm1).lane 128 0 = ProverAsm.FieldE.gSpill →
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 224) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk (reg s.data .r9)
        ((s.data.zmms.get512 .mm3).lane 64 1) (reg s.data .r13)).toE =
        a.toE * LeanVM.Parameters.ofK (ProverAsm.FieldE.kOf b)) ⟨m, Host.addrOf (k + 199)⟩

end

end Deployment.C1
