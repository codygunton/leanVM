module

public import ProverX64V3Clmul.Mle.C1.SquareSitesStatement

/-!
# C1.02, the fused scalar square of the prover: the statement

`C102FusedSquare`: `challenge.square() + challenge` in the skipped-round fold of `prove_layer`. Its anchors are `fusedSquareAt` of `SquareSitesStatement`.
-/

namespace Deployment.C1
open NativeRustcX64 Kraken.X64 Kraken.X64.Parser ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.FieldE (F192)

@[expose] public section


/-- C1.02, the scalar non-CLMUL fused square at `prove_layer` (61665–61728).
The caller's challenge is in RCX/R8/RAX; the next multiplication consumes
R8/RSI/RDI. This variant computes the square plus the original value, not the
unfused square above. Placement pins the middle instructions as well as the
two anchor windows. -/
def C102FusedSquare [Host] : Prop :=
  ∀ k i (m : MachineData) (a : F192),
    Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k → fusedSquareAt i →
    reg m .rcx = a.c0 → reg m .r8 = a.c1 → reg m .rax = a.c2 →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + 64) ∧
      st.data.dmem = m.dmem ∧
      (F192.mk (reg st.data .r8) (reg st.data .rsi) (reg st.data .rdi)).toE =
        a.toE * a.toE + a.toE) ⟨m, Host.addrOf (k + i)⟩

end

end Deployment.C1
