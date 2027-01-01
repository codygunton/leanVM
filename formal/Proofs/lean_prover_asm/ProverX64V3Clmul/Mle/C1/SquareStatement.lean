module

public import ProverX64V3Clmul.Mle.C1.SquareSitesStatement

/-!
# C1.02, the scalar square of the prover: the statement

`C102ScalarSquare`: `F192::square` in `Quad::at`. Its program is `quadSquare` of `SquareSitesStatement`.
-/

namespace Deployment.C1
open NativeRustcX64 Kraken.X64 Kraken.X64.Parser ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.FieldE (F192)

@[expose] public section

/-- C1.02, scalar square on the exact pinned instructions. Placement pins pure
register/stack semantics. The three stack qwords come from the same round challenge;
16-byte alignment is needed by the overlapping `vmovdqa`, not by the scalar loads. -/
def C102ScalarSquare [Host] : Prop :=
  ∀ k i (m : MachineData) (a : F192),
    Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k →
    quadSquare.IsInfixAt ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code i →
    let p := rspOf m + 1680#64
    NoWrap p 24 → p.toNat % 16 = 0 →
    WordAt m.dmem p 8 a.c0.toNat → WordAt m.dmem (p + 8#64) 8 a.c1.toNat →
    WordAt m.dmem (p + 16#64) 8 a.c2.toNat →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + i + quadSquare.length) ∧
      st.data.dmem = m.dmem ∧
      (F192.mk (reg st.data .rsi) (reg st.data .rdi) (reg st.data .rcx)).toE = a.toE * a.toE)
      ⟨m, Host.addrOf (k + i)⟩

end

end Deployment.C1
