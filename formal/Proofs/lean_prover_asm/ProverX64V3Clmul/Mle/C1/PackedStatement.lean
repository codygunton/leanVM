module

public import ProverX64V3Clmul.Mle.FillDbl.BlockLoop

/-!
# One turn of `fill_eq_doubling`'s four-lane loop: the statement

`C102Packed`: from the loop's head with the invariant after `q` blocks, the machine reaches the head again or the loop's
end with the invariant after `q + 1`, and memory holds the four products and the four sums of this turn.
-/

namespace Deployment.C1

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

@[expose] public section

/-- C1.02 (packed), `fill_eq_doubling`, instructions from directive 64 to the loop back
edge or 160. Existing covering theorem: `ProverX64V3Clmul.Mle.FillDbl.block_turn`,
`ProverX64V3Clmul/Mle/FillDbl/BlockLoop.lean`. `BlockInv` supplies the actual pointer,
packed factor registers, reduction table, initialized low lanes, and the no-write-outside
frame. The explicit stores below distinguish each of the four input entries and both
product versus fused-XOR outputs. -/
def C102Packed [Host] : Prop :=
  ∀ k old (rk : E) O half B q (d0 : MachineData) (st : MachineState),
    Placed MultilinearFillEqDoubling.code k → half = 4 * B → q < B → NoWrap O (48 * half) →
    st.pc = Host.addrOf (k + 64) →
    ProverX64V3Clmul.Mle.FillDbl.BlockInv old rk O half B q d0 st.data →
    Eventually (step1 Host.exe) (fun s =>
      (if q + 1 < B then s.pc = Host.addrOf (k + 64) else s.pc = Host.addrOf (k + 160)) ∧
      ProverX64V3Clmul.Mle.FillDbl.BlockInv old rk O half B (q + 1) d0 s.data ∧
      ∀ j : Fin 4, let i := 4 * q + j.val
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (O + BitVec.ofNat 64 (24 * (half + i))) (old i * rk) ∧
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (O + BitVec.ofNat 64 (24 * i)) (old i + old i * rk)) st

end

end Deployment.C1
