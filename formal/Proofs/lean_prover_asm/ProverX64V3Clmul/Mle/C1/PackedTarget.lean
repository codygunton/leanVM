import ProverX64V3Clmul.Mle.EqEval.Site
import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
import ProverX64V3Clmul.Mle.MleEval.Site
import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
import ProverX64V3Clmul.Mle.C1.Packed
import ProverAsm.Heavy

/-!
# C1.02 (packed)'s fixed text against `c102_packed`

`Deployment.C1.Target.C102Packed` is the fixed text of C1.02 (packed), under its file's imports and opens. It is
`Deployment.C1.C102Packed` by definition (`c102_packed_eq`), so `c102_packed` proves it.
-/

namespace Deployment.C1.Target
open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Field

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


/-- The fixed text is the statement that `Deployment.C1.c102_packed` proves. -/
theorem c102_packed_eq [Host] : Deployment.C1.Target.C102Packed = Deployment.C1.C102Packed := rfl

/-- **One turn of the four-lane loop**, in its fixed text. -/
theorem c102_packed [Host] : Deployment.C1.Target.C102Packed := Deployment.C1.c102_packed

#guard_axioms c102_packed_eq
#guard_axioms c102_packed

end Deployment.C1.Target
