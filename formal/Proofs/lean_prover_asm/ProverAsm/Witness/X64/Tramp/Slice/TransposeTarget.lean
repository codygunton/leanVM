import ProverAsm.Witness.X64.Tramp.Slice.Transpose
import ProverAsm.Heavy

/-!
# C7.08 (transpose)'s target against `transpose_spec`

`Deployment.C7.Target.C708Transpose` is the statement of `ProverAsm.Witness.X64.Tramp.Slice.transpose_spec`, under its
file's opens, so that theorem proves it (`c708_transpose`). No text was fixed in advance for this row.
-/

namespace Deployment.C7.Target
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Transpose ProverAsm.Witness.X64.Tramp
open ProverAsm.Witness.X64.Tramp.Slice

/-- C7.08 (transpose) — the witness slice's transpose. The text was not fixed in advance: it repeats the landed
statement.
Scope: "The conditional slice transpose. It does not derive BuildPre for the actual witness build."
Covered: the statement is the slice's transpose from directive 161 to 484, for each state that meets the stage's start
facts. -/
def C708Transpose [Host] : Prop :=
  ∀ {Rd Wr : BitVec 64 → Prop} {k : Nat}, Placed runCode k → ∀ {m : MachineData}, StageOk runT m →
    runT.In Rd Wr (rspOf m) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 484) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * c))).getLsbD z) ∧
      (∀ r ∈ keptRegs, st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.regs.get64 .r9 = m.regs.get64 .r9 + 1#64 ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 160 1280) ∧ StageOk runT st.data)
      ⟨m, Host.addrOf (k + 161)⟩

/-- **The slice's transpose**, in the row's target. -/
theorem c708_transpose [Host] : Deployment.C7.Target.C708Transpose :=
  ProverAsm.Witness.X64.Tramp.Slice.transpose_spec

#guard_axioms C708Transpose
#guard_axioms c708_transpose

end Deployment.C7.Target
