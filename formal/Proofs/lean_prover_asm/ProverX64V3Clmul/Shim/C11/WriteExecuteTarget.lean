import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Success
import ProverAsm.Heavy

/-!
# C11.03: the statement and the theorem that proves it

`Deployment.C11.Target.WriteExecuteResult` is `SuccessReturns`, a piece of Execute's join (`Shim/ExecuteJoin/Texts.lean`), by definition (`WriteExecuteResult_eq`). **The row has no proof of its own**: `success_returns` proves the piece.
-/

namespace Deployment.C11.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim.ExecuteJoin

/-- C11.03, with the short buffer of C11.05 · **Execute writes the run that `cpu::execute::execute` returned, or only the number of its words, and returns.** This is `SuccessReturns`, and the row has no proof of its own.

**From** the return `st` of `cpu::execute::execute` with the run `e`, in a legal call `c` of Execute, first or later. **To** Execute's return, and to no other end.

- `c.Legal`: the call, the process that it finds, the library's contracts and the linked file.
- `AtExecute`: the state `m2` at the call of `cpu::execute::execute`, with the program `p` that `start` made and the output's buffer as at the entry.
- `Ran`: `e` is the executor's run of `p` on the input. That this is the specification's execution is no part of it.
- `BackFrom`, `ExecuteBack`: the call came back, its result is `e`, and the process is as the call leaves it.

**The end**: RSP and the return address; the number of the words in the output, `fault_pc` 0; if the buffer is too small, status 3 and the buffer as at the entry, else status 0 and the words; `Returned`: the caller's registers, the direction flag, the memory that is not changed, and the state that a later call needs. -/
def WriteExecuteResult [Host] : Prop :=
  ∀ (c : Call) (k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m2 : MachineData)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Unit)) (st : MachineState),
    AllPlaced → Placed ProverX64V3Clmul.Prove.LeanvmProverExecute.code k → c.Legal → AtExecute c k σ M t p bl m2 → Ran c.x p (.ok e) → BackFrom m2 st → ExecuteBack c σ M t m2 (.ok e) st.data →
    Eventually (step1 Host.exe) (fun out ↦ BackFrom c.m out ∧
      (OutputWritten out.data.dmem (reg c.m .rsi) (resultWords e).length 0 ∧
        if c.cap < (resultWords e).length then status out.data = 3 ∧ ∀ q, InRange c.buf (8 * c.cap) q → out.data.dmem.get? q = c.m.dmem.get? q
        else status out.data = 0 ∧ WordsAt (fun _ ↦ True) out.data.dmem c.buf (resultWords e)) ∧
      Returned c out.data) st

theorem WriteExecuteResult_eq [Host] : WriteExecuteResult = SuccessReturns := rfl

theorem WriteExecuteResult_holds [Host] : WriteExecuteResult := ProverX64V3Clmul.Shim.ExecuteExit.success_returns

#guard_axioms WriteExecuteResult_eq
#guard_axioms WriteExecuteResult_holds

end Deployment.C11.Target
