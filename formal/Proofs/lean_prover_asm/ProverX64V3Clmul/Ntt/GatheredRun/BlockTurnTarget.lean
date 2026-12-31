import ProverX64V3Clmul.Ntt.GatheredRun.BlockTurn
import ProverAsm.Heavy

/-!
# C4.05's target against `loop_run`

`Deployment.C4.Target.C405` is the statement of `ProverX64V3Clmul.Ntt.GatheredRun.loop_run`, under its file's opens, so
that theorem proves it (`c405`). No text was fixed in advance for this row.
-/

namespace Deployment.C4.Target
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun

/-- C4.05 — the loops of a claim of `GatheredPass::run`'s closure. The text was not fixed in advance: it repeats the
landed statement.
Row: "`GatheredPass::run` and `ReplicateFn` leave the correct pre-deep buffer and global positions."
Not covered: the statement is one claim's loops, from directive 941 to 1516, given `LoopCalls`; it says nothing of
`GatheredPass::run` as a whole, its pre-deep buffer, or `ReplicateFn`. -/
def C405 [Host] : Prop :=
  ∀ {k N : Nat}, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k → LoopCalls k N →
    ∀ {D : Disp} {y : GJob} {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat} {len : Nat}
      {st : MachineState}, Site D y → GrowOk D y → LaneOk y → D.job.tasks = y.gp.step / 8 →
      D.rt.budget + N ≤ D.S → (∀ st, AtStop st → D.stop st) → ClaimOf D.T D.job.tasks c →
      Still D y c m0 st.data.dmem → y.need ≤ 8 * len → AtOctet k y m0 (cellOf D c) line len 0 st →
      γ.tok c.worker = lineTok line → GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
      (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
      Eventually (RunStepIn Host.exe D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
        (fun s => D.stop s ∨ AtDone k D y c m0 γ line st.data.dmem s) st

/-- **The loops of a claim**, in the row's target. -/
theorem c405 [Host] : Deployment.C4.Target.C405 := ProverX64V3Clmul.Ntt.GatheredRun.loop_run

#guard_axioms C405
#guard_axioms c405

end Deployment.C4.Target
