module

public import ProverX64V3Clmul.Execute.ExecOnce.WholeSteps
public import ProverX64V3Clmul.Runtime.FewThreads
import ProverAsm.Heavy

/-!
# The stops of a call of Prove with few threads (x86-64)

**`RunStop.met`**: where the setup of `POOL` ends in `Ep`, or in a state that no run from the entry comes to, each stop that `RunStop` lists has its setup's end in `Ep`. With `poolInitIn_few` for
the setup and `Ep := FewEnd k W`, no stop inside `POOL`'s setup is the capacity overflow.

**Open**: the bound on the threads (`FewThreads`), which is a premise of `poolInitIn_few`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Runs OrUnmet)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {tb : BitVec 64} {off cd : Nat} {st : MachineState} {Et Ep : MachineState → Prop}

/-- **A listed stop that a run comes to has its pool's end in `Ep`.** -/
theorem RunStop.met {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} (h : RunStop md Et (OrUnmet Ep ⟨b.m0, Host.addrOf b.k⟩) Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st) :
    RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd st := by
  cases h with
  | alloc h => exact .alloc h
  | setup h => exact .setup h.met
  | pool h0 h =>
    obtain ⟨σ, T, h⟩ := h
    exact .pool h0 ⟨σ, T, h.met h0⟩
  | segment h => exact .segment h
  | layout h0 h => exact .layout h0 h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunStop.met
