import ProverX64V3Clmul.Runtime.Threads.Start.Statement
import ProverX64V3Clmul.Runtime.Threads.Start.Segs

/-!
# The start's segments as steps within the rely (threads, a thread's start)

A run of steps that read and write only bytes `X` that the rely keeps (`StartHyp.keep`, `X` in `StartKept`) and that
the thread alone writes (`StartHyp.wr`, `X` in `StartWr`), none of `F`, is a run of `StepAt` steps
(`eventually_stepAt_start`): the other threads' moves leave `X` as it is, so the thread's view agrees with its own
memory there. The loop head's frame segments (`Start/Segs.lean`) are such runs, the frame being in the thread's stack
(`hacc_stepAt`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **A confined run on kept bytes is a run within `R`**: its steps read and write only `X`, which `R` keeps (`K`) and
the thread alone writes (`W`), none of `F`, listed in `wl`; the C library's places hold none of the program's code. -/
theorem eventually_stepAt_start {K W X : BitVec 64 → Prop} {wl : List (BitVec 64)}
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hy : StartHyp Call Lg R K W)
    (hK : ∀ q, X q → K q) (hW : ∀ q, X q → W q) (hwl : ∀ q, X q → q ∈ wl) (hF : ∀ q, F q → ¬ X q)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (Sym.step1Acc X X Host.exe) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  Lift.eventually_stepAt hlib (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q (hq.elim id id))).symm)
    (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr X hW d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
    hwl hF h

/-- **A frame segment of the loop head is a run within `R`**: its frame, the 128 bytes at `fsp`, is in the thread's
stack (`L.stack i`), none of `F`, listed in `wl`. -/
theorem hacc_stepAt {L : PoolLayout} {i : Nat} {box tp dp p wp : BitVec 64} {num : Nat} {fsp : BitVec 64}
    {wl : List (BitVec 64)} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (hy : StartHyp Call Lg R (StartKept L i box dp p wp num) (StartWr L i box tp wp num))
    (hst : ∀ q, InRange fsp 128 q → InRange (L.stack i).1 (L.stack i).2 q)
    (hwl : ∀ q, InRange fsp 128 q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange fsp 128 q)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (HAcc fsp) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start hlib hy (fun q hq ↦ .inl (hst q hq)) (fun q hq ↦ .inl (hst q hq)) hwl hF h

end

end ProverAsm.Threads.Start
