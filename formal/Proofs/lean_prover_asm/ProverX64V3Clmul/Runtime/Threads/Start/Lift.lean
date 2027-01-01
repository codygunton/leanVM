import ProverX64V3Clmul.Runtime.Threads.Start.Statement
import ProverX64V3Clmul.Runtime.Threads.Start.Segs
import ProverX64V3Clmul.Runtime.Threads.Start.TSegs

/-!
# The start's segments as steps within the rely (threads, a thread's start)

A run of steps that read and write only bytes `X` that the rely keeps (`StartHyp.keep`, `X` in `StartKept`) and that
the thread alone writes (`StartHyp.wr`, `X` in `StartWr`), none of `F`, is a run of `StepAt` steps
(`eventually_stepAt_start`): the other threads' moves leave `X` as it is, so the thread's view agrees with its own
memory there. The frame segments of the loop head (`Start/Segs.lean`) and of `thread_start` (`Start/TSegs.lean`) are
such runs, the frame being in the thread's stack (`frame_stepAt`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **A confined run on kept bytes is a run within `R`**: its steps read only `Rd` and write only `Wr`, which `R` keeps
(`K`), `Wr` written by the thread alone (`W`), none of `F`, listed in `wl`; the C library's places hold none of the
program's code. -/
theorem eventually_stepAt_start {K W Rd Wr : BitVec 64 → Prop} {wl : List (BitVec 64)}
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hy : StartHyp Call Lg R K W)
    (hK : ∀ q, Rd q ∨ Wr q → K q) (hW : ∀ q, Wr q → W q) (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q)
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (Sym.step1Acc Rd Wr Host.exe) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  Lift.eventually_stepAt hlib (fun d₁ d₂ hR q hq ↦ (hy.keep d₁ d₂ hR q (hK q hq)).symm)
    (fun d₁ d₂ e₁ e₂ hR h₁ h₂ hag ↦ hy.wr Wr hW d₁ d₂ e₁ e₂ hR h₁ h₂ fun q hq ↦ (hag q (.inr hq)).symm)
    hwl hF h

/-- **A frame segment is a run within `R`**: its steps read and write only the `n` bytes at `b`, which are in the
thread's stack (`L.stack i`), none of `F`, listed in `wl`. The loop head's segments (`HAcc`, 128 bytes) and
`thread_start`'s (`ThreadStart.TAcc`, 88 bytes) are such runs. -/
theorem frame_stepAt {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} {b : BitVec 64}
    {n : Nat} {wl : List (BitVec 64)} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (hy : StartHyp Call Lg R (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hst : ∀ q, InRange b n q → InRange (L.stack i).1 (L.stack i).2 q)
    (hwl : ∀ q, InRange b n q → q ∈ wl) (hF : ∀ q, F q → ¬ InRange b n q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc (InRange b n) (InRange b n) Host.exe) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start hlib hy (fun q hq ↦ .inl (hst q (hq.elim id id))) (fun q hq ↦ .inl (hst q hq)) hwl hF h

/-- **A read-only run on kept bytes is a run within `R`**, for any `F`: it reads only bytes of `Rd`, which `R` keeps,
and writes none (the box's reads, the vtable's). -/
theorem ro_stepAt {K W Rd : BitVec 64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (hy : StartHyp Call Lg R K W) (hK : ∀ q, Rd q → K q) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc Rd (fun _ ↦ False) Host.exe) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start (wl := []) hlib hy (fun q hq ↦ hq.elim (hK q) False.elim) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ h ↦ h) h

/-- **An access of a word the thread alone writes and `R` keeps is a run within `R`** (a thread-local word): it
reads and writes only the `n` bytes at `a`, kept (`K`), the thread's to write (`W`), none of `F`. -/
theorem word_stepAt {K W : BitVec 64 → Prop} {a : BitVec 64} {n : Nat}
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hy : StartHyp Call Lg R K W)
    (hK : ∀ q, InRange a n q → K q) (hW : ∀ q, InRange a n q → W q) (hF : ∀ q, F q → ¬ InRange a n q)
    {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (Sym.step1Acc (InRange a n) (InRange a n) Host.exe) Q s) :
    Eventually (StepAt lib Call Spawn tb F R Lg) Q s :=
  eventually_stepAt_start (wl := DrainWalk.bytesOf a n) hlib hy (fun q hq ↦ hK q (hq.elim id id)) hW
    (fun _ h ↦ DrainWalk.mem_bytesOf h) hF h

end

end ProverAsm.Threads.Start
