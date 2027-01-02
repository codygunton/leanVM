module

public import Elf.X64.Beside
public import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# Steps of the program and steps of the host (x86-64)

With the C library beside the program, a step of the host (`Host.step`) at a library's entry is one of its answers, and not the machine's step. What a proof on single steps needs from that:

- `Host.stepOn` is a step relation (`StepRel`), so the facts on one instruction hold for it;
- **`eventually_beside`**: a run of the machine whose states have `I` is such a run of the host. At an entry the program has no code and the machine's step there does nothing, so the host leaves that step out.
-/

namespace NativeRustcX64

open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

variable [Host]

instance (exe : Executable) : StepRel exe (Host.stepOn exe) := ⟨fun hl h ↦ .inr ⟨hl, h⟩, fun h h' ↦ stepOn_mono h h'⟩

/-- **A run of the program alone, each state before its end with `I`, is such a run of the host.** -/
theorem eventually_beside {I P : MachineState → Prop} {s : MachineState} (h : Eventually (fun s Q ↦ I s ∧ _root_.step1 Host.exe s Q) P s) :
    Eventually (fun s Q ↦ I s ∧ Host.step s Q) P s := by
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    by_cases hl : Host.library.entry s.pc
    · exact ih s (step1_lib hl hs.2)
    · exact .step _ _ ⟨hs.1, .inr ⟨hl, hs.2⟩⟩ ih

end

end NativeRustcX64

#guard_axioms NativeRustcX64.eventually_beside
