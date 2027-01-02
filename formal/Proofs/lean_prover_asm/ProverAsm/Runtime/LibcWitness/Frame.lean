module

public import ProverAsm.Runtime.RunKept
public import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# A confined step changes only what it may write, on every host

`step1In_fr`: a step whose accesses are in `Rd` and `Wr` changes only bytes of `Wr`, and keeps mapped bytes mapped. It
asks nothing of the host's program: it holds for the vector instructions, for `xchg` and for `lock` instructions as for
the others, because each store of Kraken's semantics asks for its span in the write set (`step1In_writes`). For an
atomic access the same is `atomicAt_writes` (`Runtime/OnceOwner.lean`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **A confined step changes only what it may write**, and keeps mapped bytes mapped. -/
theorem step1In_fr [Host] {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}
    (h : step1In Host.exe Rd Wr s P) : _root_.step1 Host.exe s fun s' ↦ P s' ∧ Fr Wr s.data.dmem s'.data.dmem := by
  have h1 : _root_.step1 Host.exe s _ := allIn_all (step1In_writes h)
  exact Sym.step1_mono (step1_and h1 (step1_kept h1)) fun _ ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩

end

#guard_axioms step1In_fr

end ProverAsm.Runtime.LibcWitness
