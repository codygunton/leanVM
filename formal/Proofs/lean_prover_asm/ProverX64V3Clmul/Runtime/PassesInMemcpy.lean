module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverAsm.Runtime.LibcWitness.Host
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import all ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Runtime.LibcWitness.Memmove
import ProverAsm.Runtime.LibcWitness.OnceCall
import ProverAsm.Runtime.Witness
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.LibcWitness.Host
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `memcpy`'s contract does not say which addresses a call passes (x86-64)

**`memcpySpec_passes`**: on one host `memcpy` meets its contract (`MemcpySpec`, for each stack size), and a call of it that the contract covers is, after its first step, at the label of
`cpu::prove_execution`. There `memcpy` jumps to that label, and the code there jumps to `memmove`.

So no theorem follows from the contracts of the library alone that says that an execution is not at some instruction of the prover while a call of the library runs. Such a theorem needs a premise on
the library's own steps (`LibraryNoBuild`).

**Not said**: that a real C library does this, or that the prover's other premises hold on this host. The function `cpu::prove_execution` itself is not on it, only a function with its name.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (libc spec lay dfKept_of_all memmove_spec step1In_at)


/-- The label that this `memcpy` passes: that of `cpu::prove_execution`. -/
def passed : Label := ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel

/-- `jmp l`. -/
def jmpI (l : Label) : Instr := .regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))

/-- A function that is one jump. -/
def jumpFn (l l' : Label) : List Directive := [.label l, .instr (jmpI l')]

/-- The witness's code with this `memcpy`, and the function that it passes. -/
def passSpec : X64ElfSpec := { spec with
  codeFns := spec.codeFns.set 1 ("memcpy", jumpFn "memcpy" passed) ++ [(passed, jumpFn passed "memmove")] }

def passLay : X64ElfLayout := { lay with
  codeAddrs := lay.codeAddrs ++ [0x700000]
  instrSizes := lay.instrSizes.set 1 [4] ++ [[4]] }

private theorem passLay_ok : passLay.structuralOk passSpec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- The host with this `memcpy`. -/
@[instance_reducible] def passHost : Host := mkX64Host passSpec passLay passLay_ok 0

private theorem pass_all : passHost.prog.all noZmmsDf = true :=
  mkX64Host_prog_all passSpec passLay passLay_ok 0 noZmmsDf (by decide +kernel) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem pass_placed {i : Nat} (h : i < passSpec.codeFns.length) : ∃ k, @Placed passHost (passSpec.codeFns[i]).2 k :=
  (X64ElfLayout.structuralOk_layout passSpec passLay passLay_ok 0).1 i h

/-- The step of a function that is one jump, in any thread. -/
private theorem jump_step [Host] {l l' : Label} {k : Nat} (hp : Placed (jumpFn l l') k) (m : MachineData) :
    Host.step ⟨m, Kraken.label! l⟩ (· = ⟨m, Kraken.label! l'⟩) := by
  have h1 : Host.addrOf (k + 1) = Kraken.label! l := (ProverAsm.Runtime.addrOf_label (hp.1.getElem?_of (i := 0) rfl rfl)).trans (hp.label (j := 0) rfl).symm
  rw [← h1]
  have ht : ∀ a b : Int64, a + (b - a) = b := fun a b ↦ by rw [Int64.add_comm, Int64.sub_add_cancel]
  refine .inr ⟨NativeRustcX64.Sym.instr_off (hp.1.getElem?_of (i := 1) rfl rfl), LibcWitness.allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (step1In_at (hp.1.getElem?_of (i := 1) rfl rfl) ?_)⟩
  simp only [jmpI, Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, AllIn, Int64.ofBitVec_toBitVec, ht]

/-- **`memcpy` can meet its contract and pass the label of another function** (see the module's docstring). -/
public theorem memcpySpec_passes {rt : Runtime} : ∃ H : Host, (∀ S, @MemcpySpec H rt S) ∧ ∃ m, MemcpyPre m ∧ StackOk m 16 ∧ m.df = false ∧
    ∀ t, @Trace H t → t 0 = ⟨m, Kraken.label! "memcpy"⟩ → (t 1).pc = Kraken.label! ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel := by
  let _ : Host := passHost
  obtain ⟨k, hk⟩ := pass_placed (i := 0) (by decide)
  obtain ⟨k1, h1⟩ := pass_placed (i := 1) (by decide)
  obtain ⟨k2, h2⟩ := pass_placed (i := 6) (by decide)
  have s1 := jump_step (l := "memcpy") (l' := passed) h1
  have s2 := jump_step (l := passed) (l' := "memmove") h2
  refine ⟨passHost, fun S m ⟨hp, hs, hd⟩ ↦ ?_, Witness.m0, Witness.memPre.1.1, Witness.memPre.1.2, rfl, fun t ht h0 ↦ ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp
    refine .step _ _ (fun _ ↦ s1 m) ?_
    rintro _ rfl
    refine .step _ _ (fun _ ↦ s2 m) ?_
    rintro _ rfl
    exact memmove_spec hk (dfKept_of_all (fun _ h ↦ h) pass_all) m ⟨⟨hs, p2, p3, p4, p5, p7⟩, hd⟩
  · rcases ht 0 with ⟨-, h⟩ | ⟨h, -⟩
    · have h1 := h (· = ⟨Witness.m0, Kraken.label! passed⟩) (by rw [h0]; exact s1 _)
      exact congrArg (·.pc) h1
    · exact absurd ⟨_, by rw [h0]; exact s1 _⟩ h

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.memcpySpec_passes
