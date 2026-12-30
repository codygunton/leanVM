module

public import ProverX64V3Clmul.Runtime.Trace
public import ProverAsm.Runtime.LibcWitness.Host
import all ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Runtime.LibcWitness.Memmove
import ProverAsm.Runtime.LibcWitness.OnceCall
import ProverAsm.Runtime.Witness
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.LibcWitness.Host

/-!
# `memcpy`'s contract does not say which addresses a call passes (x86-64)

**`memcpySpec_passes_stop`**: on one host `memcpy` meets its contract (`MemcpySpec`, for each stack size), and a call of it that the contract covers is at a stop entry after its first step. There
`memcpy` jumps to that entry, and the code at the entry jumps to `memmove`.

So the contract alone does not give that no state inside a call of `memcpy` is at a stop entry. A theorem that says it needs a premise on the library's own steps (`LibraryOff`).

**Not said:** that a real C library does this, or that the prover's other premises hold on this host: the prover's code is not on it. It is about `memcpy` alone, not about `execute_with` or `layout_of`, and about stop entries alone, not about the other addresses that `FirstArrival` names.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (libc spec lay dfKept_of_all memmove_spec step1In_at)

attribute [-instance] Witness.labels

/-- The stop entry that this `memcpy` passes: `core::panicking::panic`. -/
def passed : Label := "_RNvNtCskADBYZwJmSU_4core9panicking5panic"

/-- `jmp l`. -/
def jmpI (l : Label) : Instr := .regular .W64 .W64 (.jmp (.rel (.sub (.label l) .after_current_instruction)))

/-- A function that is one jump. -/
def jumpFn (l l' : Label) : List Directive := [.label l, .instr (jmpI l')]

/-- The witness's code with this `memcpy`, and the stop entry. -/
def passSpec : X64ElfSpec := { spec with
  codeFns := spec.codeFns.set 1 ("memcpy", jumpFn "memcpy" passed) ++ [(passed, jumpFn passed "memmove")] }

def passLay : X64ElfLayout := { lay with
  codeAddrs := lay.codeAddrs ++ [0x700000]
  instrSizes := lay.instrSizes.set 1 [4] ++ [[4]] }

private theorem passLay_ok : passLay.structuralOk passSpec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- The host with this `memcpy`. -/
@[instance_reducible] def passHost : Host := mkX64Host passSpec passLay passLay_ok

private theorem pass_all : passHost.prog.all noZmmsDf = true :=
  mkX64Host_prog_all passSpec passLay passLay_ok noZmmsDf (by decide +kernel) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem pass_placed {i : Nat} (h : i < passSpec.codeFns.length) : ∃ k, @Placed passHost (passSpec.codeFns[i]).2 k :=
  (X64ElfLayout.structuralOk_layout passSpec passLay passLay_ok).1 i h

/-- The step of a function that is one jump. -/
private theorem jump_step [Host] {l l' : Label} {k : Nat} (hp : Placed (jumpFn l l') k) (m : MachineData) :
    step1 Host.exe ⟨m, Kraken.label! l⟩ (· = ⟨m, Kraken.label! l'⟩) := by
  have h1 : Host.addrOf (k + 1) = Kraken.label! l := (ProverAsm.Runtime.addrOf_label (hp.1.getElem?_of (i := 0) rfl rfl)).trans (hp.label (j := 0) rfl).symm
  rw [← h1]
  have ht : ∀ a b : Int64, a + (b - a) = b := fun a b ↦ by rw [Int64.add_comm, Int64.sub_add_cancel]
  refine LibcWitness.stepAny (step1In_at (hp.1.getElem?_of (i := 1) rfl rfl) ?_)
  simp only [jmpI, Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, AllIn, Int64.ofBitVec_toBitVec, ht]

/-- **`memcpy` can meet its contract and pass a stop entry** (see the module's docstring). -/
public theorem memcpySpec_passes_stop : ∃ H : Host, (∀ S, @MemcpySpec H S) ∧ ∃ m, MemcpyPre m ∧ StackOk m 16 ∧ m.df = false ∧
    ∀ t, @Trace H t → t 0 = ⟨m, Kraken.label! "memcpy"⟩ → AtStop (t 1) := by
  let _ : Host := passHost
  obtain ⟨k, hk⟩ := pass_placed (i := 0) (by decide)
  obtain ⟨k1, h1⟩ := pass_placed (i := 1) (by decide)
  obtain ⟨k2, h2⟩ := pass_placed (i := 6) (by decide)
  have s1 := jump_step (l := "memcpy") (l' := passed) h1
  have s2 := jump_step (l := passed) (l' := "memmove") h2
  refine ⟨passHost, fun S m ⟨hp, hs, hd⟩ ↦ ?_, Witness.m0, Witness.memPre.1.1, Witness.memPre.1.2, rfl, fun t ht h0 ↦ ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hp
    refine .step _ _ (s1 m) ?_
    rintro _ rfl
    refine .step _ _ (s2 m) ?_
    rintro _ rfl
    exact memmove_spec hk (dfKept_of_all pass_all) m ⟨⟨hs, p2, p3, p4, p5, p7⟩, hd⟩
  · rcases ht 0 with ⟨-, h⟩ | ⟨h, -⟩
    · have h1 := h (· = ⟨Witness.m0, Kraken.label! passed⟩) (by rw [h0]; exact s1 _)
      exact ⟨passed, List.mem_of_getElem? (i := 19) rfl, congrArg (·.pc) h1⟩
    · exact absurd ⟨_, by rw [h0]; exact s1 _⟩ h

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.memcpySpec_passes_stop
