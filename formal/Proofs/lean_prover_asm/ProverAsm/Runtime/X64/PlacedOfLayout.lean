module

public import Elf.X64.HostExt
public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore
import ProverAsm.Heavy

/-!
# The placed code of the prover, from a checked layout of the linked file

The run from Prove's entry has two premises on placed code, `ListPlaced` and `MorePlaced`
(`ProverAsm.Contract.Prove.PlacedCode`): each function of `proverFunctions`, and of `proverFunctionsMore`, is in the
program. Here both hold on the host of a layout, `mkX64HostExt spec lay X hX`: the checked functions `spec.codeFns` and
the further sections `X`. The conclusions are the bodies of these two definitions.

- `listPlaced_of_layout`: if the specification has the functions of `proverFunctions`.
- `morePlaced_of_layout`: if each function of `proverFunctionsMore` is in the specification or is a section of `X`.
- `structuralOkExt_of_verify`: the check `hX` with no further section, from `verifyX64Elf`.

The one premise on the layout is `structuralOkExt`, which reads no byte of the file. So these theorems do not say that
the file has the code: `verifyX64Elf` checks that.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **An accepted file's layout passes the check of `mkX64HostExt`** with no further section. -/
theorem structuralOkExt_of_verify {bs : ByteArray} (hok : verifyX64Elf spec bs lay = .ok ()) :
    lay.structuralOkExt spec [] = true := by
  rw [X64ElfLayout.structuralOkExt_nil]
  exact verifyX64Elf_structuralOk hok

/-- A function of the specification is in the program. -/
theorem placed_of_mem {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {f : String × Program} (hf : f ∈ spec.codeFns) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, Placed f.2 k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k, hk, -⟩ := (X64ElfLayout.structuralOkExt_layout hX).1 i hi
  exact ⟨k, hk⟩

/-- A function that is a section of `X` is in the program. -/
theorem placed_of_section {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {F : Program} {a : Nat} {szs : List Nat}
    (hs : x64CodeFlatSec a F szs ∈ X) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ k, Placed F k := by
  obtain ⟨k, hk, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX (List.mem_append_right (lay.rawSections spec) hs)
  exact ⟨k, hk⟩

/-- **`ListPlaced` on the host of a checked layout** whose specification has the functions of `proverFunctions`. -/
theorem listPlaced_of_layout {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) (h : proverFunctions ⊆ spec.codeFns) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ f ∈ proverFunctions, ∃ k, Placed f.2 k :=
  fun _ hf ↦ placed_of_mem hX (h hf)

/-- **`MorePlaced` on the host of a checked layout**: each function of `proverFunctionsMore` is in the specification, or
it is a section of `X`. -/
theorem morePlaced_of_layout {Lb Rf tp} (hX : lay.structuralOkExt spec X = true)
    (h : ∀ f ∈ proverFunctionsMore, f ∈ spec.codeFns ∨ ∃ a szs, x64CodeFlatSec a f.2 szs ∈ X) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ f ∈ proverFunctionsMain, ∃ k, Placed f.2 k :=
  fun f hf ↦ (h f (List.mem_append_left _ hf)).elim (placed_of_mem hX) fun ⟨_, _, hs⟩ ↦ placed_of_section hX hs

end

#guard_axioms structuralOkExt_of_verify
#guard_axioms listPlaced_of_layout
#guard_axioms morePlaced_of_layout

end ProverAsm.Runtime.X64
