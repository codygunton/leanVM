module

public import ProverAsm.Contract.Prove.RunCode
public import ProverAsm.Runtime.X64.PlacedOfLayout

/-!
# The two premises on placed code, on the host of a checked layout

`ListPlaced` and `MorePlaced` hold on `mkX64HostExt spec lay X hX` if the checked specification has the functions of the two lists; those of `proverFunctionsMore` may be sections of
`X` too.

**Open**: a layout of the linked file whose specification has them.
-/

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

theorem ListPlaced.of_layout (hX : lay.structuralOkExt spec X = true) (h : proverFunctions ⊆ spec.codeFns) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ListPlaced :=
  Runtime.X64.listPlaced_of_layout hX h

theorem MorePlaced.of_layout (hX : lay.structuralOkExt spec X = true)
    (h : ∀ f ∈ proverFunctionsMore, f ∈ spec.codeFns ∨ ∃ a szs, x64CodeFlatSec a f.2 szs ∈ X) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    MorePlaced :=
  Runtime.X64.morePlaced_of_layout hX h

end

#guard_axioms ListPlaced.of_layout
#guard_axioms MorePlaced.of_layout

end ProverAsm.Contract.Prove.PlacedCode
