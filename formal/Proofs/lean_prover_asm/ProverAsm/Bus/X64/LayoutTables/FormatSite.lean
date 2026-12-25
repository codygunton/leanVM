module

public import ProverAsm.Bus.X64.LayoutTables.FormatOf
public import ProverAsm.Runtime.X64.Fmt.OfContracts
import ProverAsm.Heavy

/-!
# `tables`' `format!` contract from the runtime's contracts (x86-64)

`format_of_contracts`: `FormatSpec rt S` (`phaseA`'s `hfmt`) from `format_inner`'s proof, its placed code (`FmtPlaced`)
and `Contracts rt S0 tb cell off`.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt (FmtPlaced formatInner_of_contracts)

public section

/-- **`FormatSpec`** from the runtime's contracts and the placed code. -/
theorem format_of_contracts [Host] {rt : Runtime} {S0 S : Nat} {tb cell : BitVec 64} {off : Nat} (hp : FmtPlaced)
    (hc : Contracts rt S0 tb cell off) (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : FormatSpec rt S :=
  formatSpec_of_inner (Nat.le_refl _) (formatInner_of_contracts hp hc hS hS')

end

#guard_axioms format_of_contracts

end ProverAsm.Bus.X64.LayoutTables
