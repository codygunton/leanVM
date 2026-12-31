module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverX64V3Clmul.Shim.StartK.OrStop
public import ProverX64V3Clmul.Shim.StartK.Cuts
public import ProverX64V3Clmul.Shim.StartK.RandomStateDef
import ProverX64V3Clmul.Shim.StartK.PlacedOfList
import ProverX64V3Clmul.Shim.StartK.Spec
import ProverAsm.Heavy

/-!
# `start`'s contract from Prove's library

`startSpec_of_library`: the premise of `prove_published` on `start`, from the placed code and the library that it already takes (`ListPlaced`, `ProveLibrary`), with `S` bytes of stack.

**Open**: `RandomStateSpec`, the contract of the random keys, and that `TABLES` is not at address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage (ProveLibrary ProveLibraryDf)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Model.End.Repr (shimRepr)

public section

variable [Host] {rt : Runtime} {S Sw So off : Nat} {tb cell : BitVec 64} {SM : BitVec 64 → Prop}

/-- **`start`'s contract** from the placed code and Prove's library: it stops only at a failed allocation, which is no capacity overflow. -/
theorem startSpec_of_library (hl : ListPlaced) (B : ProveLibraryDf rt S Sw So tb cell off) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    (hrk : RandomStateSpec rt (S - fsz) SM tb) : StartSpecAlloc shimRepr rt S SM tb := by
  have h1 := B.build
  have h2 : fsz = 976 := rfl
  obtain ⟨_, hps⟩ := hl (ProverX64V3Clmul.Prove.LeanvmProverPinStart.entryLabel, ProverX64V3Clmul.Prove.LeanvmProverPinStart.code)
    (List.mem_flatten.mpr ⟨proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  have h := start_spec_of_contracts hps (hps.label (j := 0) rfl) (startPlaced_of_list hl) B.contracts hT0 (by omega) hrk
  rwa [Nat.sub_add_cancel (by omega)] at h

end

#guard_axioms startSpec_of_library

end ProverX64V3Clmul.Shim.StartK
