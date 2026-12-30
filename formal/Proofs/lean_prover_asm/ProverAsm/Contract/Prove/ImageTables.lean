module

public import ProverAsm.Contract.Prove.ImageProject
import ProverAsm.Heavy

/-!
# The callees' read-only tables from the loaded image

A callee's precondition asks `TablesAt`: each of its tables holds its bytes at its label, aligned, off the callee's
stack.

- `tablesAt_of`: `TablesAt` from the tables' bytes, their place and the stack.
- `hashManyTables_sub`, `keccakFTables_sub`: Prove's image has the round constants, `.LCPI202_*` and `.LCPI203_*`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt TablesAt)
open ProverAsm.Statement.Keccak (rcLabel keccakFTables hashManyTables)

@[expose] public section

section
variable [Kraken.Labels]

/-- **`TablesAt` from bytes and places.** -/
theorem tablesAt_of {d : MachineData} {N : Nat} {ts : List (Label × List UInt8)} (hstk : StackOk d N)
    (hb : ∀ t ∈ ts, TableDataAt d.dmem t) (hnw : ∀ t ∈ ts, NoWrap (Kraken.label! t.1).toBitVec t.2.length)
    (hpos : ∀ t ∈ ts, 0 < t.2.length)
    (ho : ∀ t ∈ ts, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ scratchRet d N q) :
    TablesAt d N ts := fun t ht => by
  have h0 := hstk.1
  have h1 := hstk.2.1
  refine ⟨hb t ht, fun i hi => ?_, hnw t ht,
    Fragment.apart_of_disjoint (hpos t ht) (Nat.succ_pos _) (hnw t ht) ?_ (ho t ht)⟩
  · rw [(hb t ht).1 i hi]; rfl
  · unfold NoWrap ProverAsm.Statement.stackOf
    rw [Fragment.sub_toNat h0]
    omega

end

/-! ## The Keccak functions' tables -/

theorem hashManyTables_sub : hashManyTables ⊆ proveImageAll.tables := fun _ ht =>
  absorb_mem (by unfold ProverAsm.Contract.Commit.Merkle.absorbTables; exact List.mem_cons_of_mem _ ht)

theorem keccakFTables_sub : keccakFTables ⊆ proveImageAll.tables := fun t ht => by
  obtain rfl : t = (rcLabel, ProverAsm.Statement.Keccak.rcBytes) := List.mem_singleton.mp ht
  exact hashManyTables_sub List.mem_cons_self

end

end ProverAsm.Contract.Prove.EntryImage
