import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Home
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Run
import ProverAsm.Contract.Prove.ImageReturn
import ProverAsm.Contract.Prove.BuildEntry
import ProverAsm.Heavy

/-!
# The linked file's constants at a cut

`Cut.file`: the file's bytes are there. `Cut.tables_at`: so are the tables of a callee. `Cut.run_ro`: what the three callees of the stretch read.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Contract.Bus.TableInputs
open ProverAsm.Model.End (HeapBlock)

set_option linter.unusedSectionVars false

/-- The tables of the three callees are in the file. -/
theorem run_tables : (∀ t ∈ scaledTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length) ∧ (∀ t ∈ powersTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length) ∧
    (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables ∧ ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

namespace Cut
variable (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m)
include C

theorem file : FileAt proveImageAll m.dmem := by
  obtain ⟨_, _, _, _, hI⟩ := C.image
  exact hI.file.of_same fun r hr q hq ↦ C.kept.image.same q ⟨r, hr, hq⟩

theorem table_regions {ts : List (Label × List UInt8)} (hm : ∀ t ∈ ts, t ∈ proveImageAll.tables ∧ 0 < t.2.length) : ∀ r ∈ ProverAsm.Statement.tableRegions ts, r ∈ proveImageAll.fixed ∧ 0 < r.2 := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact ⟨table_fixed (hm t ht).1, (hm t ht).2⟩

theorem tables_at {ts : List (Label × List UInt8)} (hm : ∀ t ∈ ts, t ∈ proveImageAll.tables ∧ 0 < t.2.length) : ProverAsm.Statement.TablesAt (atEntry mx m) S ts :=
  tablesAt_of C.kept.frame.stack (fun t ht ↦ C.file.table t (hm t ht).1) (fun t ht ↦ C.link.noWrap _ (List.mem_append_left _ (table_fixed (hm t ht).1))) (fun t ht ↦ (hm t ht).2)
    fun t ht _ hq ↦ (C.free_fixed ⟨_, table_fixed (hm t ht).1, hq⟩).stack

theorem fixed_got {ts : List (BitVec 64 × Nat)} (hm : ∀ r ∈ ts, r ∈ proveImageAll.fixed ∧ 0 < r.2) : ∀ r ∈ ts, 0 < r.2 ∧ GotApart r.1 r.2 := fun r hr ↦ ⟨(hm r hr).2, C.link.got r (List.mem_append_left _ (hm r hr).1)⟩

/-- **What the three callees of the stretch read** is there. -/
theorem run_ro : RunRo S σ' T' pool' wp' tb cell sc' own [] (atEntry mx m) := by
  obtain ⟨t1, t2, t3, t4⟩ := run_tables
  have r1 := C.table_regions t1
  have r2 := C.table_regions t2
  have t5 := C.file.table _ t3
  refine ⟨⟨C.image_ro r1, C.tables_at t1, ?_, C.fixed_got r1⟩, ⟨C.image_ro r2, C.tables_at t2, C.fixed_got r2⟩, C.image_ro fun r hr ↦ ?_, t5.1⟩
  · have := (C.file.table _ (t1 _ List.mem_cons_self).1).2
    have e : ProverAsm.Statement.tableAlign ".LCPI334_0" = 16 := by decide +kernel
    rwa [e] at this
  · obtain rfl := List.mem_singleton.mp hr
    have := table_fixed t3
    rw [t4] at this
    exact ⟨this, show 0 < 192 by decide⟩

end Cut
end

#guard_axioms Cut.run_ro

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
