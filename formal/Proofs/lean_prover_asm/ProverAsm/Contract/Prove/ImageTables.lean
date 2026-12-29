module

public import ProverAsm.Contract.Prove.ImageProject
import ProverAsm.Heavy

/-!
# The callees' read-only tables from the loaded image

A callee's precondition asks `TablesAt`: each of its tables holds its bytes at its label, aligned, off the callee's
stack.

- `tablesAt_of`: `TablesAt` from the tables' bytes, their place and the stack.
- `LoadedImage.tablesAt`: at a later call `d` whose memory has the entry's bytes at the tables. The caller shows this
and that the callee's stack is off the tables. `LoadedImage.tablesAt_entry`: the case of the entry.
- `hashManyTables_sub`, `keccakFTables_sub`, `firstNonceTables_sub`, `linearTables_sub`: Prove's image has the round
  constants, `.LCPI202_*`, `.LCPI203_*`, `PI` and `RHO`.

`absorb` in the commitment uses `Commit/X64/Keep/ImageCall.lean`, which has the frame facts of that caller.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (TableDataAt TablesAt)
open ProverAsm.Statement.Keccak (rcLabel keccakFTables hashManyTables firstNonceTables linearTables)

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

/-- Bytes at a table that did not change. -/
theorem tableData_same {d d' : DataMem} {t : Label × List UInt8} (h : TableDataAt d t)
    (hs : ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → d'.get? q = d.get? q) : TableDataAt d' t :=
  ⟨fun i hi => (hs _ (Runtime.inRange_add hi)).trans (h.1 i hi), h.2⟩

variable {I : Image} {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64}
  {cap : Nat} {m : MachineData}

/-- **The image's tables at a call `d` after the entry `m`**, with `N` bytes of stack: the tables' bytes are the
entry's, and the callee's stack is off them. -/
theorem LoadedImage.tablesAt (h : LoadedImage I σ tb off n unit R buf cap m) {d : MachineData} {N : Nat}
    {ts : List (Label × List UInt8)} (hts : ts ⊆ I.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) (hstk : StackOk d N)
    (hs : ∀ t ∈ ts, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → d.dmem.get? q = m.dmem.get? q)
    (ho : ∀ t ∈ ts, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → ¬ scratchRet d N q) : TablesAt d N ts :=
  tablesAt_of hstk (fun t ht => tableData_same (h.file.table t (hts ht)) (hs t ht))
    (fun _ ht => h.link.noWrap _ (List.mem_append_left _ (table_fixed (hts ht)))) hpos ho

/-- **The image's tables at the entry.** -/
theorem LoadedImage.tablesAt_entry (h : LoadedImage I σ tb off n unit R buf cap m)
    {ts : List (Label × List UInt8)} (hts : ts ⊆ I.tables) (hpos : ∀ t ∈ ts, 0 < t.2.length) (hstk : StackOk m n) :
    TablesAt m n ts :=
  h.tablesAt hts hpos hstk (fun _ _ _ _ => rfl) fun _ ht q hq hx =>
    ((h.held.held _ (List.mem_append_left _ (table_fixed (hts ht)))).2 q hq).2.2 (.inr (.inr (.inr hx)))

end

/-! ## The Keccak functions' tables -/

theorem hashManyTables_sub : hashManyTables ⊆ proveImageAll.tables := fun _ ht =>
  absorb_mem (by unfold ProverAsm.Contract.Commit.Merkle.absorbTables; exact List.mem_cons_of_mem _ ht)

theorem keccakFTables_sub : keccakFTables ⊆ proveImageAll.tables := fun t ht => by
  obtain rfl : t = (rcLabel, ProverAsm.Statement.Keccak.rcBytes) := List.mem_singleton.mp ht
  exact hashManyTables_sub List.mem_cons_self

theorem firstNonceTables_sub : firstNonceTables ⊆ proveImageAll.tables := fun t ht => by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem linearTables_sub : linearTables ⊆ proveImageAll.tables := fun t ht => by
  refine List.mem_append_right _ ?_
  show t ∈ proveOnlyAll.tables
  unfold proveOnlyAll
  simp only [List.mem_append]
  simp only [ht, true_or, or_true]

theorem hashManyTables_pos : ∀ t ∈ hashManyTables, 0 < t.2.length := by decide +kernel

theorem keccakFTables_pos : ∀ t ∈ keccakFTables, 0 < t.2.length := by decide +kernel

theorem firstNonceTables_pos : ∀ t ∈ firstNonceTables, 0 < t.2.length := by decide +kernel

theorem linearTables_pos : ∀ t ∈ linearTables, 0 < t.2.length := by decide +kernel

theorem absorbTables_pos : ∀ t ∈ ProverAsm.Contract.Commit.Merkle.absorbTables, 0 < t.2.length := by decide +kernel

end

#guard_axioms LoadedImage.tablesAt
#guard_axioms LoadedImage.tablesAt_entry
#guard_axioms firstNonceTables_sub
#guard_axioms linearTables_sub

end ProverAsm.Contract.Prove.EntryImage
