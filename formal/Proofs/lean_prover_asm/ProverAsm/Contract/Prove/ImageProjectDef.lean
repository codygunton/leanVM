module

public import ProverAsm.Contract.Prove.CallImage

/-!
# The regions of an image's read-only bytes

Each table, relocated word, GOT slot, `tls_index` and jump table of an image is one of its `fixed` regions.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable [Kraken.Labels]

/-- A table's region is one of the read-only bytes. -/
theorem table_fixed {I : Image} {t : Label × List UInt8} (ht : t ∈ I.tables) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))

/-- A relocated word is one of the read-only bytes. -/
theorem slot_fixed {I : Image} {s : Label × Nat × Label} (hs : s ∈ I.slots) :
    (addrOf s.1 + BitVec.ofNat 64 s.2.1, 8) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))

/-- A GOT slot is one of the read-only bytes. -/
theorem got_fixed {I : Image} {l : Label} (hl : l ∈ I.got) : (gotAddr l, 8) ∈ I.fixed :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩))

/-- A `tls_index` is one of the read-only bytes. -/
theorem tls_fixed {I : Image} {l : Label} (hl : l ∈ I.tls) : (addrOf l, 16) ∈ I.fixed :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

/-- A jump table is one of the read-only bytes. -/
theorem jump_fixed {I : Image} {j : Label × List Label} (hj : j ∈ I.jumps) : (addrOf j.1, 4 * j.2.length) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨j, hj, rfl⟩))))

end

end ProverAsm.Contract.Prove.EntryImage
