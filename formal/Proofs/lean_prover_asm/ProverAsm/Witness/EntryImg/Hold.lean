module

public import ProverAsm.Witness.EntryImg.Data

/-!
# `EntryImg`'s witness: the memory and what it holds

`dmI` stores `ents`; the lookups of each region (`hold_*`) and of the statics `POOL`, `TABLES` and
`GLOBAL_PANIC_COUNT`.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-- The memory. -/
def dmI : DataMem := storeAll {} ents

theorem hold : ∀ e ∈ ents, HoldsAt dmI e.1 e.2.2 :=
  holdsAt_storeAll ents {} ents_len (by rw [ents_lay]; exact layOk)

theorem hold_ro : HoldsAt dmI (BitVec.ofNat 64 0x1000000) (List.replicate 0x1000000 0) :=
  hold _ (List.mem_append_left _ List.mem_cons_self)

theorem hold_rel : HoldsAt dmI (BitVec.ofNat 64 0x2000000) (List.replicate 0x100000 0) :=
  hold _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem hold_tls : HoldsAt dmI (BitVec.ofNat 64 0x2200000) (List.replicate 144 0) :=
  hold _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem hold_tb : HoldsAt dmI tb0 tlsBlock :=
  hold _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem hold_data {t : Label × List RelroItem} (ht : t ∈ proverData) : HoldsAt dmI (addrOf t.1) (initBytes t.2) :=
  hold _ (List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩))

/-! ## The statics -/

/-- The item list of a static that is one run of bytes. -/
def oneBytes : List RelroItem → Bool
  | [.bytes _] => true
  | _ => false

theorem oneBytes_eq {items : List RelroItem} (h : oneBytes items = true) : ∃ bs, items = [.bytes bs] := by
  unfold oneBytes at h
  split at h
  · exact ⟨_, rfl⟩
  · simp at h

/-- A static that is one run of bytes is as the image holds it. -/
theorem fresh_of {l : Label} (h : ∀ t ∈ proverData, t.1 = l → oneBytes t.2 = true) : Fresh dmI l := by
  intro t ht hl
  obtain ⟨bs, hbs⟩ := oneBytes_eq (h t ht hl)
  have hh := hold_data ht
  obtain ⟨lab, items⟩ := t
  simp only at hbs
  subst hbs
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  obtain rfl : k = 0 := by omega
  simp only [initBytes, List.flatMap_cons, List.flatMap_nil, itemBytes, List.append_nil] at hh
  show BytesAt dmI ((Kraken.label! lab).toBitVec + BitVec.ofNat 64 (([] : List RelroItem).map RelroItem.size).sum) _
  rw [List.map_nil, List.sum_nil, BitVec.add_zero]
  exact hh

/-- `proverData`'s entries 2 (`GLOBAL_PANIC_COUNT`), 4 (`POOL`) and 6 (`TABLES`). -/
theorem mem_data {i : Nat} {t : Label × List RelroItem} (h : proverData0[i]? = some t) : t ∈ proverData :=
  List.mem_flatten.2 ⟨_, List.mem_singleton_self _, List.mem_of_getElem? h⟩

/-- A static of one run of bytes `bs` holds them. -/
theorem hold_bytes {l : Label} {bs : List UInt8} (h : (l, [RelroItem.bytes bs]) ∈ proverData) :
    HoldsAt dmI (addrOf l) bs := by
  have hh := hold_data h
  simp only [initBytes, List.flatMap_cons, List.flatMap_nil, itemBytes, List.append_nil] at hh
  exact hh

theorem hold_pool : HoldsAt dmI (addrOf poolLabel) [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0] :=
  hold_bytes (mem_data (i := 4) rfl)

theorem hold_tables :
    HoldsAt dmI (addrOf Build.X64.gPowTablesLabel) (List.replicate 48 0 ++ [3, 0, 0, 0, 0, 0, 0, 0]) :=
  hold_bytes (mem_data (i := 6) rfl)

theorem hold_panic : HoldsAt dmI (addrOf globalPanicCountLabel) [0, 0, 0, 0, 0, 0, 0, 0] :=
  hold_bytes (mem_data (i := 2) rfl)

theorem tables_word : WordAt dmI (addrOf Build.X64.gPowTablesLabel + 48#64) 4 3 :=
  ⟨mapped_at hold_tables 48 4 (by simp), (wordOf_at hold_tables 48 4 (by simp)).trans (by decide)⟩

theorem gPowBlocks_dm : Build.X64.gPowBlocks dmI = [] := by
  unfold Build.X64.gPowBlocks
  dsimp only
  rw [tables_word.2]
  rfl

end ProverAsm.Witness.EntryImg

end
