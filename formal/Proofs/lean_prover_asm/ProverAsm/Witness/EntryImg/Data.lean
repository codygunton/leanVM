module

public import ProverAsm.Witness.EntryImg.Labels

/-!
# `EntryImg`'s witness: the statics' places and the memory's regions

The statics at `0x2100000` apart (`data_at`, `data_disjoint`), the regions the memory holds (`ents`) and their
layout (`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

theorem data_at : ∀ t ∈ proverData,
    0x2100000 ≤ (addrOf t.1).toNat ∧ (addrOf t.1).toNat + (t.2.map RelroItem.size).sum ≤ 0x2104000 := by
  decide +kernel

theorem data_disjoint : TranscriptTier.Disjoint (relroRegions proverData) := by
  unfold TranscriptTier.Disjoint NoWrap Apart
  decide +kernel

/-! ## The memory -/

/-- An item's initial bytes: its bytes, or zeros for a relocated word. -/
def itemBytes : RelroItem → List UInt8
  | .bytes bs => bs
  | .sym _ => List.replicate 8 0
  | .rel32 _ => List.replicate 4 0

theorem length_itemBytes (it : RelroItem) : (itemBytes it).length = it.size := by
  cases it <;> simp [itemBytes, RelroItem.size]

/-- A static's initial bytes. -/
def initBytes (items : List RelroItem) : List UInt8 := items.flatMap itemBytes

theorem length_initBytes (items : List RelroItem) : (initBytes items).length = (items.map RelroItem.size).sum := by
  simp [initBytes, List.length_flatMap, length_itemBytes]

/-- The dispatcher's block of thread-local storage, its `WORKER_ID` and its call's objects. -/
abbrev tb0 : BitVec 64 := BitVec.ofNat 64 0x3000000
abbrev cell0 : BitVec 64 := tb0 + BitVec.ofNat 64 0x40
abbrev rsi0 : BitVec 64 := BitVec.ofNat 64 0x5000000
abbrev rsp0 : BitVec 64 := BitVec.ofNat 64 0x6000000

/-- The thread-local block's 256 bytes: `SCRATCH` empty (borrow flag, capacity, the dangling buffer `0x40`, length,
state byte `1`), then zeros (`WORKER_ID` at `0x40`, `IN_TASK` at `0x60`, `KEYS` at `0x80`). -/
def tlsBlock : List UInt8 := w 0 ++ w 0 ++ w 0x40 ++ w 0 ++ [1] ++ List.replicate 7 0 ++ List.replicate 216 0

theorem length_tlsBlock : tlsBlock.length = 256 := by decide +kernel

/-- The regions: the read-only window, the relocated window, the `tls_index`es, the thread-local block, the
statics. -/
def ents : List Ent :=
  [(BitVec.ofNat 64 0x1000000, 0x1000000, List.replicate 0x1000000 0),
    (BitVec.ofNat 64 0x2000000, 0x100000, List.replicate 0x100000 0),
    (BitVec.ofNat 64 0x2200000, 144, List.replicate 144 0), (tb0, 256, tlsBlock)] ++
  proverData.map fun t ↦ (addrOf t.1, (t.2.map RelroItem.size).sum, initBytes t.2)

theorem ents_lay : ents.map (fun e ↦ (e.1, e.2.1)) =
    [(BitVec.ofNat 64 0x1000000, 0x1000000), (BitVec.ofNat 64 0x2000000, 0x100000),
      (BitVec.ofNat 64 0x2200000, 144), (tb0, 256)] ++ relroRegions proverData := by
  simp only [ents, List.map_append, List.map_cons, List.map_nil, List.map_map]
  rfl

theorem layOk : LayOk ([(BitVec.ofNat 64 0x1000000, 0x1000000), (BitVec.ofNat 64 0x2000000, 0x100000),
    (BitVec.ofNat 64 0x2200000, 144), (tb0, 256)] ++ relroRegions proverData) := by
  decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_cons.1 he with rfl | he
    · exact List.length_replicate
    rcases List.mem_cons.1 he with rfl | he
    · exact List.length_replicate
    rcases List.mem_cons.1 he with rfl | he
    · exact List.length_replicate
    rcases List.mem_cons.1 he with rfl | he
    · exact length_tlsBlock
    exact absurd he List.not_mem_nil
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
    exact length_initBytes t.2

end ProverAsm.Witness.EntryImg

end
