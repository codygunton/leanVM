module

public import Elf.X64.Rel32
public import ProverAsm.Witness.EntryImg
public import ProverX64V3Clmul.Execute.ExecOnce.EntryStatics

/-!
# `EntryRoOpen` at the joint witness of the entries' image

At the joint witness's memory (`ProverAsm/Witness/EntryImg.lean`), under any labels that meet its `LabelPlan`,
the `tls_index`es hold zeros past the statics (`tlsWord_j`, `tlsOffStatics_j`), and `EntryRoOpen` holds as soon
as the targets of the relative words are below `2^31` (`entryRoOpen_j`).

The witness's host `jhost` places none of the pinned functions, so it does not resolve the jump tables'
targets, and the address of an unresolved label is opaque: the hypothesis on the targets is not provable there.
`relroNear_of_layout` gives nearness on a host that places the functions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.EntryWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.X64 ProverAsm.Witness.EntryImg
open ProverAsm.Witness.Commit (mapped_at wordOf_at)

public section

variable [Kraken.Labels]

/-- Every table is near the targets of its relative words, when these are below `2^31`. -/
theorem relroNear_j (P : LabelPlan)
    (h : ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 → (addrOf l).toNat < 2 ^ 31) : RelroNear := by
  intro t ht l hl
  have hlow := h t ht l hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  refine signExtend_sub_low32 hlow ?_
  have h1 := relro_length
  rw [P.rel j hj, toNat_lit (by unfold relAddr; omega)]
  unfold relAddr
  omega

theorem tlsOffStatics_j (P : LabelPlan) : TlsOffStatics := by
  intro l hl r hr
  obtain ⟨⟨t1, -⟩, -⟩ := tls_reg P (r := .fresh) (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16))
    (List.mem_map_of_mem (f := addrOf) hl))
  obtain ⟨⟨-, d2⟩, -⟩ := dat_reg P (r := .fresh) hr
  unfold Apart
  dsimp only at t1
  omega

theorem tlsWord_j (P : LabelPlan) {r : Path} : WordAt (mem r) (addrOf inTaskTlsld + 8#64) 8 0 := by
  have e : addrOf inTaskTlsld = BitVec.ofNat 64 0x2200000 := P.tls 0 (by decide)
  rw [e]
  exact ⟨mapped_at hold_tls 8 8 (by rw [List.length_replicate]; decide),
    (wordOf_at hold_tls 8 8 (by rw [List.length_replicate]; decide)).trans (by decide +kernel)⟩

/-- The statics are off the address `0`. -/
theorem statics_pos_j (P : LabelPlan) : ∀ t ∈ proverData, 0 < (Kraken.label! t.1).toBitVec.toNat := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_dat ht
  have hb := dat_bounds i hi
  have h : (Kraken.label! (dat i).1).toBitVec = BitVec.ofNat 64 (datAddr i) := P.dat i hi
  rw [h, toNat_lit (n := datAddr i) (by omega)]
  omega

/-- **`EntryRoOpen` at the joint witness**, its relative words' targets below `2^31`. -/
theorem entryRoOpen_j (P : LabelPlan) {r : Path}
    (h : ∀ t ∈ proverRelro, ∀ l, RelroItem.rel32 l ∈ t.2 → (addrOf l).toNat < 2 ^ 31) :
    EntryRoOpen (mem r) :=
  ⟨relroNear_j P h, tlsWord_j P, tlsOffStatics_j P, statics_pos_j P⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.EntryWitness
