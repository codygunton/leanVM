module

public import ProverAsm.CommitImage
public import ProverAsm.Witness.EntryImg

/-!
# `CommitRoOpen` at the joint witness

What `CommitPre` asks of the image beyond the entries' premises (`CommitRoOpen`, `ProverAsm/CommitImage.lean`) holds at
the joint witness's memory, under any labels that meet its `LabelPlan`: the tables, the relocated tables and the
`tls_index`es each have a window of their own, and the `tls_index`es hold zeros.
-/

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Witness.Commit (mapped_at wordOf_at)

public section

variable [Kraken.Labels]

private theorem word_at {r : Bool} (o : Nat) (h : o + 8 ≤ 144)
    (hv : ((List.range 8).map fun i ↦ ((List.replicate 144 (0 : UInt8)).getD (o + i) 0).toNat * 256 ^ i).sum = 0) :
    ProverAsm.Runtime.WordAt (mem r) (BitVec.ofNat 64 0x2200000 + BitVec.ofNat 64 o) 8 0 :=
  ⟨mapped_at hold_tls o 8 (by rw [List.length_replicate]; exact h),
    (wordOf_at hold_tls o 8 (by rw [List.length_replicate]; exact h)).trans hv⟩

private theorem inTask_addr (P : LabelPlan) : addrOf inTaskTlsIndexLabel = BitVec.ofNat 64 0x2200000 :=
  P.tls 0 (by decide)

private theorem scratch_addr (P : LabelPlan) : addrOf scratchTlsIndexLabel = BitVec.ofNat 64 0x2200020 :=
  P.tls 2 (by decide)

/-- **`CommitRoOpen` at the joint witness.** -/
theorem commitRoOpen_j (P : LabelPlan) {r : Bool} : CommitRoOpen (mem r) where
  word l hl := by
    simp only [commitTls, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [inTask_addr P]
      exact word_at 8 (by decide) (by decide +kernel)
    · rw [scratch_addr P, show BitVec.ofNat 64 0x2200020 + 8#64 =
        BitVec.ofNat 64 0x2200000 + BitVec.ofNat 64 40 by decide]
      exact word_at 40 (by decide) (by decide +kernel)
  relro t ht t' ht' hne := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    have hij : i ≠ j := fun e ↦ hne (by subst e; rfl)
    have h1 := relro_length
    have hsi := relro_size _ (List.getElem_mem hi)
    have hsj := relro_size _ (List.getElem_mem hj)
    unfold Apart relroBytes
    rw [P.rel i hi, P.rel j hj, toNat_lit (n := relAddr i) (by unfold relAddr; omega),
      toNat_lit (n := relAddr j) (by unfold relAddr; omega)]
    unfold relAddr
    omega
  rc t ht := by
    have hne : t.1 ≠ Keccak.rcLabel := by
      have h : ∀ t ∈ Commit.X64.commitTables, t.1 ≠ Keccak.rcLabel := by decide +kernel
      exact h t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (rodata_mem t (commitTables_mem ht))
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (rodata_mem _ rcTable_mem)
    have hij : i ≠ j := fun h ↦ hne (by subst h; rw [e])
    have h1 := roSecs_length
    have hsi := roSecs_size _ (List.getElem_mem hi)
    have ha := P.ro j hj
    rw [e] at ha
    have ha' : TranscriptTier.rcAddr = BitVec.ofNat 64 (roAddr j) := ha
    unfold Apart
    rw [P.ro i hi, ha', toNat_lit (n := roAddr i) (by unfold roAddr; omega),
      toNat_lit (n := roAddr j) (by unfold roAddr; omega)]
    unfold roAddr TranscriptTier.rcSize
    omega
  tlsTables l hl a ha := by
    have hl' : l ∈ tlsIndexSyms := by
      have h : ∀ l ∈ commitTls, l ∈ tlsIndexSyms := by decide +kernel
      exact h l hl
    have ht := (tls_reg P (r := r) (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16))
      (List.mem_map_of_mem (f := addrOf) hl'))).1.1
    dsimp only at ht
    unfold Apart
    rcases List.mem_append.mp ha with h | h
    · have := (ro_reg P (r := r) h).1.2
      omega
    · have := (rel_reg P (r := r) h).1.2
      omega
  tlsTls := by
    rw [inTask_addr P, scratch_addr P]
    unfold Apart
    decide

end

end ProverAsm.Witness.EntryImg
