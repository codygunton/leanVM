module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecTwo
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Contract.Prove.ImageTables
import ProverAsm.Heavy

/-!
# What the callees of the recursive prover ask of the image, at the state with two threads

`rec_image_at`: `RecImage` holds at the state of `RecTwo.lean`, so its two structures, `RecEntry` and `RecImage`, hold together.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Statement.TranscriptTier (grindVtables)

public section

theorem tables_pos : ∀ t ∈ recTables ++ calleeTables, 0 < t.2.length := by decide +kernel
theorem jumps_pos : ∀ j ∈ openJumps, 0 < j.2.length := by decide +kernel
theorem grind_mem : ∀ v ∈ grindVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel
theorem nonce_labels : (firstNonceTables.map (·.1)).Nodup := by decide +kernel

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {S : Nat} {x : In}

/-- An object of the image has a byte, above address 8. -/
theorem obj_at (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) {n : Nat} (hn : 0 < n) : 0 < ((addrOf l, n) : BitVec 64 × Nat).2 ∧ 8 ≤ ((addrOf l, n) : BitVec 64 × Nat).1.toNat := by
  obtain ⟨h1, h2, -⟩ := part_at hF hl (o := 0) (n := 0) (by decide)
  rw [BitVec.add_zero] at h1
  exact ⟨hn, by dsimp only; omega⟩

/-- The read-only data. -/
theorem read_only (hF : HostFacts G C) : ∀ r ∈ readOnly, Read r ∧ 0 < r.2 ∧ 8 ≤ r.1.toNat := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · refine ⟨read_tables hF recTables_mem r hr, ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact obj_at hF (table_label (recTables_mem t ht)) (tables_pos t ht)
    · refine ⟨read_rec hF r hr, ?_⟩
      unfold recRo at hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
            exact obj_at hF (jump_label (jumps_mem j hj)) (Nat.mul_pos (by decide) (jumps_pos j hj))
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
            obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
            exact obj_at hF (tls_label (index_mem l hl)) (by decide)
        · rcases List.mem_cons.mp hr with rfl | hr
          · obtain ⟨h1, h2, -⟩ := part_at hF (slot_label once_slot) (o := vtableCallMut) (n := 8) (by decide)
            exact ⟨Nat.succ_pos 7, by show 8 ≤ (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut).toNat; rw [h1]; omega⟩
          · obtain rfl := List.mem_singleton.mp hr
            obtain ⟨h1, h2, -⟩ := errno_at hF
            exact ⟨Nat.succ_pos 7, by dsimp only; omega⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        exact obj_at hF (slot_label (callee_slots v hv)) (Nat.succ_pos 47)
  · refine ⟨read_vtables hF grind_mem r hr, ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact obj_at hF (slot_label (grind_mem v hv)) (Nat.succ_pos 47)

variable [End]

/-- **`RecImage` holds at this state.** -/
theorem rec_image_at (H : Grown G C σ d blocks) (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0xF0000) : RecImage S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d) := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hr : HeapRegs σ rsR 0x21210008 0x21300008 := H.regs hF (fun r hr ↦ ⟨(regs_place r hr).1, (regs_place r hr).2.imp_right fun h ↦ by omega⟩) regs_apart
  have hro := read_only hF
  have hit := it_at hT
  have lt : ∀ r ∈ readOnly, ∀ q, InRange r.1 r.2 q → q.toNat < 0x5000000 := fun r h q hq ↦ by
    have := (hro r h).1.2.1
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  have used : ∀ {q : BitVec 64}, q.toNat < 0x40001000 → σ.own q → 0x10000000 ≤ q.toNat := fun hl ho ↦ (own_at (H.own (by omega) ho)).1.1
  have sub : ∀ r ∈ ((ra x).ps, 288) :: ((ra x).owned ++ (ra x).psBufs.blocks), r ∈ rsR := by
    intro r h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · rw [← regions_eq (x := x), List.append_assoc]
      exact List.mem_append_right _ h
  have shared : ∀ {q : BitVec 64}, DispatchReads pE wE 2 cellW (mR d).dmem q ∨ WorkerMem σ wE 2 (scW C).tbs (mR d).dmem q → Busy q := fun h ↦ H.busy hF hT h
  refine ⟨⟨fun r h ↦ ?_, fun r h hq ↦ ?_⟩, fun r h ↦ (hro r h).2.2, ?_, fun q ⟨r, h, hq⟩ ⟨r', h', hq'⟩ ↦ ?_, got_free hF fun q hq ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · obtain ⟨⟨-, h1, h2, h3⟩, h4, -⟩ := hro r h
    exact ⟨h4, by unfold NoWrap; omega, h2, fun q hq ↦ H.some q (by have := lt r h q hq; omega), fun q hq ho ↦ by have := lt r h q hq; have := used (by omega) ho; omega,
      fun q hq hx ↦ by have := lt r h q hq; have := (hs.area hx).1; omega, fun q hq hx ↦ h3 q hq (shared hx), fun q hq hx ↦ h3 q hq (scratch_busy hT hx)⟩
  · have := lt r h _ hq
    have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
    omega
  · refine List.pairwise_map.mpr ((List.pairwise_map.mp nonce_labels).imp_of_mem fun {a b} ha hb hne ↦ ?_)
    have la := table_label (firstNonceTables_sub ha)
    have lb := table_label (firstNonceTables_sub hb)
    have fa := prove_fits.tables a (firstNonceTables_sub ha)
    have fb := prove_fits.tables b (firstNonceTables_sub hb)
    obtain ⟨a1, -, -⟩ := part_at hF la (o := 0) (n := 0) (by decide)
    obtain ⟨b1, -, -⟩ := part_at hF lb (o := 0) (n := 0) (by decide)
    rw [BitVec.add_zero] at a1 b1
    unfold Apart
    show (addrOf a.1).toNat + _ ≤ (addrOf b.1).toNat ∨ (addrOf b.1).toNat + _ ≤ (addrOf a.1).toNat
    rcases idxAddr_apart la lb hne with h | h <;> omega
  · have h1 := lt r (List.mem_append_right _ h) q hq
    have h2 := (hr.calm r' (sub r' h') q hq').2.2.1
    omega
  · obtain rfl : q = itT := byte_one hq
    omega
  · rcases h with h | ⟨i, hi, h⟩
    · exact it_used hF hT empty_data (H.back (.inl h))
    · exact it_scratch hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · obtain ⟨r, h1, h2⟩ := ro_fixed h
    have h3 := (fixed_off hF h1 h2).1
    have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
    unfold inTaskAt at h3
    omega
  · obtain ⟨-, -, h⟩ := arg_two (x := x) H hF hT
    refine ⟨show (0x21300008#64).toNat + 16 ≤ 2 ^ 64 by decide, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h q hq
    refine ⟨h1, h3, fun ⟨r, hr, hin⟩ ↦ h2 ?_, h4⟩
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (ra x).regions, regions_eq]
    exact ⟨r, (List.mem_append.mp hr).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (sub r h), hin⟩

end

end

#guard_axioms rec_image_at

end ProverAsm.Witness.RecTwo
