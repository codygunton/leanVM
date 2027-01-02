import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenRows
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecImage
import ProverAsm.Contract.Whir.OpenImage
import ProverAsm.Contract.Whir.RecStack
import ProverX64V3Clmul.BitFold.Contract
import ProverX64V3Clmul.Whir.EqualBlocks.Contract
import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop
import ProverAsm.Heavy

/-!
# What the opening's callees ask of the image, at the state with two threads

`open_image_two`: `OpenImage` holds at the entry of `open_batch_mixed_whir_stacked` of `OpenStates.lean`. So its two structures, `OpenPre` and `OpenImage`, hold together (`open_both_two`), on `ColdLib.host2` with the one model library
`States.holeLib`, with the code of the opening and of the span's drop in place, the runtime's contracts, and room for the stacks. These are the conditions that `opening_args` and `opening_but_rec` (`Whir/Open`) ask of the state.

**What it does not show**: the run of the recursive prover, which `opening_but_rec` takes as a premise, and that a run comes to this state.
-/

namespace ProverAsm.Witness.TwoState.OpenTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement.Keccak (firstNonceTables)
open ProverAsm.Witness.RecTwo (jumps_pos grind_mem nonce_labels obj_at cuts_two offR)

theorem openTables_pos : ∀ t ∈ openTables ++ calleeTables, 0 < t.2.length := by decide +kernel
theorem jobTables_pos : ∀ t ∈ openJobTables, 0 < t.2.length := by decide +kernel

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {rt : Runtime} {σ : RtState} {d : DataMem} {S : Nat}

omit [End] in
/-- The read-only data. -/
theorem open_only (hF : HostFacts G C) : ∀ r ∈ openReadOnly, Read r ∧ 0 < r.2 ∧ 8 ≤ r.1.toNat := fun r hr ↦ by
  unfold openReadOnly at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · refine ⟨read_vtables hF grind_mem r hr, ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact obj_at hF (slot_label (grind_mem v hv)) (Nat.succ_pos 47)
  rcases List.mem_append.mp hr with hr | hr
  · refine ⟨read_tables hF openTables_mem r hr, ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact obj_at hF (table_label (openTables_mem t ht)) (openTables_pos t ht)
  refine ⟨(read_open hF r hr).1, ?_⟩
  unfold openRo at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · obtain rfl := List.mem_singleton.mp hr
    exact obj_at hF (slot_label (grind_slot _ List.mem_cons_self)) (Nat.succ_pos 47)
  rcases List.mem_append.mp hr with hr | hr
  swap
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have : (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by
      simp only [List.append_assoc, List.mem_append] at hv
      rcases hv with h | h
      · exact open_slots v h
      · exact callee_slots v (by simp only [List.mem_append]; tauto)
    exact obj_at hF (slot_label this) (Nat.succ_pos 47)
  rcases List.mem_append.mp hr with hr | hr
  swap
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨h1, h2, -⟩ := part_at hF (slot_label (once_slot _ List.mem_cons_self)) (o := vtableCallMut) (n := 8) (by decide)
      exact ⟨Nat.succ_pos 7, by show 8 ≤ (addrOf claimOnceVtableLabel + BitVec.ofNat 64 vtableCallMut).toNat; rw [h1]; omega⟩
    · obtain rfl := List.mem_singleton.mp hr
      obtain ⟨h1, h2, -⟩ := errno_at hF
      exact ⟨Nat.succ_pos 7, by dsimp only; omega⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
    exact obj_at hF (tls_label (index_mem l hl)) (by decide)
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact obj_at hF (table_label (jobTables_mem t ht)) (jobTables_pos t ht)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact obj_at hF (jump_label (jumps_mem j hj)) (Nat.mul_pos (by decide) (jumps_pos j hj))

omit [Kraken.Labels] [End] in
theorem args_place : ∀ r ∈ rsO, r.1.toNat + r.2 ≤ 0x21300010 ∨ 0x21300020 ≤ r.1.toNat := by decide +kernel

/-- **`OpenImage` holds at this state.** -/
theorem open_image_two (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hS : S ≤ 0xF0000) : OpenImage S σ 2 pE wE (tbE 0) cellW (scW C) oa (mO d) := by
  have hN := hM.near
  have hs : StackAt (mO d) S 0x21210008 0x21300008 := stack_open hS
  have hr := args_open hF hM
  have hro := open_only hF
  have hit := it_at hT
  have lt : ∀ r ∈ openReadOnly, ∀ q, InRange r.1 r.2 q → 8 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun r h q hq ↦ by
    have := (hro r h).1.2.1
    have := (hro r h).2.2
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  have shared : ∀ {q : BitVec 64}, DispatchReads pE wE 2 cellW (mO d).dmem q ∨ WorkerMem σ wE 2 (scW C).tbs (mO d).dmem q → Busy q := fun h ↦ hN.busy hF hT h
  refine ⟨⟨fun r h ↦ ?_, fun r h hq ↦ ?_⟩, fun r h ↦ (hro r h).2.2, ?_, fun q ⟨r, h, hq⟩ ⟨r', h', hq'⟩ ↦ ?_, got_free hF fun q hq ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · obtain ⟨⟨-, h1, h2, h3⟩, h4, -⟩ := hro r h
    exact ⟨h4, by unfold NoWrap; omega, h2, fun q hq ↦ hN.some q (lt r h q hq).1 (by have := lt r h q hq; omega), fun q hq ho ↦ by have := lt r h q hq; have := hN.own_at ho; omega,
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
    have hm : r' ∈ rsO := by
      rw [← regions_open, List.append_assoc]
      rcases List.mem_cons.mp h' with rfl | h'
      · exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
      · exact List.mem_append_right _ h'
    have h2 := (hr.calm r' hm q hq').2.2.1
    omega
  · obtain rfl : q = itT := byte_one hq
    omega
  · rcases h with h | ⟨i, hi, h⟩
    · exact it_used hF hT hN.data (hN.uses (.inl h))
    · exact it_scratch hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · obtain ⟨r, h1, h2⟩ := ro_fixed h
    have h3 := (fixed_off hF h1 h2).1
    have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
    unfold inTaskAt at h3
    omega
  · intro b hb
    have hL := hN.rt.2.1.2.2 b hb
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint hL.2.2.2.2.1 (Nat.succ_pos _) hL.2.1 (by unfold NoWrap; rw [hs.sub]; omega) fun q h1 h2 ↦ ?_
    have h3 := (hs.area h2).1
    rw [hN.live] at hb
    rcases List.mem_append.mp hb with hb | hb
    · have := hN.place b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h1
      omega
    · have := live_at hb h1
      omega
  · show (0x21300008#64).toNat + 24 ≤ 2 ^ 64
    decide
  · have h1 : 0x21300010 ≤ q.toNat ∧ q.toNat < 0x21300020 := ProverAsm.Runtime.LibcWitness.rgN (A := 0x21300010) (n := 16) hq (by decide)
    have ha : Area q := ⟨by omega, by omega⟩
    have hb := free_busy hF (.inl ha)
    refine ⟨fun ho ↦ by have := hN.own_at ho; omega, fun hx ↦ hb (shared hx), fun ⟨r, h, hx⟩ ↦ ?_, fun e ↦ ?_, got_free hF fun p hp ↦ ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hb (scratch_busy hT ⟨r, h, hx⟩)
      · rw [regions_open] at h
        have h2 := args_place r h
        have h3 := (hr.place r h).2.1
        have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hx
        omega
    · have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
      rw [e] at h1
      unfold inTaskAt at h1
      omega
    · obtain rfl := byte_one hp
      omega

end

/-! ## On the host -/

open ProverAsm.Witness.States ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **What `opening_args` and `opening_but_rec` ask of the state holds together**, with two threads: the code of the opening and of the span's drop in place, `OpenPre`, `OpenImage`, few claims, the runtime's contracts of one library, and a stack
with room for the callees, for a dispatch of budget `Sd` and for `BitFold::new`. -/
theorem open_both_two : ∃ (rt : Runtime) (Sr Sd S : Nat) (tb cell : BitVec 64) (sc : Scratches) (σ : RtState) (pool wp : BitVec 64) (a : OpenArgs) (m0 : MachineData) (k : Nat),
    Placed ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k ∧ OpenPre rt S σ 2 pool wp tb cell sc a m0 ∧ OpenImage S σ 2 pool wp tb cell sc a m0 ∧ sc.tbs 0 = tb ∧ a.rest.length + 1 ≤ maxStackedClaims ∧
      Contracts rt Sr tb cell sc.off ∧ TranscriptTier.duplexStack + 8 + openFrame ≤ S ∧ (∃ ks, Placed ProverX64V3Clmul.Runtime.EnteredSpanDrop.code ks) ∧ ProverX64V3Clmul.Whir.EqualBlocks.frame + rt.budget ≤ Sd ∧
      Sd + drainFrame + 8 + openFrame ≤ S ∧ ProverX64V3Clmul.BitFold.newStack Sr + (openFrame + 8) ≤ S := by
  obtain ⟨_⟩ := end_exists
  obtain ⟨σ, d, hM⟩ := mem_two
  have h2 := open_pre_two hostFacts2 ColdFill.threads2 hM (Nat.le_refl _)
  have h3 := open_image_two hostFacts2 ColdFill.threads2 hM (Nat.le_refl _)
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq, ← tb_eq] at h2 h3
  obtain ⟨c⟩ := cuts_two
  have hs := placed2 (f := Place.Runtime1.fEnteredSpanDrop) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns]))
  exact ⟨holeLib, holeLib.budget, ProverX64V3Clmul.Whir.EqualBlocks.frame + holeLib.budget, 0xF0000, tbP, tbP + addrOf workerIdDtpoffLabel, scW (startOf cellsAt), σ, pE, wE, oa, mO d, _, c.openPlaced, h2, h3, tb_eq.symm,
    by rw [show oa.rest.length = 146 from all_len]; decide, c.calls.contracts.1, by decide, hs, Nat.le_refl _, by decide +kernel, by decide +kernel⟩

#guard_axioms open_image_two
#guard_axioms open_both_two

end ProverAsm.Witness.TwoState.OpenTwo
