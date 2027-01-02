module

public import ProverAsm.Witness.TransformTwo
public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverAsm.Contract.Prove.ImageTables
public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# `commit_keeping`'s precondition with two threads and a real stack

`commit_pre_two`: `CommitPre` at `prove_execution`'s site (`proveCommitLoc`), in the two-thread memory of
`TwoState.lean`,
on each host with the facts of `HostFacts` and `ThreadFacts`, for each stack of at most `65536` bytes. The model state
of `Witness/Commit.lean` has one thread and no byte of stack.

The frame is `prove_execution`'s 2888 bytes, with the live-ins. The message is one lane block of `2 ^ 10` words
(`log_n = 16`, the least that `commit_keeping` takes), at the rate `1/2`. So the code has `2 ^ 11` rows, and `transform`
starts at layer `1`.

`stacks_two`: with a budget of 64 bytes for the runtime, the commitment's stack and `transform`'s are in that bound.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent w zs)
open ProverAsm.Statement (tableRegions vtableRegions dispatchVtables)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The message, and the words of `prove_execution`'s frame that the fragment reads. -/
def esC : List Ent := [
  (0x20003000#64, 8192, (zs 1024).flatMap K.toBytes), (off 0x20100000#64 136, 8, w 1),
  (off 0x20100000#64 920, 8, w (2 ^ 63 - 8)), (off 0x20100000#64 1832, 8, w 0x20003000),
  (off 0x20100000#64 1840, 8, w 1024), (off 0x20100000#64 1992, 8, w 16), (off 0x20100000#64 2000, 8, w 1)]

/-- Their places. -/
def layC : List (BitVec 64 × Nat) := [
  (0x20003000#64, 8192), (off 0x20100000#64 136, 8), (off 0x20100000#64 920, 8), (off 0x20100000#64 1832, 8),
  (off 0x20100000#64 1840, 8), (off 0x20100000#64 1992, 8), (off 0x20100000#64 2000, 8)]

/-- The message and the results. -/
def rsC : List (BitVec 64 × Nat) := [
  (0x20003000#64, 8192), (off 0x20100000#64 2688, 32), (off 0x20100000#64 2792, 48), (off 0x20100000#64 2720, 72),
  (off 0x20100000#64 2880, 8), (off 0x20100000#64 2840, 40)]

/-- The frame's slots that the fragment writes. -/
def frC : List (BitVec 64 × Nat) :=
  [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40), (296, 8), (320, 72),
    (480, 328), (1264, 40), (1344, 328), (1712, 48)].map fun r ↦ (off 0x20100000#64 r.1, r.2)

/-- The image's objects that `CommitPre` lists, as parts. -/
def partsC : List (Label × Nat × Nat) :=
  tabParts commitTables ++ (commitVtables ++ transformVtables).map (fun v ↦ (v.1, 0, 48)) ++
    [(ProverAsm.Statement.Keccak.rcLabel, 0, 192)]

/-- **The entry.** -/
def mC [Host] [End] (G C : Label → Nat) : MachineData where
  fsBase := 0
  regs := { rsp := 0x20100000, rbp := 0x1FFFFFFFFFFFFFFF }
  dmem := dT G C esC
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

/-- **The stacks of the commitment and of `transform`** over 64 bytes for the runtime. -/
theorem stacks_two : ProverAsm.Commit.X64.Keep.transformStack 64 ≤ 65536 ∧
    ProverAsm.Commit.X64.Keep.commitStack 64 ≤ 65536 := by
  have := ProverAsm.Commit.X64.Keep.stack_eqs 64
  omega

theorem data_commit : Data esC where
  len := by
    unfold esC
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NativeRustc.length_wordBytes,
      ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_replicate]
    decide
  lay := by
    rw [show esC.map (fun e ↦ (e.1, e.2.1)) = layC from rfl]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layC, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (show _ ∈ esC.map (fun e ↦ (e.1, e.2.1)) from List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem commit_quiet : (∀ l ∈ partsC.map (·.1), (∀ s ∈ busyStatics, s.1 ≠ l) ∧ l ∉ roLabels) ∧
    (partsC.map (·.1)).Nodup := by decide +kernel

theorem commit_table {t : Label × List UInt8} (h : t ∈ commitTables) : t ∈ proveImageAll.tables := by
  rcases List.mem_append.mp h with h | h
  · refine List.mem_append_right _ ?_
    show t ∈ proveOnlyAll.tables
    unfold proveOnlyAll
    simp only [List.mem_append]
    simp only [h, true_or, or_true]
  · exact transform_mem h

theorem commit_slot : ∀ v ∈ commitVtables ++ transformVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots :=
  fun v hv => by
  rcases List.mem_append.mp hv with h | h
  · have h : (v.1, vtableCall, v.2) ∈ callSlots commitVtables := List.mem_map.mpr ⟨v, h, rfl⟩
    refine List.mem_append_right _ ?_
    show _ ∈ proveOnlyAll.slots
    unfold proveOnlyAll
    simp only [List.mem_append]
    simp only [h, true_or, or_true]
  · exact transform_slot h

theorem rc_table : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables :=
  keccakFTables_sub List.mem_cons_self

theorem commit_parts : ∀ p ∈ partsC, Quiet p.1 ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  have hq := commit_quiet.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      have hs : t.2.length ≤ 0x4000 := prove_fits.tables t (commit_table ht)
      exact ⟨⟨table_label (commit_table ht), hq⟩, by dsimp only; omega⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact ⟨⟨slot_label (commit_slot v hv), hq⟩, show 0 + 48 ≤ 0x4000 by decide⟩
  · obtain rfl := List.mem_singleton.mp hp
    exact ⟨⟨table_label rc_table, hq⟩, by decide⟩

section
variable [Host]

theorem vt_parts (vs : List (Label × Label)) :
    vtableRegions (dispatchVtables vs) = (vs.map fun v ↦ (v.1, 0, 48)).map partOf := by
  unfold vtableRegions dispatchVtables
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => Prod.ext (BitVec.add_zero _).symm rfl

theorem image_parts : tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] = partsC.map partOf := by
  unfold partsC
  rw [tab_parts, vt_parts, List.map_append, List.map_append]
  exact congrArg _ (congrArg (fun x => [x]) (Prod.ext (BitVec.add_zero _).symm rfl))

variable {G C : Label → Nat} {S : Nat}

theorem regs_commit (hF : HostFacts G C) : CallRegs (rsC ++ partsC.map partOf) 0x200F0000 0x20100000 :=
  .append hF (area_regs (by decide +kernel) (by unfold Apart; decide +kernel)) (by decide +kernel)
    (parts_regs hF (fun p hp => (commit_parts p hp).1) (fun p hp => (commit_parts p hp).2) commit_quiet.2 (by decide))
    commit_parts

omit [Host] in
/-- The frame's slots are in the frame, off the message and the results. -/
theorem frame_slots : (∀ r ∈ frC, 0x20100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x20100B48) ∧
    ∀ r ∈ frC, ∀ s ∈ rsC, Apart r.1 r.2 s.1 s.2 := by
  unfold Apart
  decide +kernel

omit [Host] in
/-- A byte of a slot. -/
theorem slot_byte {q : BitVec 64} (h : InRegions frC q) : 0x20100000 ≤ q.toNat ∧ q.toNat < 0x20100B48 := by
  obtain ⟨r, hr, h⟩ := h
  have h1 := frame_slots.1 r hr
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
  omega

variable [End]

theorem stack_commit (hS : S ≤ 65536) : StackAt (mC G C) S 0x200F0000 0x20100000 where
  rsp := rfl
  room := by omega
  low := by decide
  top := by decide

theorem hold_commit (i : Nat) (h : i < 7) : HoldsAt (dT G C esC) (esC[i]'h).1 (esC[i]'h).2.2 :=
  dT_holds data_commit _ (List.getElem_mem h)

/-- A word of the frame. -/
theorem word_commit {k : Nat} {v : UInt64}
    (h : HoldsAt (dT G C esC) (off 0x20100000#64 k) (LeanVM.Protocol.KeccakHash.wordBytes v)) :
    frameWord (mC G C) k = v.toNat := (ProverAsm.Witness.TranscriptTier.wordAt8 h).2

/-- **The frame** with all that the fragment writes. -/
theorem frame_commit (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    FragmentFrame sT pE wE cellW 2 (scW C) S 2888 (rsC ++ partsC.map partOf ++ frC) (mC G C) [] := by
  have hD := data_commit
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  have hf : rspOf (mC G C) - BitVec.ofNat 64 8 = 0x200FFFF8#64 := by
    show 0x20100000#64 - BitVec.ofNat 64 8 = _
    decide
  have area : ∀ q, InRange 0x200FFFF8#64 (2888 + 8) q → Area q := fun q h => by
    have := rgN (A := 0x200FFFF8) (n := 2896) h (by decide)
    unfold Area
    omega
  have hfree : FreeRegs ((0x200FFFF8#64, 2888 + 8) :: (rsC ++ partsC.map partOf ++ frC)) := fun r hr q hq => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl (area q hq)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (regs_commit hF).free r hr q hq
      · have := slot_byte ⟨r, hr, hq⟩
        exact .inl (by unfold Area; omega)
  have hla := (rtAt (es := esC) hF hD).2.1
  unfold FragmentFrame
  rw [hf]
  refine ⟨show 8 ≤ (0x20100000#64).toNat by decide, show 0x20100000 + 2888 ≤ 2 ^ 64 by decide,
    dT_mapped (A := 0x20100000) hD (by decide), fun i hi => ?_,
    hfree.shared hF hT hD rfl hs, got_free hF fun q hq => ?_, fun p h hc => hs.scratch hF hT hc h, fun b hb => ?_⟩
  · have ha := area _ (ProverAsm.Runtime.inRange_add hi)
    exact ⟨free_own hF (.inl ha), fun h => free_busy hF (.inl ha) (scratch_busy hT h)⟩
  · have := area q hq
    unfold Area at this
    omega
  · obtain ⟨-, h2, -, -, h1, -⟩ := hla.2.2 b hb
    refine ProverAsm.Runtime.Fragment.apart_of_disjoint h1 (by decide) h2 (by unfold NoWrap; decide)
      fun q hq hq' => ?_
    have h3 := live_at hb hq
    have h4 := area q hq'
    unfold Area at h4
    omega

/-- The message's address. -/
theorem msg_commit : proveCommitLoc.msg (mC G C) = 0x20003000#64 :=
  congrArg (BitVec.ofNat 64) (word_commit (k := 1832) (v := 0x20003000) (hold_commit 3 (by decide)))

/-- The GOT slot of `__errno_location` is data memory off the stack. -/
theorem errno_commit (hF : HostFacts G C) (hS : S ≤ 65536) : OnceErrnoSlot S (mC G C) := by
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  refine ⟨?_, ?_, fun i hi hx => ?_⟩
  · rw [e]
    exact dT_mapped data_commit (by omega)
  · rw [e]
    unfold NoWrap
    rw [nat_ofNat (by omega)]
    omega
  · have := hs.inside hx
    rw [e, nat_add (by omega)] at this
    omega

/-- **`commit_keeping`'s precondition at `prove_execution`'s site**, with two threads and `S` bytes of stack. -/
theorem commit_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CommitPre (wrt 64) S sT 2 pE wE cellW (scW C) proveCommitLoc (zs 1024) (mC G C) := by
  have hD := data_commit
  have hs : StackAt (mC G C) S 0x200F0000 0x20100000 := stack_commit hS
  have hR := regs_commit hF
  have w136 : frameWord (mC G C) 136 = 1 := word_commit (hold_commit 1 (by decide))
  have w920 : frameWord (mC G C) 920 = 2 ^ 63 - 8 := word_commit (hold_commit 2 (by decide))
  have w1840 : frameWord (mC G C) 1840 = 1024 := word_commit (hold_commit 4 (by decide))
  have w1992 : frameWord (mC G C) 1992 = 16 := word_commit (hold_commit 5 (by decide))
  have w2000 : frameWord (mC G C) 2000 = 1 := word_commit (hold_commit 6 (by decide))
  have hmsg : proveCommitLoc.msg (mC G C) = 0x20003000#64 := msg_commit
  have hlen : proveCommitLoc.msgLen (mC G C) = 1024 := w1840
  have hlog : proveCommitLoc.logN (mC G C) = 16 := w1992
  have hrate : proveCommitLoc.rate (mC G C) = 1 := w136
  have hlm : (zs 1024).length = 1024 := List.length_replicate
  have hframe : proveCommitLoc.frame (mC G C) = frC := rfl
  have hrs : (proveCommitLoc.msg (mC G C), 8 * (zs 1024).length) :: proveCommitLoc.results (mC G C) ++
      tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] =
        rsC ++ partsC.map partOf := by
    rw [hmsg, hlm, ← image_parts, List.append_assoc, List.append_assoc, List.append_assoc]
    rfl
  have hfree : FreeRegs (rsC ++ partsC.map partOf ++ frC) := fun r hr q hq => by
    rcases List.mem_append.mp hr with hr | hr
    · exact hR.free r hr q hq
    · have := slot_byte ⟨r, hr, hq⟩
      exact .inl (by unfold Area; omega)
  have hRo : RegionsRo sT (mC G C) S ((proveCommitLoc.msg (mC G C), 8 * (zs 1024).length) ::
      proveCommitLoc.results (mC G C)) (tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) :=
    .of_regions (by rw [← List.append_assoc, ← List.append_assoc, hrs]; exact hR.regions hF hs)
  rw [hmsg] at hRo
  unfold CommitPre
  dsimp only
  rw [hrs, hframe, hlog, hrate, hlen, hmsg]
  refine ⟨rfl, show (0x20100000#64).toNat % 16 = 0 by decide, (frame_commit hF hT hS).of_none, hs.rtPre hF hD rfl,
    pool_readyT hF hT hD, ⟨?_, w920, ?_⟩,
    hs.tables hF hD rfl fun t ht => commit_table ht, fun v hv => vtables_at hF hD commit_slot hv,
    vtables_at (vs := [(claimOnceVtableLabel, claimOnceClosureLabel)])
      (v := (claimOnceVtableLabel, claimOnceClosureLabel)) hF hD (fun v hv => List.mem_singleton.mp hv ▸ claim_mem)
      List.mem_cons_self,
    ((file_at hF hD).table _ rc_table).1, ⟨by unfold NoWrap; rw [hlm]; decide, hold_commit 0 (by decide)⟩, hlm.symm,
    by decide, by decide, by decide, ⟨1, by rw [hlm], by decide, by decide⟩, hRo,
    fun r hr => ?_, fun r hr => ?_, fun q hq hr => ?_, hfree.scratch hF hT, hfree.panic hF hT hs,
    rodata_safe hD fun r hr q hq => ?_, hole_unmapped hD, errno_commit hF hS⟩
  · show BitVec.ofNat 64 0x1FFFFFFFFFFFFFFF = BitVec.ofNat 64 (2 ^ 61 - 1)
    decide
  · rw [w1840, w2000, w1992]
  · have hm : r ∈ rsC := List.mem_cons_of_mem _ hr
    have h : ∀ r ∈ rsC, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    have h := h r hm
    have := dT_mapped (G := G) (C := C) hD (A := r.1.toNat) (n := r.2) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have h := frame_slots.1 r hr
    have := dT_mapped (G := G) (C := C) hD (A := r.1.toNat) (n := r.2) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · obtain ⟨a, ha, h1⟩ := hq
    obtain ⟨b, hb, h2⟩ := hr
    have hq := slot_byte ⟨a, ha, h1⟩
    rcases List.mem_append.mp hb with hb | hb
    · have h3 := frame_slots.2 a ha b hb
      have h4 := frame_slots.1 a ha
      have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h1
      have h6 := (NativeRustcX64.Sym.inRange_iff (hR.noWrap b (List.mem_append_left _ hb))).mp h2
      unfold Apart at h3
      omega
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      have := win_low hF (win_of hF (commit_parts p hp).1.1 (commit_parts p hp).2 h2)
      omega
  · have low : ∀ r ∈ partsC.map partOf, InRange r.1 r.2 q → 648 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun r hr hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have := win_low hF (win_of hF (commit_parts p hp).1.1 (commit_parts p hp).2 hq)
      omega
    rw [← image_parts] at low
    rcases List.mem_append.mp hr with hr | hr
    · exact low r (List.mem_append_left _ hr) hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · have := panic_at hF hq
        omega
      · exact low r (List.mem_append_right _ hr) hq

/-- **The sizes there**: one lane, `2 ^ 11` rows of 8 words. No size check of the code fails (`Sized`). -/
theorem commit_sizes : proveCommitLoc.logN (mC G C) = 16 ∧ proveCommitLoc.rate (mC G C) = 1 ∧
    proveCommitLoc.msgLen (mC G C) = 1024 :=
  ⟨word_commit (hold_commit 5 (by decide)), word_commit (hold_commit 1 (by decide)),
    word_commit (hold_commit 4 (by decide))⟩

end

end

#guard_axioms stacks_two
#guard_axioms commit_pre_two

end ProverAsm.Witness.TwoState
