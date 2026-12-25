module

public import ProverAsm.Witness.Commit
public import ProverAsm.Contract.Commit.TransformEntry

/-!
# `transform`'s entry facts hold together with its precondition

`transform_pre_entry`: at the one state `sTr` of `Witness/Commit.lean`, for the writing sink `sinkJob`, `TransformPreAt`
and `TransformEntry` hold at once, so the precondition of the proved contract (`TransformSpecAt` at `TransformEntry`) is
not vacuous. The jump table is the pinned one's shape at `0x80600` (`jtT`).

`transform_entryAt` proves the fields one by one: the regions and the tables by their addresses, the job's block at
`0x61000` off all of them, `Fresh` the unmapped memory, and the sink's facts on the race-free branch (`sinkFrames`). The
plan of the one-row window fuses no rows, so `conv` holds with nothing to show: the writing sink's `Same` is equality,
and with fused rows the field would be false for it.
-/

@[expose] public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformFacts

/-- The gathered passes' jump table in the witness: its label and its bytes there. -/
def jtT : Label × List UInt8 := (".LJTI627_0", jtW)

/-- **The jump table holds its bytes**, off the `n` bytes of stack of `m`. -/
theorem tablesAt_jt (m : MachineData) (hm : m.dmem = dm) (n : Nat) (hs : OffStackD m n 0x80600 16) :
    TablesAt m n [jtT] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  have ha : (Kraken.label! jtT.1).toBitVec = 0x80600 := by decide
  have hl : jtT.2.length = 16 := by decide
  rw [TableAt, TableDataAt, BufAt, hm, ha, hl]
  exact ⟨⟨hold_jt, by decide⟩, mapped_of hold_jt 16 (show 16 ≤ jtW.length by decide), hs.1, hs.2⟩

/-- **The writing sink's calls change only the sink's own memory** (`SinkFrames`, the race-free branch): no block
allocated, no word renamed, the write the byte `0x61000` of the job's, for a heap that no memory changes. -/
theorem sinkFrames {exe : Executable} {rt : Runtime} {Ss : Nat} {sink : Sink} {j : SinkJob} {first k : Nat}
    {blk : Nat → List K} (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64) (Pre Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (hH : ∀ d d', H d' = H d)
    (Ready : Claim → DataMem → Prop) (hR : ∀ c d d', Ready c d → Kept d d' → Ready c d')
    (hI : ∀ d d', Inv d → Kept d d' → Inv d') (hJ : ∀ p, J p → OffRt σ T sc.tbs sc.off sc.lines p)
    (Free : BitVec 64 → Prop) (rs : List (BitVec 64 × Nat)) (n : Nat) (d0 : DataMem)
    (hW : J 0x61000 ∧ ¬ InRegions rs 0x61000) (hcell : ∀ i < 8, cell + BitVec.ofNat 64 i ≠ 0x61000) :
    SinkFrames exe rt Ss sink j first k blk σ T sc cell (fun _ ↦ wr) Eq Pre Inv J H Ready Free rs n d0 :=
  let ⟨hu, hcf, hif, his, hrs, hff, hrace, hat, hcom, hrf⟩ := sinkAdmissible_w cell Inv Ready hR hI Free hcell
  ⟨_, _, _, _, hu, hcf, fun _ _ h ↦ h.elim, hif, his, hrs, hff, hJ, fun _ _ hp ↦ hp ▸ hW, fun _ h ↦ h.elim,
    fun _ _ h _ hp ↦ .inl (h ▸ hp), fun d d' _ ↦ hH d d',
    .inl ⟨_, fun _ _ h ↦ h, hrace, hat, hcom, hrf, fun d d' _ ↦ hH d d'⟩⟩

/-- `transform`'s writable regions at `sTr`. -/
theorem entryRw_tr : entryRw scr aTr nttEv nttTb sTr =
    (off (rspOf sTr) 8, 8) :: ([(0x36000, 48), (0x30000, 40), (0x31000, 16), (0x32000, 32), (0x33000, 8), (nttP, 48),
      (nttEv, 8), (nttTb, 6144)] ++ [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) := by
  rw [entryRw, aTr_regions]

/-- The heap's one block is the job's. -/
theorem jobBytes_of_heap {d : DataMem} {p : BitVec 64} (h : HeapAt jobHeap d p) : jobBytes p := by
  obtain ⟨b, hb, hin⟩ := h
  obtain rfl := List.mem_singleton.mp hb
  exact hin

/-- What `transform` keeps at `sTr` is none of the job's bytes. -/
theorem held_not_job {p : BitVec 64} (h : Held 0 1 0x4000 0x5000 0x6000 scr aTr jtT nttEv nttTb sTr p) :
    ¬ jobBytes p := by
  rcases h with h | h | h | ⟨i, hi, h⟩
  · exact jobBytes_off_stack h
  · rw [entryRw_tr] at h
    exact not_jobBytes (regionsApart_of _ _ (by decide +kernel)) h
  · exact not_jobBytes (regionsApart_of (poolLay ++ staticLay) _ (by decide +kernel)) (dispatchReads_in h)
  · obtain rfl : i = 0 := by omega
    exact not_jobBytes (regionsApart_of [(scratchCell (scr.tbs 0) scr.off, scratchCellBytes)] _ (by decide))
      ⟨_, List.mem_singleton_self _, h⟩

/-- **`transform`'s entry facts hold at `sTr`**, for the writing sink. -/
theorem transform_entryAt : TransformEntryAt ⟨0, []⟩ rt 0 0 σ 1 0x4000 0x5000 0x6000 scr aTr sinkJob jobBytes jobHeap
    jtT nttEv nttTb sTr where
  rw := by
    rw [entryRw_tr]
    exact RegionsRo.of_regions (regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
  scr := by
    rw [entryRw_tr]
    exact scratchPre _ (by decide +kernel)
  shared := fun q hq ↦ by
    rw [entryRw_tr]
    exact regionsApart_of (poolLay ++ staticLay) _ (by decide +kernel) q (dispatchReads_in hq)
  jtSafe := rodataSafe _ (by decide) (mapped_tables (tablesAt_jt sTr rfl 0 (by decide)))
  jtAt := tablesAt_jt sTr rfl 0 (by decide)
  offJ := fun p hp ↦ by
    rw [entryRw_tr] at hp
    exact not_jobBytes (regionsApart_of _ _ (by decide +kernel)) hp
  slotJ := fun _ hp ↦
    not_jobBytes (regionsApart_of [sinkSlot aTr] _ (by decide +kernel)) ⟨_, List.mem_singleton_self _, hp⟩
  roJ := fun _ p _ hp hJ ↦ absurd hJ (not_jobBytes (regionsApart_of (entryRo aTr jtT) _ (by decide +kernel)) hp)
  heap := fun p hp hH ↦ held_not_job hp (jobBytes_of_heap hH)
  fresh := fun p hm _ hF ↦ by
    rcases hF with ho | hu | ⟨i, -, hl⟩
    · exact ho
    · rw [show sTr.dmem = dm from rfl, Option.isNone_iff_eq_none.mp hu] at hm
      cases hm
    · exact absurd hl (by unfold InRange lineBlock; simp)
  conv := fun h ↦ absurd h (by decide)
  wNz := by decide
  msgNz := by decide
  sink := by
    rw [aTr_regions]
    refine sinkFrames _ 1 _ 0x6000 _ _ _ _ (fun _ _ ↦ rfl) _
      (fun _ _ _ h hk i h1 h2 ↦ ⟨(h i h1 h2).1, (h i h1 h2).2.1, (h i h1 h2).2.2.1, hk _ (h i h1 h2).2.2.2⟩)
      (fun _ _ h hk ↦ sinkJob_inv_kept h hk) (fun _ ↦ jobBytes_offRt) _ _ _ _
      ⟨by unfold jobBytes InRange; decide, fun h ↦ ?_⟩ (by decide)
    exact not_jobBytes (regionsApart_of _ _ (by decide +kernel)) h (by unfold jobBytes InRange; decide)

/-- **`transform`'s entry facts hold at `sTr`** (`TransformEntry`, the predicate its contract is proved at). -/
theorem transform_entry :
    TransformEntry ⟨0, []⟩ rt 0 0 0x6000 jtT σ 1 0x4000 0x5000 scr aTr sinkJob jobBytes jobHeap sTr :=
  ⟨nttEv, nttTb, nttAt_dm, transform_entryAt⟩

/-- **`transform`'s precondition and its entry facts hold together**, at one state with one sink. -/
theorem transform_pre_entry :
    TransformPreAt rt 0 σ 1 0x4000 0x5000 0x6000 scr aTr sinkJob jobBytes jobHeap sTr ∧
      TransformEntry ⟨0, []⟩ rt 0 0 0x6000 jtT σ 1 0x4000 0x5000 scr aTr sinkJob jobBytes jobHeap sTr :=
  ⟨transform_pre.toAt, transform_entry⟩

#guard_axioms sinkFrames
#guard_axioms transform_pre_entry

end ProverAsm.Witness.Commit
