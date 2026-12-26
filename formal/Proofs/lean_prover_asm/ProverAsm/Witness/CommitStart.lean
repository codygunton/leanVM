module

public import ProverAsm.Witness.CommitEntry
public import ProverAsm.Contract.Commit.CommitEntry

/-!
# `commit_keeping`'s entry facts hold together with its precondition

`CommitPre` and `CommitEntry` hold at once, so the precondition of the proved contract (`CommitSpecAt` at
`CommitEntry`) is not vacuous. The jump table is the pinned one's shape at `0x80600` (`jtT`).

- `commit_pre_entry`: at the state `sC` of `Witness/Commit.lean`, the arguments and results at fixed addresses;
- `commit_pre_entry_prove`: at `proveCommitLoc`, the place in `cpu::prove_execution` the contract is proved at: the
  arguments and results in its `2888`-byte frame (`frameO`, at `rspO`), a message of one lane of two words, `log_n = 7`,
  the rate `1/2`.

Both with no byte of stack and one thread.
-/

@[expose] public section

namespace ProverAsm.Witness.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit

/-- The jump table's bytes at `sC`. -/
theorem tablesAt_jtC : TablesAt sC 0 [jtT] := tablesAt_jt sC rfl 0 (by decide)

/-- The jump table apart from `commit_keeping`'s other regions. -/
theorem regions_jtC : RegionsRo σ sC 0 (commitRw locC scr (zs 2) sC) (tableRegions [jtT]) :=
  RegionsRo.of_regions (regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- The word that holds the sink's `call` is apart from the read-only data `absorb` reads. -/
theorem sinkSlot_apart : ∀ t ∈ tableRegions absorbTables ++ [claimOnceSlot],
    Apart (addrOf commitSinkVtableLabel + BitVec.ofNat 64 vtableCall) 8 t.1 t.2 := by
  unfold Apart
  decide +kernel

/-- **`commit_keeping`'s entry facts hold at `sC`.** -/
theorem commit_entry : CommitEntry locC jtT 0x6000 0 σ 1 0x4000 0x5000 scr (zs 2) sC where
  msgNz := by decide
  table :=
    { bytes := tablesAt_jtC
      regions := regions_jtC
      frame := fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
      scratch := scratchPre _ (by decide)
      rodata := rodataSafe _ (by decide) (mapped_tables tablesAt_jtC)
      shared := fun p hp ↦ regionsApart_of (poolLay ++ staticLay) _ (by decide) p (dispatchReads_in hp) }
  sinkSlot := sinkSlot_apart

/-- **`commit_keeping`'s precondition and its entry facts hold together**, at one state. -/
theorem commit_pre_entry :
    CommitPre rt 0 σ 1 0x4000 0x5000 0x6000 scr locC (zs 2) sC ∧
      CommitEntry locC jtT 0x6000 0 σ 1 0x4000 0x5000 scr (zs 2) sC :=
  ⟨commit_pre, commit_entry⟩

/-! ## At `prove_execution`'s site -/

/-- `commit_keeping`'s start at `prove_execution`'s frame (`frameO`, at `rspO`): RBP the bound of a `Vec`'s length. -/
def sP : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspO, rbp := 0x1FFFFFFFFFFFFFFF }, dmem := dm }

/-- The frame's word at `o`. -/
theorem wordP {o v : Nat} (ho : o + 8 ≤ 2888)
    (h : ((List.range 8).map fun i ↦ ((frameO r13O rbpO).getD (o + i) 0).toNat * 256 ^ i).sum = v) :
    frameWord sP o = v :=
  (wordOf_at holdF o 8 (by rw [length_frameO]; exact ho)).trans h

theorem msgP : proveCommitLoc.msg sP = 0x50000 := by
  show BitVec.ofNat 64 (frameWord sP 1832) = _
  rw [wordP (o := 1832) (v := 0x50000) (by decide +kernel) (by decide +kernel)]
  rfl

theorem lenP : proveCommitLoc.msgLen sP = 2 := wordP (by decide +kernel) (by decide +kernel)

theorem logNP : proveCommitLoc.logN sP = 7 := wordP (by decide +kernel) (by decide +kernel)

theorem rateP : proveCommitLoc.rate sP = 1 := wordP (by decide +kernel) (by decide +kernel)

theorem liveInP : proveCommitLoc.liveIn sP := by
  refine ⟨by decide +kernel, wordP (by decide +kernel) (by decide +kernel), ?_⟩
  rw [wordP (o := 1840) (v := 2) (by decide +kernel) (by decide +kernel),
    wordP (o := 2000) (v := 1) (by decide +kernel) (by decide +kernel),
    wordP (o := 1992) (v := 7) (by decide +kernel) (by decide +kernel)]

/-- `CommitPre`'s writable regions at `sP`. -/
theorem commitRw_P : commitRw proveCommitLoc scr (zs 2) sP = (0x50000, 8 * (zs 2).length) ::
    proveCommitLoc.results sP ++ [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)] := by
  rw [commitRw, msgP]

theorem regionsP : RegionsRo σ sP 0 (commitRw proveCommitLoc scr (zs 2) sP)
    (tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]) := by
  rw [commitRw_P]
  exact RegionsRo.of_regions (regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- `CommitPre`'s regions with the tables at `sP`. -/
def rsP : List (BitVec 64 × Nat) :=
  (0x50000, 8 * (zs 2).length) :: proveCommitLoc.results sP ++ tableRegions commitTables ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(scr.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-- The entry at `rspO` holds the frame's bytes. -/
theorem stackOkP : StackOk sP 0 :=
  stackOk0 sP 56 (by decide +kernel) rfl rfl (show 8 ≤ (frameO r13O rbpO).length by rw [length_frameO]; decide +kernel)
    (by decide +kernel)

theorem fragmentFrameP {ix : List (BitVec 64 × Nat)} :
    FragmentFrame σ 0x4000 0x5000 0x6000 1 scr 0 proveCommitLoc.frameBytes (rsP ++ proveCommitLoc.frame sP) sP ix :=
  fragmentFrame_of 2888 _ sP 56 (by decide +kernel) rfl rfl
    (show 2888 ≤ (frameO r13O rbpO).length by rw [length_frameO]) (by decide +kernel) (by decide +kernel)
    (regionsApart_of _ _ (by decide +kernel)) (regionsApart_of _ _ (by decide +kernel))
    (regionsApart_of _ _ (by decide +kernel))
    (by decide +kernel) stackOkP
      (by unfold OffStack NoWrap Apart; decide +kernel) (stackOffLive_of (by decide +kernel))

theorem frameApartP : RegionsApart (proveCommitLoc.frame sP) rsP := regionsApart_of _ _ (by decide +kernel)

theorem scratchPreP : ScratchPre 1 scr (rsP ++ proveCommitLoc.frame sP) := scratchPre _ (by decide +kernel)

theorem panicFreeP : PanicFree 0 (rsP ++ proveCommitLoc.frame sP ++ scr.regions 1) sP :=
  panicFree _ _ _ (by unfold OffStack NoWrap Apart; decide +kernel) (regionsApart_of _ _ (by decide +kernel))

theorem tablesAtP : TablesAt sP 0 commitTables :=
  tablesAt_append (tablesAt_append (tablesAt_append (tablesAt_of sP rfl _ _ (by decide +kernel))
    (frobeniusAt sP rfl _ (by decide +kernel))) (tablesAt_of sP rfl _ _ (by decide +kernel)))
    (tablesAt_of sP rfl _ _ (by decide +kernel))

/-- Every slot of the frame is data memory. -/
theorem mappedP {o n : Nat} (h : o + n ≤ 2888) : Mapped sP.dmem (frameAt sP o) n :=
  mapped_at holdF o n (by rw [length_frameO]; exact h)

/-- **`commit_keeping`'s precondition holds at `prove_execution`'s site.** -/
theorem commit_pre_prove : CommitPre rt 0 σ 1 0x4000 0x5000 0x6000 scr proveCommitLoc (zs 2) sP := by
  have hrw := regionsP
  rw [commitRw_P] at hrw
  unfold CommitPre
  dsimp only
  rw [msgP, lenP, logNP, rateP]
  refine ⟨rfl, by decide +kernel, fragmentFrameP,
    rtPre _ rfl (by unfold GotOffStack scratchRet InRange; decide +kernel) stackOkP, poolReady, liveInP, tablesAtP,
    vtablesAt_commit, claimOnceVtableAt_dm, rcAt_dm, ⟨noWrap_of (by decide +kernel), hold 50 (by decide +kernel)⟩,
    rfl, by decide +kernel, le_refl _, by decide +kernel, ⟨1, rfl, le_refl _, by decide +kernel⟩, hrw, ?_, ?_, frameApartP,
    scratchPreP, panicFreeP,
    rodataSafe _ (by decide +kernel) (mapped_regions_append (mapped_regions_append (mapped_regions_append
      (mapped_tables tablesAtP) (mapped_vt_ood (commitVtables ++ transformVtables) fun _ h ↦ by
        simp only [vtC, List.mem_append] at h ⊢; tauto)) mapped_panicRcSlot) mapped_scratchTls),
    inlineDispatchPre sP rfl _ mapped_vt_transform (by decide +kernel) stackOkP
      (by unfold OffStack NoWrap Apart; decide +kernel),
    scratchTls_m, scratchDtpoff_scr, cxaLinked, stackOffLive_of (by decide +kernel), holeUnmapped_dm⟩
  · intro r hr
    simp only [CommitLoc.results, proveCommitLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact mappedP (by decide +kernel)
  · intro r hr
    simp only [proveCommitLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mappedP (by decide +kernel)

/-- The jump table's bytes at `sP`. -/
theorem tablesAt_jtP : TablesAt sP 0 [jtT] := tablesAt_jt sP rfl 0 (by decide +kernel)

/-- **`commit_keeping`'s entry facts hold at `prove_execution`'s site.** -/
theorem commit_entry_prove : CommitEntry proveCommitLoc jtT 0x6000 0 σ 1 0x4000 0x5000 scr (zs 2) sP where
  msgNz := by rw [msgP]; decide
  table :=
    { bytes := tablesAt_jtP
      regions := by
        rw [commitRw_P]
        exact RegionsRo.of_regions (regions_of _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
      frame := regionsApart_of _ _ (by decide +kernel)
      scratch := scratchPre _ (by decide +kernel)
      rodata := rodataSafe _ (by decide +kernel) (mapped_tables tablesAt_jtP)
      shared := fun p hp ↦ regionsApart_of (poolLay ++ staticLay) _ (by decide +kernel) p (dispatchReads_in hp) }
  sinkSlot := sinkSlot_apart

/-- **`commit_keeping`'s precondition and its entry facts hold together at `prove_execution`'s site**, where
`keep_spec` proves its contract. -/
theorem commit_pre_entry_prove :
    CommitPre rt 0 σ 1 0x4000 0x5000 0x6000 scr proveCommitLoc (zs 2) sP ∧
      CommitEntry proveCommitLoc jtT 0x6000 0 σ 1 0x4000 0x5000 scr (zs 2) sP :=
  ⟨commit_pre_prove, commit_entry_prove⟩

#guard_axioms commit_pre_entry
#guard_axioms commit_pre_entry_prove

end ProverAsm.Witness.Commit
