module

public import ProverAsm.Witness.WhirPre
public import ProverAsm.Commit.X64.Rows.L0Handoff
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The state at the L0 call of `rows`

`l0_handoff`: all that `SelectedRowsAtL0` (`ProverAsm/Commit/X64/Rows/SelectedTarget.lean`) asks of the state after
`group_positions` has returned, in one state of `WhirPre.lean`'s memory: the smallest stack that the ladder admits
(`logN = 16`, `ρ = 1`), one lane of zero words, its codeword kept whole (tag `0`, as in the guests' proofs), one query, and
`rows`' stack above 4096 bytes for the library. The host's premises (the placed code and the library's contracts) are not here.
-/

namespace ProverAsm.Witness.WhirPre

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Statement (TablesAt tableRegions stackOf RodataSafe tlsIndexRegions vtableRegions dispatchVtables)
open ProverAsm.Witness.Commit (holdsAt_storeAll mapped_of usizeAt_of noWrap_of regionsApart_of w z)
open ProverAsm.Commit.X64.Keep (dataBlocks codewordBlock)
open Deployment.C4.Target

attribute [local instance] labelsW

set_option maxRecDepth 100000

public section

/-- The frame's state. -/
@[expose] def mL : MachineData := { regs := { rsp := UInt64.ofBitVec rspL }, dmem := dm, fsBase := 0 }

/-- A word of the frame's group. -/
theorem uL (i : Nat) (hi : i < groups[22].length) {a : BitVec 64} {n : Nat} (ha : groups[22][i].1 = a)
    (hb : groups[22][i].2.2 = w n) (hn : n < 2 ^ 64) : UsizeAt dm a n := usz 22 (by decide) i hi ha hb hn

theorem wordL (i : Nat) (hi : i < groups[22].length) {a : BitVec 64} {n : Nat} (ha : groups[22][i].1 = a)
    (hb : groups[22][i].2.2 = w n) (hn : n < 2 ^ 64) : wordOf dm a 8 = n :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt (uL i hi ha hb hn)).2

/-- The `ProverData` of the codeword that is kept whole. -/
theorem dataAtL : ProverDataAt dm aPk ⟨aEv, aTb, aNodes⟩ 16 1 stackW := by
  have hcw : CodewordAt dm aPk 11 1 8 (laneMsg stackW 1 8 1024) stackW :=
    ⟨uL 8 (by decide) rfl rfl (by decide), uL 9 (by decide) rfl rfl (by decide), uL 10 (by decide) rfl rfl (by decide),
      1, 14, uL 11 (by decide) rfl rfl (by decide), uL 12 (by decide) rfl rfl (by decide), le_refl _, by decide,
      Or.inl ⟨uL 7 (by decide) rfl rfl (by decide), aCw,
        vecAt_of (uL 13 (by decide) rfl rfl (by decide)) (uL 14 (by decide) rfl rfl (by decide))
          (uL 15 (by decide) rfl (by rw [List.length_ofFn]; rfl) (by rw [List.length_ofFn]; decide))
          (by rw [List.length_ofFn]) (by decide) (by decide) (by decide),
        noWrap_of (by rw [List.length_ofFn]; decide), hold 22 (by decide) 28 (by decide)⟩⟩
  have hntt : NttAt dm (off aPk 72) aEv aTb 11 :=
    ⟨⟨vecAt_of (uL 16 (by decide) rfl rfl (by decide)) (uL 17 (by decide) rfl rfl (by decide))
        (uL 18 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
        noWrap_of (by decide), hold 12 (by decide) 1 (by decide)⟩,
      vecAt_of (uL 19 (by decide) rfl rfl (by decide)) (uL 20 (by decide) rfl rfl (by decide))
        (uL 21 (by decide) rfl rfl (by decide)) (le_refl _) (by decide) (by decide) (by decide),
      noWrap_of (by rw [ProverAsm.Contract.Commit.length_nttTables]; decide), hold 12 (by decide) 2 (by decide)⟩
  have htree : CutTreeAt dm (off aPk 120) aNodes 11 (cutOf 11) word0 :=
    ⟨vecAt_of (uL 22 (by decide) rfl rfl (by decide)) (uL 23 (by decide) rfl rfl (by decide))
        (uL 24 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      ⟨noWrap_of (by decide), hold 12 (by decide) 3 (by decide)⟩,
      uL 25 (by decide) rfl (by decide) (by decide), uL 26 (by decide) rfl rfl (by decide)⟩
  unfold ProverDataAt
  rw [stackW_len]
  exact ⟨hcw, hntt, htree, uL 27 (by decide) rfl (by decide) (by decide)⟩

theorem l0Positions_zero : l0Positions 16 1 stackW [0] = [0] := by
  unfold l0Positions
  simp [ProverAsm.Model.Merkle.CutTree.groupPositions, ProverAsm.Model.Merkle.CutTree.groups,
    ProverAsm.Model.Merkle.dedupAdjacent, cutOf]

/-- What a dispatch reads, region by region. -/
theorem reads_in {q : BitVec 64} (h : DispatchReads 0x4000 0x5000 1 0x6000 dm q ∨ WorkerMem σ0 0x5000 1 scW.tbs dm q) :
    InRegions [(0x4000, 640), (0x5000, 24), (0x2000, 20), (0x3000, 12), (0x6000, 8), (0x6200, 8)] q := by
  rcases h with h | h
  · unfold DispatchReads PoolMem at h
    rcases h with ((⟨-, h | h | ⟨i, hi, hw, -⟩⟩) | h | h | h | h)
    all_goals first
      | exact ⟨(0x4000, 640), by decide, h⟩
      | exact ⟨(0x5000, 24), by decide, h⟩
      | exact ⟨(0x2000, 20), by decide, h⟩
      | exact ⟨(0x3000, 12), by decide, h⟩
      | exact ⟨(0x6000, 8), by decide, h⟩
      | exact ⟨(0x6200, 8), by decide, h⟩
      | (obtain rfl : i = 0 := by omega
         exact absurd ((ProverAsm.Witness.Commit.wordOf_at (hold 0 (by decide) 6 (by decide)) 8 4 (by decide)).symm.trans
           hw.2) (by decide))
  · exact ⟨(0x6000, 8), by decide, ProverAsm.Witness.Commit.workerMem_one (by decide) h⟩

/-- The two `tls_index`es' region, `IN_TASK`'s byte and the vtables of `rows`. -/
theorem roL : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
    vtableRegions (dispatchVtables rowsVtables), Mapped dm r.1 r.2 := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain rfl : r = (0x6300, 16) := by revert r; decide
    exact mapped_of (hold 16 (by decide) 2 (by decide)) 16 (by decide)
  · simp only [ProverAsm.Statement.vtableRegions, ProverAsm.Statement.dispatchVtables, List.map_map, List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact mapped_vtW (by simp only [vtW, List.mem_append, hv, or_true, true_or])

theorem mappedPk : Mapped dm aPk codewordBytes := by
  have h : ∀ i (hi : i < groups[22].length), 8 ≤ groups[22][i].2.2.length → Mapped dm groups[22][i].1 8 :=
    fun i hi h => mapped_of (hold 22 (by decide) i hi) 8 h
  have := mapped_two (h 7 (by decide) (by decide)) (h 8 (by decide) (by decide))
  have := mapped_two this (h 9 (by decide) (by decide))
  have := mapped_two this (h 10 (by decide) (by decide))
  have := mapped_two this (h 11 (by decide) (by decide))
  have := mapped_two this (h 12 (by decide) (by decide))
  have := mapped_two this (h 13 (by decide) (by decide))
  have := mapped_two this (h 14 (by decide) (by decide))
  exact mapped_two this (h 15 (by decide) (by decide))

/-- `sharedApart_w` at the frame, with read-only tables: one thread. -/
theorem sharedL (rs ro : List (BitVec 64 × Nat))
    (hst : ∀ r ∈ [Statement.TranscriptTier.stackRegion mL (Srow + 8)],
      r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64))
    (hrs : ∀ r ∈ scW.regions 1 ++ rs, r.2 = 0 ∨ (0x6500 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)) :
    SharedApart σ0 (Srow + 8) 0x4000 0x5000 1 0x6000 scW rs mL ro := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := sharedApart_w (Srow + 8) mL rfl rs hst hrs
  exact ⟨h1, h2, h3, h4, fun h => absurd h (by decide), h6⟩

theorem itL : scW.tbs 0 + addrOf inTaskDtpoffLabel = tbW := by decide

/-- The read-only data of the dispatches and `IN_TASK`'s byte. -/
@[expose] def roR : List (BitVec 64 × Nat) :=
  (tbW, 1) :: (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
    vtableRegions (dispatchVtables rowsVtables))

/-- No byte of `IN_TASK` or of the dispatches' read-only data is written. -/
theorem byteL {q : BitVec 64} (hq : q = tbW ∨ InRegions (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
    vtableRegions (dispatchVtables rowsVtables)) q) :
    (dm.get? q).isSome ∧ ¬σ0.own q ∧ GotApart q 1 ∧ ¬scratchRet mL (Srow + 8) q ∧ ¬InRegions (scW.regions 1) q ∧
      ¬InRange (off rspL 256) 24 q ∧ ¬(DispatchReads 0x4000 0x5000 1 0x6000 dm q ∨ WorkerMem σ0 0x5000 1 scW.tbs dm q) := by
  have hR : InRegions roR q := by
    rcases hq with rfl | ⟨r, hr, hq⟩
    · exact ⟨_, List.mem_cons_self, by unfold InRange; decide⟩
    · exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩
  obtain ⟨r, hr, hin⟩ := id hR
  have hnum : ∀ r ∈ roR, r.1.toNat + r.2 < 2 ^ 64 ∧ (r.1.toNat + r.2 ≤ 0x6500 ∨ 0x6568 ≤ r.1.toNat) := by decide +kernel
  have hn := hnum r hr
  have hb : r.1.toNat ≤ q.toNat ∧ q.toNat < r.1.toNat + r.2 := by
    unfold InRange at hin
    rw [BitVec.toNat_sub] at hin
    have := q.isLt
    omega
  refine ⟨?_, fun h => h, ProverAsm.Witness.Commit.gotApart_at (g := 0x6500) (by decide +kernel) (by omega) (by decide)
    (by omega), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hm : Mapped dm r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact mapped_of (hold 16 (by decide) 3 (by decide)) 1 (by decide)
      · exact roL r hr
    have := hm (q.toNat - r.1.toNat) (by omega)
    rwa [show r.1 + BitVec.ofNat 64 (q.toNat - r.1.toNat) = q by bv_omega] at this
  · exact regionsApart_of roR [(rspOf mL - BitVec.ofNat 64 (Srow + 8), Srow + 8 + 8)] (by decide +kernel) q hR
      ⟨_, List.mem_singleton_self _, h⟩
  · exact regionsApart_of roR _ (by decide +kernel) q hR h
  · exact regionsApart_of roR [(off rspL 256, 24)] (by decide +kernel) q hR ⟨_, List.mem_singleton_self _, h⟩
  · exact regionsApart_of roR _ (by decide +kernel) q hR (reads_in h)

theorem stackOkL : StackOk mL (Srow + 8) :=
  ⟨by decide, by decide, mapped_of (hold 22 (by decide) 0 (by decide)) (Srow + 8 + 8) (by decide)⟩

set_option maxHeartbeats 2000000 in
/-- **All that `SelectedRowsAtL0` asks of the state holds in one state.** -/
theorem l0_handoff [H : Host] (hl : @instLabelsOfHost H = labelsW) : L0RowsHandoff rt Srow σ0 1 0x4000 0x5000 0x6000 scW 16 1 ⟨aEv, aTb, aNodes⟩ stackW [] [0] 8 aGrp mL := by
  have hbuf : CodewordBuf dm aPk = some (aCw, 131072) := by
    unfold CodewordBuf
    rw [wordL 7 (by decide) (a := aPk) rfl rfl (by decide), wordL 14 (by decide) (a := off aPk 56) (by decide) rfl (by decide),
      wordL 15 (by decide) (a := off aPk 64) (by decide) rfl (by decide)]
    rfl
  have h2 : ¬UsizeAt dm aPk 2 := fun h => absurd
    ((wordL 7 (by decide) rfl rfl (by decide)).symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2) (by decide)
  have htab : TablesAt mL (Srow + 8) runLayersTables := tablesAt_of mL rfl (by decide) _ (by decide +kernel)
  unfold L0RowsHandoff
  rw [hl, stackW_len, l0Positions_zero]
  dsimp only
  rw [show frameAt mL 1504 = aPk from rfl, show mL.dmem = dm from rfl, hbuf]
  refine ⟨rfl, by decide, rtPre_at mL rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkL, noWrap_of (by decide),
    poolReady, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, dataAtL,
    ⟨uL 11 (by decide) rfl rfl (by decide), uL 12 (by decide) rfl rfl (by decide), .inl (uL 7 (by decide) rfl rfl (by decide))⟩,
    ⟨fun h => absurd h h2, fun _ => rfl⟩, uL 6 (by decide) rfl rfl (by decide), uL 5 (by decide) rfl rfl (by decide),
    ⟨vecAt_of (uL 2 (by decide) rfl rfl (by decide)) (uL 3 (by decide) rfl rfl (by decide))
      (uL 4 (by decide) rfl rfl (by decide)) (by decide) (by decide) (by decide) (by decide), noWrap_of (by decide), fun i hi => ?_⟩,
    fun h => absurd h h2, ⟨1, uL 2 (by decide) rfl rfl (by decide), by decide⟩, ?_,
    mapped_of (hold 22 (by decide) 1 (by decide)) 24 (by decide), htab,
    ProverAsm.Witness.Commit.vtablesAt_sub vtablesAt_callees fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    rodataSafe_of _ (by decide +kernel) (ProverAsm.Witness.Commit.mapped_regions_append
      (ProverAsm.Witness.Commit.mapped_tables htab) fun r hr => ?_),
    regionsRo_of mL _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    scratchPre _ (by decide +kernel), ?_, ?_, ⟨rodataSafe_of _ (by decide +kernel) ?_, ?_, ?_, ?_, ?_⟩, fun q hq => ?_, ?_,
    fun h => absurd h (by decide), tlsIndexW _ (by decide), tlsIndexW _ (by decide), by unfold ScratchDtpoff; decide,
    mappedPk, by decide, by decide, by unfold StackOffLive Apart; decide⟩
  · obtain rfl : i = 0 := by simpa using hi
    exact uL 29 (by decide) rfl rfl (show 0 < 2 ^ 64 by decide)
  · unfold dataBlocks codewordBlock
    rw [wordL 7 (by decide) (a := aPk) rfl rfl (by decide), wordL 16 (by decide) (a := off aPk 72) rfl rfl (by decide),
      wordL 19 (by decide) (a := off aPk 96) (by decide) rfl (by decide),
      wordL 22 (by decide) (a := off aPk 120) rfl rfl (by decide), wordL 13 (by decide) (a := off aPk 48) rfl rfl (by decide),
      wordL 14 (by decide) (a := off aPk 56) (by decide) rfl (by decide)]
    decide
  · obtain rfl := List.mem_singleton.mp hr
    exact ProverAsm.Witness.Commit.mapped_of (hold 16 (by decide) 1 (by decide)) 8 (by decide)
  · exact ⟨by unfold OffStack NoWrap Apart; decide, regionsApart_of _ _ (by decide +kernel)⟩
  · exact sharedL _ _ (by decide +kernel) (by decide +kernel)
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact roL r (List.mem_append_right _ hr)
    · obtain rfl := List.mem_singleton.mp hr
      exact roL _ (List.mem_append_left _ List.mem_cons_self)
  · exact fun p hp hs => regionsApart_of (scW.regions 1) [(rspOf mL - BitVec.ofNat 64 (Srow + 8), Srow + 8 + 8)]
      (by decide +kernel) p hp ⟨_, List.mem_singleton_self _, hs⟩
  · exact mapped_of (hold 16 (by decide) 2 (by decide)) 16 (by decide)
  · have ht := hold 16 (by decide) 2 (by decide)
    exact ⟨ProverAsm.Witness.Commit.mapped_at ht 8 8 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at ht 8 8 (by decide)).trans (by decide)⟩
  · rw [itL]
    have hi := hold 16 (by decide) 3 (by decide)
    exact ⟨ProverAsm.Witness.Commit.mapped_at hi 0 1 (by decide),
      (ProverAsm.Witness.Commit.wordOf_at hi 0 1 (by decide)).trans (by decide)⟩
  · exact byteL (by rwa [itL] at hq)
  · rw [itL]
    exact fun h => regionsApart_of _ [(tbW, 1)] (by decide +kernel) _ h ⟨_, List.mem_singleton_self _, by unfold InRange; decide⟩

end

#guard_axioms l0_handoff

end ProverAsm.Witness.WhirPre
