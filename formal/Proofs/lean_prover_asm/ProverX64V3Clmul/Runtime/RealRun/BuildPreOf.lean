module

public import ProverX64V3Clmul.Runtime.RealRun.BuildArgsOf
import ProverAsm.Heavy

/-!
# `buildPreB` gives `BuildPre`

`buildPre_of`: at a stop where all parts of `BuildState.lean` hold, `BuildPre` holds for `Stop.σP`, the pool's ghosts of the stop, any runtime whose invariant holds, and the arguments `buildArgsOf` with
the bytes that they are read from as their inputs (`onFoot`). First the regions: those that the checks compute from the stop's words are those of the statement (`reads_eq` to `powers_eq`).
This module is not in the program `realrun`: its imports are proofs.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open ProverAsm.Statement.Commit (off UsizeAt VecAt KsAt)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart OffStack FragmentFrame frameAt)
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Bus.LayoutDrop (coordBlocks coordsBlocks blocksBlocks blocksVecBlocks layoutBlocks)
open ProverAsm.Model.Layout (Block LayoutRs)

public section

variable {s : Stop}

/-! ## The regions -/

theorem ptr_eq (hf : fits s.dataRegions = true) (a : BitVec 64) : BitVec.ofNat 64 (wordOf s.data.dmem (off a 8) 8) = vecPtr s a := congrArg (BitVec.ofNat 64) (wordOf_data hf _ 8)

theorem owned_eq (hf : fits s.dataRegions = true) (a : BitVec 64) (n : Nat) : ownedBlock s.data.dmem a n = ownedOf s a n := by
  unfold ownedBlock ownedOf
  rw [ptr_eq hf, wordOf_data hf]
  rfl

theorem rowsBlocks_eq (hf : fits s.dataRegions = true) (a : BitVec 64) (n : Nat) : rowsBlocks s.data.dmem a n = rowsBlocksOf s a n := by
  unfold rowsBlocks rowsBlocksOf
  rw [ptr_eq hf, wordOf_data hf]
  simp only [owned_eq hf]
  rfl

theorem trace_eq (hf : fits s.dataRegions = true) (a : BitVec 64) : traceBlocks s.data.dmem a = traceBlocksOf s a := by
  simp only [traceBlocks, traceBlocksOf, owned_eq hf, rowsBlocks_eq hf]

theorem reads_eq (hf : fits s.dataRegions = true) : buildReads proveBuildLoc s.data = buildReadsOf s := by
  unfold buildReads buildReadsOf
  rw [execPtr_eq hf, ptr_eq hf, wordOf_data hf]
  rfl

theorem taken_eq {L : LayoutRs} {I : BitVec 64 → Prop} : (buildArgsOf s L I).taken = takenOf s := by
  have hz : (memOf s s.execPtr).pages.size = usizeOf s (off s.execPtr 16) := Array.size_ofFn
  show (List.range (memOf s s.execPtr).pages.size).map _ ++ _ ++ _ ++ _ = _
  rw [hz]
  rfl

theorem vecBuf_eq (hf : fits s.dataRegions = true) (a : BitVec 64) (n : Nat) : ProverAsm.Contract.Bus.LayoutDrop.vecBuf s.data.dmem n a = ownedOf s a n := by
  rw [← owned_eq hf]
  unfold ProverAsm.Contract.Bus.LayoutDrop.vecBuf ownedBlock ProverAsm.Contract.Bus.LayoutDrop.bufOf ProverAsm.Model.End.fieldOf
  rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a]

theorem bufOf_ptr (hf : fits s.dataRegions = true) (a : BitVec 64) : ProverAsm.Contract.Bus.LayoutDrop.bufOf s.data.dmem a = vecPtr s a := ptr_eq hf a

mutual

theorem coordBlocks_eq (hf : fits s.dataRegions = true) : ∀ (a : BitVec 64) (c : ProverAsm.Model.Layout.Coord), coordBlocks s.data.dmem a c = coordBlocksOf s a c
  | a, .sum cs => by rw [coordBlocks, coordBlocksOf, bufOf_ptr hf, vecBuf_eq hf, coordsBlocks_eq hf _ cs]
  | _, .const _ | _, .col _ | _, .scaled _ _ | _, .prod _ _ _ | _, .index | _, .pub _ => by simp only [coordBlocks, coordBlocksOf]

theorem coordsBlocks_eq (hf : fits s.dataRegions = true) : ∀ (p : BitVec 64) (cs : List ProverAsm.Model.Layout.Coord), coordsBlocks s.data.dmem p cs = coordsBlocksOf s p cs
  | _, [] => by simp only [coordsBlocks, coordsBlocksOf]
  | p, c :: cs => by rw [coordsBlocks, coordsBlocksOf, coordBlocks_eq hf p c, coordsBlocks_eq hf _ cs]

end

theorem blocksBlocks_eq (hf : fits s.dataRegions = true) : ∀ (p : BitVec 64) (bs : List Block), blocksBlocks s.data.dmem p bs = blocksBlocksOf s p bs
  | _, [] => rfl
  | p, b :: bs => by
    rw [blocksBlocks, blocksBlocksOf, ProverAsm.Contract.Bus.LayoutDrop.coordsVecBlocks, bufOf_ptr hf, vecBuf_eq hf, coordsBlocks_eq hf, blocksBlocks_eq hf _ bs]

theorem lay_eq (hf : fits s.dataRegions = true) (a : BitVec 64) (L : LayoutRs) : layoutBlocks L s.data.dmem a = layoutBlocksOf s a L := by
  simp only [layoutBlocks, layoutBlocksOf, blocksVecBlocks, blocksVecOf, bufOf_ptr hf, vecBuf_eq hf, blocksBlocks_eq hf]

theorem powers_eq [Kraken.Labels] (hf : fits s.dataRegions = true) : gPowBlocks s.data.dmem = gPowBlocksOf s := by
  simp only [gPowBlocks, gPowBlocksOf, wordOf_data hf, vecPtr, usizeOf, ← off_off]

/-! ## The larger parts -/

section
variable [Kraken.Labels] {R : Rec}

theorem vtableSlot_of {vt f : Label} {o : Nat} (h : vtableSlotB s vt o f = true) : VtableSlotAt s.data.dmem (addrOf vt) o (Kraken.label! f) := by
  rw [vtableSlotB, Bool.and_eq_true] at h
  exact ⟨wordAt_of h.1, noWrap_of h.2⟩

theorem tableVtables_of (h : tableVtablesB s = true) : TableVtablesAt s.data.dmem := fun v hv ↦ by
  have := List.all_eq_true.mp h v hv
  simp only [Bool.and_eq_true] at this
  exact ⟨vtableSlot_of this.1.1, vtableSlot_of this.1.2, vtableSlot_of this.2⟩

omit [Kraken.Labels] in
theorem powers_of {h : K} : ∀ {n : Nat} {x : K} {a : BitVec 64}, powersB s h n x a = true → BytesAt s.data.dmem a (((List.range n).map fun i ↦ x * h ^ i).flatMap K.toBytes)
  | 0, _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | n + 1, x, a, hb => by
    rw [powersB, Bool.and_eq_true] at hb
    have e : ((List.range (n + 1)).map fun i ↦ x * h ^ i) = x :: (List.range n).map fun i ↦ x * h * h ^ i := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, mul_one]
      exact congrArg _ (List.map_congr_left fun i _ ↦ by rw [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', mul_assoc])
    rw [e, List.flatMap_cons]
    exact bytesAt_app (n := 8) (bytes_of hb.1) (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]) (powers_of hb.2)

omit [Kraken.Labels] in
/-- The powers' table at 339 of `prove_execution`. -/
theorem gPowers_of {p : BitVec 64} {n : Nat} (hn : noWrapB p (8 * n) = true) (h : powersB s g n 1 p = true) :
    KsAt s.data.dmem p (ProverAsm.Model.Witness.Columns.gPowers n).toList := by
  have e : (ProverAsm.Model.Witness.Columns.gPowers n).toList = (List.range n).map fun i ↦ 1 * g ^ i := by
    refine List.ext_getElem (by simp [ProverAsm.Model.Witness.Columns.gPowers]) fun i h1 h2 ↦ ?_
    simp [ProverAsm.Model.Witness.Columns.gPowers]
  rw [e]
  exact ⟨by rw [List.length_map, List.length_range]; exact noWrap_of hn, powers_of h⟩

theorem gPowTables_of (h : gPowTablesB R s = true) : GPowTablesAt (s.σP R) s.data.dmem ∧ TablesBuilt s.data.dmem := by
  simp only [gPowTablesB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hf := fits_of_mapped h2
  refine ⟨⟨offOwn_add h1, mappedAt_of h2, noWrap_of h3, h4, .inr ⟨wordAt_of h5, fun k hk ↦ ?_⟩⟩, (wordAt_of h5).2⟩
  have := List.all_eq_true.mp h6 k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
  obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := this
  have b1 := mappedAt_of b1
  have e (x : Nat) : off (addrOf gPowTablesLabel) (24 * k + x) = off (off (addrOf gPowTablesLabel) (24 * k)) x := (off_off _ _ _).symm
  refine ⟨_, _, usizeAt_val hf (mapped_pre b1 (by decide)), ?_, ?_, b3, b4, ?_⟩
  · rw [e]; exact ptrAt_val hf (mapped_sub b1 (by decide))
  · rw [e, ← b2]; exact usizeAt_val hf (mapped_sub b1 (by decide))
  · refine ⟨by rw [List.length_map, List.length_range]; exact noWrap_of b5, ?_⟩
    have := powers_of b6
    simp only [one_mul, ← pow_mul] at this
    exact this

omit [Kraken.Labels] in
theorem inRange_off {b : BitVec 64} {n i : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

theorem fragmentFrame_of {S size : Nat} {rs ro : List (BitVec 64 × Nat)} (h : fragmentFrameB R s S size rs ro = true) :
    FragmentFrame (s.σP R) s.pool s.workers s.workerIdCell s.threadCount s.scratches S size rs s.data ro := by
  simp only [fragmentFrameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hf := fits_of_mapped h3
  refine ⟨h1, noWrap_of h2, mappedAt_of h3, fun i hi ↦ ⟨offOwn_add h4 i hi, fun hx ↦ ?_⟩, sharedApart_of hf h6, gotApart_of h7, fun p hp hx ↦ offStack_of h8 p hx hp, fun b hb ↦ ?_⟩
  · exact regionsApart_of h5 _ ⟨_, List.mem_singleton_self _, inRange_off hi⟩ hx
  · exact apart_of (List.all_eq_true.mp h9 b hb)

theorem poolLate_in (hf : fits s.dataRegions = true) {q : BitVec 64} (h : PoolLate (s.σP R) s.pool s.workers s.threadCount s.scratches.tbs s.data.dmem q) :
    InRegions (poolLateRanges R s) q := by
  rw [poolLateRanges, inRegions_append]
  rcases h with h | ⟨hT, h⟩
  · exact .inl (poolMem_in hf h)
  · rw [ite_eq_left hT]; exact .inr (lateMem_in h)

theorem fillPlaced_of (h : regionsApartB fillRodata [powTablesRange] = true) : FillRodataPlaced := fun r hr ↦ by
  refine ⟨?_, fun i hi hx ↦ regionsApart_of h _ ⟨r, hr, inRange_off hi⟩ ⟨_, List.mem_singleton_self _, hx⟩⟩
  rw [regionsApartB, Bool.and_eq_true] at h
  exact noWrap_of (List.all_eq_true.mp h.1 r (List.mem_append_left _ hr))

/-! ## The precondition -/

/-- **`buildPreB` gives `BuildPre`**, for a runtime whose invariant holds. -/
theorem buildPre_of {S : Nat} {L : LayoutRs} {rt : Runtime} (h : buildPreB R s S L = true) (hinv : rt.Inv (s.σP R) s.data.dmem) :
    BuildPre rt S (s.σP R) s.threadCount s.pool s.workers s.workerIdCell (s.tbs 0) s.scratches proveBuildLoc (onFoot (buildArgsOf s L fun _ ↦ False) s.data) s.data := by
  simp only [buildPreB, buildParts, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, ⟨a7, a8⟩, a9, b1, b2, b3, b4, ⟨c1, c1'⟩, ⟨c2, c2'⟩, c3, c4, c5, c6, c7, d1, d2, d3, d4, d5, d6, ⟨d7, d8⟩, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5, e6, e7, e8, e9, f1, f2, f3, f4,
    f5, f6, f7, f8, f9, g1, g2, g3, g4, ⟨g5, g6⟩, g7, hf, g9⟩ := h
  have hrt := rtPreP_of a4 hinv
  have hR := reads_eq hf
  have hT : (onFoot (buildArgsOf s L fun _ ↦ False) s.data).taken = takenOf s := taken_eq
  have hX : traceBlocks s.data.dmem (off (proveBuildLoc.exec s.data) 56) = traceBlocksOf s (off s.execPtr 56) := by rw [execPtr_eq hf, trace_eq hf]
  have hY : layoutBlocks L s.data.dmem (proveBuildLoc.layout s.data) = layoutBlocksOf s s.layoutPtr L := lay_eq hf _ _
  have hG := powers_eq hf
  have hlive : ∀ b ∈ takenOf s ++ traceBlocksOf s (off s.execPtr 56), b ∈ (s.σP R).live := fun b hb ↦ List.contains_iff_mem.mp (List.all_eq_true.mp d1 b hb)
  have hat := at_of (I := fun _ ↦ False) b1 b2 b3 b4
  have hst : (buildArgsOf s L fun _ ↦ False).AtStart proveBuildLoc s.data s.data.dmem := hat.atStart hrt.2.2.1 fun b hb ↦ hlive b (List.mem_append_left _ (by rwa [taken_eq] at hb))
  have foot {p : BitVec 64} (hp : argFoot (buildArgsOf s L fun _ ↦ False) s.data p) : InRange s.layoutPtr 208 p ∨ InRegions (buildAreas s L).foot p := by
    unfold argFoot argRegions at hp
    rw [hR, hX, taken_eq] at hp
    rcases hp with hp | hp | hp
    · exact .inr (inRegions_append.mpr (.inl hp))
    · exact .inl hp
    · have hp : InRegions (layoutBlocks L s.data.dmem (proveBuildLoc.layout s.data)) p := hp
      rw [hY] at hp
      exact .inr (inRegions_append.mpr (.inr hp))
  have foot' {p : BitVec 64} (hp : argFoot (buildArgsOf s L fun _ ↦ False) s.data p) : InRegions ((s.layoutPtr, 208) :: (buildAreas s L).foot) p := inRegions_cons.mpr (foot hp)
  have layFrame : ∀ p, InRegions (layoutBlocksOf s s.layoutPtr L) p → ¬ InRange (rspOf s.data) 2888 p := fun p hp hx ↦
    regionsApart_of c3 p (inRegions_append.mpr (.inr hp)) ⟨_, List.mem_singleton_self _, hx⟩
  have hpb : ProverAsm.Contract.Layout.vecBlock s.data.dmem (off (proveBuildLoc.layout s.data) 72) 24 = (vecPtr s (off s.layoutPtr 72), 24 * usizeOf s (off s.layoutPtr 72)) := by
    unfold ProverAsm.Contract.Layout.vecBlock
    rw [ptr_eq hf, wordOf_data hf]
    rfl
  have hpb' := List.contains_iff_mem.mp g5
  have hlay := fun b hb ↦ Bool.and_eq_true_iff.mp (List.all_eq_true.mp g6 b hb)
  have hlanes := lanesNone_of f1
  obtain ⟨t1, t2⟩ := gPowTables_of e5
  have late : ∀ b ∈ gPowBlocksOf s ++ traceBlocksOf s (off s.execPtr 56), ∀ q, InRange b.1 b.2 q → ¬ PoolLate (s.σP R) s.pool s.workers s.threadCount s.scratches.tbs s.data.dmem q :=
    fun b hb q hq hx ↦ regionsApart_of g4 q ⟨b, hb, hq⟩ (poolLate_in hf hx)
  have hin : ∀ p, argFoot (buildArgsOf s L fun _ ↦ False) s.data p → ¬ (s.σP R).own p ∧ ¬ scratchRet s.data S p ∧ (InRange (rspOf s.data) 2888 p → InRange (proveBuildLoc.layout s.data) 208 p) ∧
      ¬ PoolLate (s.σP R) s.pool s.workers s.threadCount s.scratches.tbs s.data.dmem p ∧ ¬ InRegions (s.scratches.regions s.threadCount) p ∧ GotApart p 1 ∧
      ¬ InRegions (buildAreas s L).ro p ∧ ¬ InRange (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 p := fun p hp ↦ by
    refine ⟨?_, ?_, fun hx ↦ ?_, fun hx ↦ regionsApart_of c4 p (foot' hp) (poolLate_in hf hx), regionsApart_of c5 p (foot' hp), gotApart_byte (regionsApart_of c6) (foot' hp),
      fun hx ↦ regionsApart_of c7 p (foot' hp) (inRegions_append.mpr (.inl hx)), fun hx ↦ regionsApart_of c7 p (foot' hp) (inRegions_append.mpr (.inr ⟨_, List.mem_singleton_self _, hx⟩))⟩
    · exact (foot hp).elim (offOwn_of c1') (offOwn_all c1)
    · exact (foot hp).elim (fun hp ↦ offStack_of c2' p ⟨_, List.mem_singleton_self _, hp⟩) (offStack_of c2 p)
    · exact (foot hp).elim id fun hp ↦ absurd ⟨_, List.mem_singleton_self _, hx⟩ (regionsApart_of c3 p hp)
  have hoff : LayoutOff proveBuildLoc (onFoot (buildArgsOf s L fun _ ↦ False) s.data) s.data := fun d w hd hw ↦ by
    refine ProverAsm.Contract.Bus.Callees.layoutAt_move (layoutAt_of b4) (fun i hi ↦ hw i hi) fun q hq ↦ ?_
    have hq' : InRegions (layoutBlocksOf s s.layoutPtr L) q := by rw [← hY]; exact hq
    refine hd q (.inr (.inr hq)) ?_ (layFrame q hq') ?_
    · obtain ⟨b, hb, hx⟩ := hq'
      exact isSome_of_mapped (mappedAt_of (hlay b hb).1) hx
    · rw [hT]; exact regionsApart_of g7 q hq'
  have hlive' : proveBuildLoc.liveIn s.data := by
    show wordOf s.data.dmem (off (s.reg .rsp) 112) 8 = wordOf s.data.dmem (off (s.reg .r12) 16) 8
    rw [wordOf_data hf, wordOf_data hf]; exact a6
  have hplace : ∀ p, InRange (vecPtr s (off s.layoutPtr 72)) (24 * usizeOf s (off s.layoutPtr 72)) p → argFoot (buildArgsOf s L fun _ ↦ False) s.data p ∧ ¬ InRange (rspOf s.data) 2888 p :=
    fun p hp ↦ ⟨.inr (.inr (by
      show InRegions (layoutBlocks L s.data.dmem (proveBuildLoc.layout s.data)) p
      rw [hY]; exact ⟨_, hpb', hp⟩)), layFrame p ⟨_, hpb', hp⟩⟩
  have hrs := regionsApart_of d3
  have hrw := regionsRo_of d2
  have hpt := regionsApart_of e7
  have hpw := regionsApart_of f3
  have hsc := scratchPre_of d4
  have hpf := panicFree_of e8
  have hro := rodataSafe_of e9
  have hff := fragmentFrame_of a3
  unfold BuildPre
  dsimp only
  rw [hR, hT, hX, hG, hpb]
  refine ⟨df_of a1, a2, ?_, hrt, poolReady_of a5, hlive', mappedAt_of a7, wordAt_of a8, wordAt_of a9, ?_, ?_, ?_, hlive, ?_, ?_, ?_, ?_, rcAt_of d6, wordAt_of d7, d8, vtablesAt_of e1,
    tableVtables_of e2, vtablesAt_of e3, vtableSlot_of e4, t1, offStackRange_of e6, ?_, ?_, ?_, hlanes.1, hlanes.2.1, fun b hb ↦ offStackRange_of (List.all_eq_true.mp f2 b hb), ?_, gotApart_of f4,
    shiftsFit_of f5, tableVars_of f6, carveOk_of f7, windowFits_of f8, countsBelow_of f9, bytecodeBelow_of g1, fillPlaced_of g2, rowsFit_of g3, fun b hb ↦ late b (List.mem_append_left _ hb),
    fun b hb ↦ late b (List.mem_append_right _ hb), mappedAt_of (hlay _ hpb').1, noWrap_of (hlay _ hpb').2, hplace, hlanes.2.2, t2, hoff, hole_of hf g9⟩
  · exact hff
  · exact (at_foot hst _ fun _ _ ↦ rfl).toAt hat.lanesHeld
  · exact fun d hd ↦ (at_foot hst d hd).toAt hat.lanesHeld
  · exact hin
  · exact hrw
  · exact hrs
  · exact hsc
  · exact tablesAt_of d5
  · exact hpt
  · exact hpf
  · exact hro
  · exact hpw

#guard_axioms buildPre_of

end

end

end ProverX64V3Clmul.Runtime.RealRun
