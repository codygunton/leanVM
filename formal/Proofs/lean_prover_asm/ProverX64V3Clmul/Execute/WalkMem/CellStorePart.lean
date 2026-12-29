module

public import ProverX64V3Clmul.Execute.Word
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverAsm.Model.Segments.SizesBy

/-!
# Part of `CellStore` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.CellStore`:
`setCell`, `setCell`, `memLinkPools_mem`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange inRange_of_off not_both_off wAgree0 wAgreeLit)

open ProverX64V3Clmul.Hints

open ProverAsm.Model.Execute (Mem Cell)

open ProverAsm.Model.Hints (GPow)

public section

section

variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- **One cell stored**: memory changed only in cell `c`'s 32 bytes, which hold `y`, holds the `Mem`
with cell `c` `y`. -/
theorem MemFullAt.setCell (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c : Nat} (hc : c < pageCells * x.pages)
    (hag : ∀ p, ¬ InRange (cellAddr h.pg c) 32 p → d'.get? p = d.get? p)
    {y : Cell} (hy : CellAt d' (cellAddr h.pg c) y) :
    MemFullAt d' ma h (x.setCell c y) := by
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  have hnwM : NoWrap ma memBytes := hD.1 _ List.mem_cons_self
  have hcnt : WordAt d' (ma + 760#64) 4 x.counts := wAgree0 H.mem.counts (AgreeAt.of_inRange
    fun p hp ↦ hag p fun hc' ↦ not_inRange_of_apart' (hnwP c hc) hnwM
      (pages_apart hD (page_mem hc) List.mem_cons_self) (cell_in_page (hnwP c hc) hc')
      (inRange_of_off (o := 760) (k := 4) hnwM (by decide) hp)) le_rfl
  refine H.agree_cells hD hE hEp (fun p _ hp _ ↦ hag p fun hc' ↦ hp
    ⟨_, page_mem hc, cell_in_page (hnwP c hc) hc'⟩) (fun k hk' ↦ ?_) (fun k hk ↦ ?_) hcnt
  rotate_left
  · have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte]
    exact H.fresh k hk
  by_cases hkc : k = c
  · subst hkc; simpa [ProverAsm.Model.Execute.Mem.setCell] using hy
  · simp only [hkc, ↓reduceIte]
    refine SegWalk.CellAt.agree (H.mem.pages.cell k hk') (AgreeAt.of_inRange fun p hp ↦
      hag p fun hpc ↦ ?_)
    -- Two cells' bytes: on two pages, the pages are apart; on one, their offsets are.
    by_cases hpg : k / pageCells = c / pageCells
    · have hnw := hnwP c hc
      unfold cellAddr at hp hpc
      rw [hpg] at hp
      refine not_both_off (o := cellBytes * (k % pageCells)) (k := 32)
        (o' := cellBytes * (c % pageCells)) (k' := 32) hnw ?_ ?_ ?_ hp hpc
      · unfold cellBytes pageBytes cellBytes pageCells
        have := Nat.mod_lt k (show 0 < 65536 by decide); omega
      · unfold cellBytes pageBytes cellBytes pageCells
        have := Nat.mod_lt c (show 0 < 65536 by decide); omega
      · have hm : k % pageCells ≠ c % pageCells := fun e ↦ hkc (by
          rw [← Nat.div_add_mod k pageCells, ← Nat.div_add_mod c pageCells, hpg, e])
        unfold cellBytes; omega
    · have hap : Apart (h.pg (k / pageCells)) pageBytes (h.pg (c / pageCells)) pageBytes := by
        have hP := (List.pairwise_append.mp ((h.blocks_perm x).pairwise
          (List.pairwise_cons.mp hD.2).2 fun hab ↦ apart_symm hab)).1
        unfold pageRegs at hP
        rw [List.pairwise_map] at hP
        have hk1 : k / pageCells < x.pages := by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk'
        have hc1 : c / pageCells < x.pages := by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hc
        have hget := List.pairwise_iff_getElem.mp hP
        rcases Nat.lt_or_gt_of_ne hpg with hlt | hlt
        · have := hget _ _ (by simpa using hk1) (by simpa using hc1) hlt
          simpa only [List.getElem_range] using this
        · have := hget _ _ (by simpa using hc1) (by simpa using hk1) hlt
          exact apart_symm (by simpa only [List.getElem_range] using this)
      exact not_inRange_of_apart' (hnwP k hk') (hnwP c hc) hap (cell_in_page (hnwP k hk') hp)
        (cell_in_page (hnwP c hc) hpc)

end

section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}
  {tb : Option GPowHdr}

/-- **The `Mem` held after one cell's store**: memory kept mapped, changed only in cell `c`'s 32
bytes, which hold `y`. -/
theorem MemHeld.setCell (H : MemHeld σ d ma hm x tb)
    {c : Nat} (hc : c < pageCells * x.pages) (hk : Kept d d')
    (hag : ∀ p, ¬ InRange (cellAddr hm.pg c) 32 p → d'.get? p = d.get? p) {y : Cell}
    (hy : CellAt d' (cellAddr hm.pg c) y) : MemHeld σ d' ma hm (x.setCell c y) tb := by
  -- The cell's page, a block of the `Mem`.
  have hq : (hm.pg (c / pageCells), pageBytes) ∈ hm.blocks x :=
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem hc))
  have hq' : (hm.pg (c / pageCells), pageBytes) ∈ memRegions ma hm x := List.mem_cons_of_mem _ hq
  have hnwq : NoWrap (hm.pg (c / pageCells)) pageBytes := H.disj.1 _ hq'
  -- A range apart from the page holds no byte of the cell.
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      Apart a n (hm.pg (c / pageCells)) pageBytes → ∀ p, InRange a n p → d'.get? p = d.get? p :=
    fun hnw hap p hp ↦ hag p fun hpc ↦ not_inRange_of_apart' hnw hnwq hap hp (cell_in_page hnwq hpc)
  have hnwM : NoWrap ma memBytes := H.disj.1 _ List.mem_cons_self
  have hapM : Apart ma memBytes (hm.pg (c / pageCells)) pageBytes :=
    (List.pairwise_cons.mp H.disj.2).1 _ hq
  have hagM : AgreeAt d d' ma memBytes := SegWalk.AgreeAt.of_inRange (off hnwM hapM)
  have hDj : Disjoint ((ma, memBytes) :: hm.blocks x) := H.disj
  have hEmpty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ GotApart hm.ctrl 16 ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hEp : hm.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages,
      Apart hm.ctrl 16 q.1 q.2 := fun h0 q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hEmpty h0).2.2.2.2 _ List.mem_cons_self
    · exact (hEmpty h0).2.2.2.2 q (List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr
        (List.mem_append_left _ hq)))
  have hT := H.offTable _ hq'
  refine {
    full := H.full.setCell hDj (fun h0 ↦ ⟨(hEmpty h0).1, (hEmpty h0).2.1⟩) hEp hc hag hy
    mapped := fun i hi ↦ hk _ (H.mapped i hi)
    live := fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi),
      (H.live b hb).2.2⟩
    table := Hints.DlogTableAt.of_agree H.table fun p hp ↦ by
      rcases hp with hp | ⟨g, hg, b, hb, hpb⟩
      · exact off H.table.2.1 (ProverX64V3Clmul.KeccakGkr.apart_symm hT.1) p hp
      · have ht := H.table
        rw [hg] at ht
        exact off (ht.2.2.2.2.2.2.2.1 b hb).2.2 (ProverX64V3Clmul.KeccakGkr.apart_symm (hT.2 g hg b hb)) p hpb
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := H.offTable
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := H.liveOff
    empty := ⟨fun ctrl hc' h0 ↦ ?_, H.empty.2⟩ }
  have hc'' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
    SegWalk.wAgreeLit 696 hc' (fun i hi ↦ (hagM i hi).symm) (by decide)
  have h0' : WordAt d (ma + 704#64) 8 0 :=
    SegWalk.wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
  obtain ⟨hw1, hw2⟩ := links_words H.full
  have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
  have hctrl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc'')).symm
  subst hctrl
  obtain ⟨hnw, hby, hno0, hgot, hap⟩ := hEmpty hmask
  exact ⟨hnw, SegWalk.BytesAt.agree hby (SegWalk.AgreeAt.of_inRange (off hnw (hap _ hq'))),
    hno0, hgot, hap⟩

/-- `Mem::link`'s pools are among the walk's read-only data. -/
theorem memLinkPools_mem :
    ∀ r ∈ HashTable.poolRegions memLinkPools, r ∈ roData := by
  intro r hr
  simp only [HashTable.poolRegions, memLinkPools, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, SegWalk.poolBytes, List.length_append, List.length_replicate] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))

end

end

end ProverX64V3Clmul.Execute.WalkMem
