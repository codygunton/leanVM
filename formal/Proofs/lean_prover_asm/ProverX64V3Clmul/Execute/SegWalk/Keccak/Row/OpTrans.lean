module

public import ProverX64V3Clmul.Execute.SegWalk.OpTrans

/-!
# A run on the rows, then a run on some of them: one run

`KECCAK`'s row piece starts after `keccak_steps`' push: the handler's `OpStep` to the row's entry
has the rows' blocks and `keccak_steps`' (`rb2 ++ X`), and the row's own `OpStep` (`RowKit`'s
`Push.finishL`) runs on the rows' blocks `rb2` alone. `OpStep.trans_rows` composes the two: the
blocks `X` the second run does not touch stay live and are carried over (`rb2' ++ X`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ2 : RtState} {sa : BitVec 64}
  {h h1 h2 : SegHdrs} {s s1 s2 : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb tb1 tb2 : Option GPowHdr} {W1 W2 : BitVec 64 → Prop}
  {rb rb2 rb2' X : List Region} {m m1 m2 : MachineData}

/-- A byte of a run's rows' blocks `rb2 ⊆ rb1`: the runtime's, unmapped, or the old tables' or
rows' blocks at the start. -/
theorem OpStep.rows_src (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 (rb2 ++ X) m m1)
    {p : BitVec 64} (hp : InRegions rb2 p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) := by
  obtain ⟨c, hc, hin⟩ := hp
  rcases hs.handed c (List.mem_append_right _ (List.mem_append_left _ hc)) with hc' | hd
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact .inr (.inr (.inl ⟨c, hc', hin⟩))
    · exact .inr (.inr (.inr ⟨c, hc', hin⟩))
  · exact (handed_byte hd hin).1

/-- **A block handed by the second run** was handed from the first run's start. -/
theorem handed_earlier_rows {b : BitVec 64} {k : Nat}
    (hd : Handed S σ1 σ2 (fun p ↦ InRegions h1.blocks p ∨ InRegions rb2 p) m1 m2 b k)
    (hs1 : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 (rb2 ++ X) m m1)
    (hrsp : rspOf m1 = rspOf m) :
    Handed S σ σ2 (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m2 b k := by
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  refine ⟨?_, hno, fun hs ↦ hsr (by unfold scratchRet at hs ⊢; rw [hrsp]; exact hs)⟩
  rcases hsrc with h' | h' | h' | h'
  · exact hs1.own h'
  · exact src_of_none hs1.frame.1 h'
  · exact hs1.blocks_src h'
  · exact hs1.rows_src h'

/-- **A block live at the start**, none of the old tables' or rows', positive: none of the run's
rows' blocks `rb2 ⊆ rb1`. -/
theorem OpStep.not_new_rows
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 (rb2 ++ X) m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    (hrb : ∀ c ∈ rb, c ∈ σ.live)
    {b : Region} (hbl : b ∈ σ.live) (hbh : b ∉ h.blocks) (hbr : b ∉ rb) (hpos : 0 < b.2)
    (hb2 : b ∈ rb2) : False := by
  rcases hs.handed b (List.mem_append_right _ (List.mem_append_left _ hb2)) with h' | hd
  · rcases List.mem_append.1 h' with h' | h'
    · exact hbh h'
    · exact hbr h'
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  have other : ∀ c ∈ σ.live, b ≠ c → ¬ InRange c.1 c.2 b.1 := fun c hc hne hin ↦
    not_inRange_of_apart' (hl.2.2 b hbl).2.1 (hl.2.2 c hc).2.1
      (apart_of_pairwise hl.2.1 hbl hc hne) h0 hin
  rcases (handed_byte hd h0).1 with ho | hu | ⟨c, hc, hin⟩ | ⟨c, hc, hin⟩
  · exact hl.1 b hbl 0 hpos (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hl.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · exact other c (hb c hc).1 (fun e ↦ hbh (e ▸ hc)) hin
  · exact other c (hrb c hc) (fun e ↦ hbr (e ▸ hc)) hin

/-- **A run on the rows and `X`, then a run on the rows alone, are one run**: the second run from
the first's end `m1` (RSP as at `m`) on the rows' blocks `rb2` (positive) to `rb2'`; the blocks `X`
live after the first run, none of its tables' nor of `rb2`, apart from the second run's new
tables' and `TABLE`'s blocks; the second run's rows apart from the first run's new `TABLE`
blocks. -/
theorem OpStep.trans_rows (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    (hs1 : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 (rb2 ++ X) m m1)
    (hs2 : OpStep rt S σ1 sa h1 s1 pg pgt ga n gh tb1 W2 rb2 σ2 h2 s2 tb2 rb2' m1 m2)
    (hown : s1.seg.own = s.seg.own) (hrsp : rspOf m1 = rspOf m)
    (hrb : ∀ c ∈ rb, c ∈ σ.live) (hrb2 : ∀ c ∈ rb2, 0 < c.2)
    (hX : ∀ c ∈ X, c ∈ σ1.live ∧ c ∉ h1.blocks ∧ c ∉ rb2)
    (hap : ∀ c ∈ X, ∀ r ∈ h2.blocks ++ tableNew tb1 tb2, Apart c.1 c.2 r.1 r.2)
    (hap2 : ∀ c ∈ rb2', ∀ r ∈ tableNew tb tb1, Apart c.1 c.2 r.1 r.2) :
    OpStep rt S σ sa h s pg pgt ga n gh tb (fun p ↦ W1 p ∨ W2 p) rb σ2 h2 s2 tb2 (rb2' ++ X)
      m m2 := by
  have hts := tableStep_trans hs1.table hs2.table
  have hla2 : LiveApart σ2 m2.dmem := hs2.frame.2.2.1
  have src1 : ∀ p, InRegions h1.blocks p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) :=
    fun p hp ↦ hs1.blocks_src hp
  have src2 : ∀ p, InRegions rb2 p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) :=
    fun p hp ↦ hs1.rows_src hp
  have hseg1 : ∀ p, SegW sa h1 s1.seg pg n p → SegW sa h s.seg pg n p ∨ InRegions rb p ∨
      σ.own p ∨ (m.dmem.get? p).isNone := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact .inl (.inl hp)
    · rcases src1 p hp with h' | h' | h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
      · exact .inl (segW_of_blocks h')
      · exact .inr (.inl h')
    · exact .inl (.inr (.inr (by unfold OwnCells segOwn at hp ⊢; rw [← hown]; exact hp)))
  have XLive : ∀ c ∈ X, c ∈ σ2.live := fun c hc ↦
    (hs2.live c).2 (.inl ⟨(hX c hc).1, fun h' ↦ (List.mem_append.1 h').elim (hX c hc).2.1
      (hX c hc).2.2⟩)
  have hbL : ∀ b ∈ rb2', b ∈ σ2.live := fun b h ↦ (hs2.live b).2 (.inr (List.mem_append_left _ (List.mem_append_right _ h)))
  refine ⟨?_, hs2.held, hs2.g.trans hs1.g, hts, fun b ↦ ?_, fun b hb2 ↦ ?_, fun b hbt ↦ ?_,
    fun c hc ↦ hs1.empty c (hs2.empty c hc), fun b hb' r hr ↦ ?_, hs1.hole.trans hs2.hole⟩
  · -- the frame: the first run's, then the second's
    refine Frame.mono_src (ProverX64V3Clmul.KeccakGkr.Frame.trans hs1.frame hs2.frame)
      (fun p hp ↦ ?_) fun p hp ↦ ?_
    · rcases hp with (hp | hp | hp | hp) | (hp | hp | hp | hp)
      · exact .inl (.inl hp)
      · exact .inl (.inr (.inl (tableMem_mono hs2.table hp)))
      · exact .inl (.inr (.inr (.inl (.inl hp))))
      · exact .inl (.inr (.inr (.inr hp)))
      · rcases hseg1 p hp with h' | h' | h' | h'
        · exact .inl (.inl h')
        · exact .inl (.inr (.inr (.inr h')))
        · exact .inr (.inl h')
        · exact .inr (.inr h')
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr (.inl (.inr hp))))
      · rcases src2 p hp with h' | h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl (.inl (segW_of_blocks h'))
        · exact .inl (.inr (.inr (.inr h')))
    · rcases hp with hp | hp | hp
      · exact .inl hp
      · rcases src1 p hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl h'
      · rcases src2 p hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl h'
  · -- the live blocks
    rw [hs2.live b, hs1.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | (hb1 | hbr2 | hbx) | hbt), hb1'⟩ | (hb2 | hbr2') | hbt)
      · exact .inl ⟨hbl, hbh⟩
      · exact absurd (.inl hb1) hb1'
      · exact absurd (.inr hbr2) hb1'
      · exact .inr (.inl (.inr (.inr hbx)))
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inl hbt)))
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inl (.inr (.inl hbr2')))
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inr hbt)))
    · rintro (⟨hbl, hbh⟩ | (hb2 | hbr2' | hbx) | hbt)
      · have hpos : b ∈ h1.blocks ∨ b ∈ rb2 → 0 < b.2 := fun h' ↦
          h'.elim (hs1.held.pos b) (hrb2 b)
        by_cases hb1 : b ∈ h1.blocks
        · exact (hs1.not_new hl hb hrb hbl (fun h' ↦ hbh (.inl h'))
            (fun h' ↦ hbh (.inr h')) (hpos (.inl hb1)) hb1).elim
        by_cases hbr2 : b ∈ rb2
        · exact (hs1.not_new_rows hl hb hrb hbl (fun h' ↦ hbh (.inl h'))
            (fun h' ↦ hbh (.inr h')) (hpos (.inr hbr2)) hbr2).elim
        exact .inl ⟨.inl ⟨hbl, hbh⟩, fun h' ↦ h'.elim hb1 hbr2⟩
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inl (.inr hbr2'))
      · exact .inl ⟨.inr (.inl (.inr (.inr hbx))), fun h' ↦ h'.elim (hX b hbx).2.1 (hX b hbx).2.2⟩
      · rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt | hbt
        · refine .inl ⟨.inr (.inr hbt), fun hb1 ↦ ?_⟩
          rcases hb1 with hb1 | hbr2
          · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
            have hap := (hs1.held.offTable b (mem_segRegions hb1)).2 x hx b hbx
            have := hs1.held.pos b hb1
            unfold Apart at hap; omega
          · have hap := hs1.apart b (List.mem_append_left _ hbr2) b (List.mem_append_right _ hbt)
            have := hrb2 b hbr2
            unfold Apart at hap; omega
        · exact .inr (.inr hbt)
  · -- the new blocks
    rcases List.mem_append.1 hb2 with hb2 | hbr
    · rcases hs2.handed b (List.mem_append_left _ hb2) with hb1 | hd
      · rcases List.mem_append.1 hb1 with hb1 | hbr2
        · rcases hs1.handed b (List.mem_append_left _ hb1) with hb0 | hd
          · exact .inl hb0
          · exact .inr (handed_later hd (hs2.held.live b hb2).2.1 fun p hp ↦
              not_own_of_live hla2 (hs2.held.live b hb2).1 hp)
        · rcases hs1.handed b (List.mem_append_right _ (List.mem_append_left _ hbr2)) with
            hb0 | hd
          · exact .inl hb0
          · exact .inr (handed_later hd (hs2.held.live b hb2).2.1 fun p hp ↦
              not_own_of_live hla2 (hs2.held.live b hb2).1 hp)
      · exact .inr (handed_earlier_rows hd hs1 hrsp)
    · rcases List.mem_append.1 hbr with hbr2' | hbx
      · rcases hs2.handed b (List.mem_append_right _ hbr2') with hb1 | hd
        · rcases List.mem_append.1 hb1 with hb1 | hbr2
          · rcases hs1.handed b (List.mem_append_left _ hb1) with hb0 | hd
            · exact .inl hb0
            · exact .inr (handed_later hd (hla2.2.2 _ (hbL b hbr2')).1 fun p hp ↦ not_own_of_live hla2 (hbL b hbr2') hp)
          · rcases hs1.handed b (List.mem_append_right _ (List.mem_append_left _ hbr2)) with
              hb0 | hd
            · exact .inl hb0
            · exact .inr (handed_later hd (hla2.2.2 _ (hbL b hbr2')).1 fun p hp ↦ not_own_of_live hla2 (hbL b hbr2') hp)
        · exact .inr (handed_earlier_rows hd hs1 hrsp)
      · rcases hs1.handed b (List.mem_append_right _ (List.mem_append_right _ hbx)) with hb0 | hd
        · exact .inl hb0
        · exact .inr (handed_later hd (hla2.2.2 _ (XLive b hbx)).1 fun p hp ↦
            not_own_of_live hla2 (XLive b hbx) hp)
  · -- `TABLE`'s new blocks
    rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb2 = some x := hs2.table (by rw [hx]; rfl) ▸ hx
      exact handed_later (hs1.tableHanded b hbt1) (hla2.2.2 _ (SegHeld.table_live (hx2 ▸ hs2.held) hbx)).1 fun p hp ↦
        not_own_of_live hla2 (SegHeld.table_live (hx2 ▸ hs2.held) hbx) hp
    · exact handed_earlier_rows (hs2.tableHanded b hbt2) hs1 hrsp
  · -- the rows' blocks apart from the new tables' and `TABLE`'s
    rcases List.mem_append.1 hb' with hb' | hb'
    · rcases List.mem_append.1 hr with hr | hr
      · exact hs2.apart b hb' r (List.mem_append_left _ hr)
      · rcases (tableNew_trans hs1.table hs2.table).1 hr with hr | hr
        · exact hap2 b hb' r hr
        · exact hs2.apart b hb' r (List.mem_append_right _ hr)
    · rcases List.mem_append.1 hr with hr | hr
      · exact hap b hb' r (List.mem_append_left _ hr)
      · rcases (tableNew_trans hs1.table hs2.table).1 hr with hr | hr
        · exact hs1.apart b (List.mem_append_right _ hb') r (List.mem_append_right _ hr)
        · exact hap b hb' r (List.mem_append_right _ hr)

end

end ProverX64V3Clmul.Execute.SegWalk
