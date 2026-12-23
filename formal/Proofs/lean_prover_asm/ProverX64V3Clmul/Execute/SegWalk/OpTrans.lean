module

public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Step
import ProverAsm.Heavy

/-!
# A run on the segment's machine and the rows, then a step of the machine

An opcode handler that pushes its row and then runs on the segment's machine again (`Jump`'s
logarithms after `row(4)`) composes its `OpStep` to the row's end with the `SegStep` after it
(`OpStep.trans_seg`): one `OpStep` from the handler's entry, the rows' blocks those after the push,
which the step does not touch (live, none of the machine's blocks then, apart from its new ones).

- `OpStep.src`, `OpStep.own`: a byte of the new tables' blocks, or the runtime's after the run;
- `handed_earlier_op`: a block the step handed was handed from the handler's entry;
- `OpStep.not_new`: a block live at the entry, none of the old tables' or rows', is none of the
  new tables'.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ2 : RtState} {sa : BitVec 64}
  {h h1 h2 : SegHdrs} {s s1 s2 : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb tb1 tb2 : Option GPowHdr} {W1 W2 : BitVec 64 → Prop}
  {rb rb1 : List Region} {m m1 m2 : MachineData}

/-- A byte of the new tables' blocks after a run: the runtime's, unmapped, or the old tables' or
rows' blocks at the start. -/
theorem OpStep.src (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    {p : BitVec 64} (hp : InRegions h1.blocks p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) := by
  obtain ⟨c, hc, hin⟩ := hp
  rcases hs.handed c (List.mem_append_left _ hc) with hc' | hd
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact .inr (.inr (.inl ⟨c, hc', hin⟩))
    · exact .inr (.inr (.inr ⟨c, hc', hin⟩))
  · exact (handed_byte hd hin).1

/-- A byte the runtime owns after a run: it owned it, it was unmapped, or the old tables' or
rows'. -/
theorem OpStep.own (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    {p : BitVec 64} (hp : σ1.own p) :
    σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) :=
  hs.frame.2.2.2.2.1 p hp

/-- **A block handed by a step after a run** was handed from the run's start, the old tables' or
rows' blocks its gift; the step's stack the run's (`hrsp`). -/
theorem handed_earlier_op {b : BitVec 64} {k : Nat}
    (hd : Handed S σ1 σ2 (InRegions h1.blocks) m1 m2 b k)
    (hs1 : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hrsp : rspOf m1 = rspOf m) :
    Handed S σ σ2 (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m2 b k := by
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, hsr⟩ := hd.2.2 i hi
  refine ⟨?_, hno, fun hs ↦ hsr (by unfold scratchRet at hs ⊢; rw [hrsp]; exact hs)⟩
  rcases hsrc with h' | h' | h'
  · exact hs1.own h'
  · exact .inr (.inl (isNone_of_kept hs1.frame.1 h'))
  · exact hs1.src h'

/-- **A block live at the start**, none of the old tables' or rows', positive: none of the new
tables'. -/
theorem OpStep.not_new (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    (hrb : ∀ c ∈ rb, c ∈ σ.live)
    {b : Region} (hbl : b ∈ σ.live) (hbh : b ∉ h.blocks) (hbr : b ∉ rb) (hpos : 0 < b.2)
    (hb1 : b ∈ h1.blocks) : False := by
  rcases hs.handed b (List.mem_append_left _ hb1) with h' | hd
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

/-- **A run then a step are one run**: the run's `OpStep` from `m` (the rows' blocks `rb` to `rb1`)
and a `SegStep` from its end `m1` (RSP as at `m`), the rows' blocks `rb1` live after the run and
none of its tables', apart from the step's new tables' and `TABLE`'s blocks: one `OpStep` to `m2`,
the rows' blocks `rb1`. -/
theorem OpStep.trans_seg (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks)
    (hs1 : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hs2 : SegStep rt S σ1 sa h1 s1 pg pgt ga n gh tb1 W2 σ2 h2 s2 tb2 m1 m2)
    (hown : s1.seg.own = s.seg.own) (hrsp : rspOf m1 = rspOf m)
    (hrb : ∀ c ∈ rb, c ∈ σ.live)
    (hrb1 : ∀ c ∈ rb1, c ∈ σ1.live ∧ c ∉ h1.blocks)
    (hap : ∀ c ∈ rb1, ∀ r ∈ h2.blocks ++ tableNew tb1 tb2, Apart c.1 c.2 r.1 r.2) :
    OpStep rt S σ sa h s pg pgt ga n gh tb (fun p ↦ W1 p ∨ W2 p) rb σ2 h2 s2 tb2 rb1 m m2 := by
  have hk1 : Kept m.dmem m1.dmem := hs1.frame.1
  have hts := tableStep_trans hs1.table hs2.table
  have hla2 : LiveApart σ2 m2.dmem := hs2.frame.2.2.1
  -- What the run's tables' blocks were at the start.
  have src1 : ∀ p, InRegions h1.blocks p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) :=
    fun p hp ↦ hs1.src hp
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
  -- A row block after the run is live after the step.
  have rb1Live : ∀ c ∈ rb1, c ∈ σ2.live := fun c hc ↦
    (hs2.live c).2 (.inl ⟨(hrb1 c hc).1, (hrb1 c hc).2⟩)
  refine ⟨?_, hs2.held, hs2.g.trans hs1.g, hts, fun b ↦ ?_, fun b hb2 ↦ ?_, fun b hbt ↦ ?_,
    fun c hc ↦ hs1.empty c (hs2.empty c hc), fun b hb' r hr ↦ ?_⟩
  · -- the frame: the run's, then the step's
    refine Frame.mono_src (ProverX64V3Clmul.KeccakGkr.Frame.trans hs1.frame hs2.frame)
      (fun p hp ↦ ?_) fun p hp ↦ ?_
    · rcases hp with (hp | hp | hp | hp) | (hp | hp | hp)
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
    · rcases hp with hp | hp
      · exact .inl hp
      · rcases src1 p hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl h'
  · -- the live blocks
    rw [hs2.live b, hs1.live b]
    simp only [List.mem_append]
    constructor
    · rintro (⟨(⟨hbl, hbh⟩ | (hb1 | hbr1) | hbt), hb1'⟩ | hb2 | hbt)
      · exact .inl ⟨hbl, hbh⟩
      · exact absurd hb1 hb1'
      · exact .inr (.inl (.inr hbr1))
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inl hbt)))
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inr ((tableNew_trans hs1.table hs2.table).2 (.inr hbt)))
    · rintro (⟨hbl, hbh⟩ | (hb2 | hbr1) | hbt)
      · by_cases hb1 : b ∈ h1.blocks
        · exact (hs1.not_new hl hb hrb hbl (fun h' ↦ hbh (.inl h'))
            (fun h' ↦ hbh (.inr h')) (hs1.held.pos b hb1) hb1).elim
        · exact .inl ⟨.inl ⟨hbl, hbh⟩, hb1⟩
      · exact .inr (.inl hb2)
      · exact .inl ⟨.inr (.inl (.inr hbr1)), (hrb1 b hbr1).2⟩
      · rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt | hbt
        · refine .inl ⟨.inr (.inr hbt), fun hb1 ↦ ?_⟩
          obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
          have hap := (hs1.held.offTable b (mem_segRegions hb1)).2 x hx b hbx
          have := hs1.held.pos b hb1
          unfold Apart at hap; omega
        · exact .inr (.inr hbt)
  · -- the new blocks
    rcases List.mem_append.1 hb2 with hb2 | hbr1
    · rcases hs2.handed b hb2 with hb1 | hd
      · rcases hs1.handed b (List.mem_append_left _ hb1) with hb0 | hd
        · exact .inl hb0
        · exact .inr (handed_later hd hs2.frame.1 fun p hp ↦
            not_own_of_live hla2 (hs2.held.live b hb2).1 hp)
      · exact .inr (handed_earlier_op hd hs1 hrsp)
    · rcases hs1.handed b (List.mem_append_right _ hbr1) with hb0 | hd
      · exact .inl hb0
      · exact .inr (handed_later hd hs2.frame.1 fun p hp ↦
          not_own_of_live hla2 (rb1Live b hbr1) hp)
  · -- `TABLE`'s new blocks
    rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb2 = some x := hs2.table (by rw [hx]; rfl) ▸ hx
      exact handed_later (hs1.tableHanded b hbt1) hs2.frame.1 fun p hp ↦
        not_own_of_live hla2 (SegHeld.table_live (hx2 ▸ hs2.held) hbx) hp
    · exact handed_earlier_op (hs2.tableHanded b hbt2) hs1 hrsp
  · -- the rows' blocks apart from the new tables' and `TABLE`'s
    rcases List.mem_append.1 hr with hr | hr
    · exact hap b hb' r (List.mem_append_left _ hr)
    · rcases (tableNew_trans hs1.table hs2.table).1 hr with hr | hr
      · exact hs1.apart b hb' r (List.mem_append_right _ hr)
      · exact hap b hb' r (List.mem_append_right _ hr)

/-- **A run's writes grow.** -/
theorem OpStep.mono (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hW : ∀ p, W1 p → W2 p) : OpStep rt S σ sa h s pg pgt ga n gh tb W2 rb σ1 h1 s1 tb1 rb1 m m1 :=
  { hs with
    frame := ProverX64V3Clmul.KeccakGkr.Frame.mono hs.frame
      (fun p hp ↦ hp.imp_right (Or.imp_right (Or.imp_left (hW p)))) fun _ h ↦ h }

/-- **A run to a machine of the same memory.** -/
theorem OpStep.congr' (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hd : m2.dmem = m1.dmem) : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m2 where
  frame := ProverX64V3Clmul.KeccakGkr.Frame.congr hs.frame hd
  held := hd ▸ hs.held
  g := hs.g
  table := hs.table
  live := hs.live
  handed b hb := (hs.handed b hb).imp id fun h ↦ ⟨hd ▸ h.1, h.2⟩
  tableHanded b hb := ⟨hd ▸ (hs.tableHanded b hb).1, (hs.tableHanded b hb).2⟩
  empty := hs.empty
  apart := hs.apart

end

#guard_axioms OpStep.trans_seg
#guard_axioms OpStep.congr'
#guard_axioms OpStep.mono

end ProverX64V3Clmul.Execute.SegWalk
