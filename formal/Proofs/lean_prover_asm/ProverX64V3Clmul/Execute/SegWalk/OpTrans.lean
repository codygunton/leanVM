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

- `OpStep.blocks_src`, `OpStep.own`: a byte of the new tables' blocks, or the runtime's after the
  run;
- `handed_earlier_op`: a block the step handed was handed from the handler's entry;
- `OpStep.not_new`: a block live at the entry, none of the old tables' or rows', is none of the
  new tables';
- `OpStep.keeps`, `OpStep.not_own`: a byte of data memory off the run's writes is kept, and stays
  none of the runtime's;
- `OpStep.err`: a run, then an error's call (`opStep_of_err` after a run instead of a step);
- `ReadsOff`, `PieceCore.errReads_op`: what `ExecError::new` reads after a run, off the rows'
  blocks the run writes.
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
theorem OpStep.blocks_src (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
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
  · exact src_of_none hs1.frame.1 h'
  · exact hs1.blocks_src h'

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
  have hts := tableStep_trans hs1.table hs2.table
  have hla2 : LiveApart σ2 m2.dmem := hs2.frame.2.2.1
  -- What the run's tables' blocks were at the start.
  have src1 : ∀ p, InRegions h1.blocks p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ (InRegions h.blocks p ∨ InRegions rb p) :=
    fun p hp ↦ hs1.blocks_src hp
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
    fun c hc ↦ hs1.empty c (hs2.empty c hc), fun b hb' r hr ↦ ?_, hs1.hole.trans hs2.hole⟩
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
        · exact .inr (handed_later hd (hs2.held.live b hb2).2.1 fun p hp ↦
            not_own_of_live hla2 (hs2.held.live b hb2).1 hp)
      · exact .inr (handed_earlier_op hd hs1 hrsp)
    · rcases hs1.handed b (List.mem_append_right _ hbr1) with hb0 | hd
      · exact .inl hb0
      · exact .inr (handed_later hd (hla2.2.2 _ (rb1Live b hbr1)).1 fun p hp ↦
          not_own_of_live hla2 (rb1Live b hbr1) hp)
  · -- `TABLE`'s new blocks
    rcases (tableNew_trans hs1.table hs2.table).1 hbt with hbt1 | hbt2
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt1
      have hx2 : tb2 = some x := hs2.table (by rw [hx]; rfl) ▸ hx
      exact handed_later (hs1.tableHanded b hbt1) (hla2.2.2 _ (SegHeld.table_live (hx2 ▸ hs2.held) hbx)).1 fun p hp ↦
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
  hole p hp hn := by rw [hd]; exact hs.hole p hp hn

/-- **A run keeps a byte** of data memory that is none of the runtime's, the segment's (`SegW`),
`TABLE`'s, the run's own writes `W` or the rows' blocks `rb`. -/
theorem OpStep.keeps (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hseg : ¬ SegW sa h s.seg pg n p) (htb : ¬ TableMem tb p) (hW : ¬ W1 p)
    (hrb : ¬ InRegions rb p) : m1.dmem.get? p = m.dmem.get? p := by
  refine hs.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with ho' | (hw | ht | hw | hb) | (hb | hb) | hn
  · exact ho ho'
  · exact hseg hw
  · rcases ht with ht | ⟨x, hx, hin⟩
    · exact htb (.inl ht)
    · cases htb' : tb with
      | some y =>
        rw [hs.table (by rw [htb']; rfl), htb'] at hx
        exact htb (.inr ⟨x, by rw [htb', hx], hin⟩)
      | none =>
        obtain ⟨b, hb, hpb⟩ := hin
        have hnew : b ∈ tableNew tb tb1 := by rw [htb', hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hnew) hpb).1 with ho' | hn | hb' | hb'
        · exact ho ho'
        · exact absurd hm (by simpa using hn)
        · exact hseg (segW_of_blocks hb')
        · exact hrb hb'
  · exact hW hw
  · exact hrb hb
  · exact hseg (segW_of_blocks hb)
  · exact hrb hb
  · exact absurd hm (by simpa using hn)

/-- **A byte the runtime does not own before a run** stays not its own, if it was data memory and
none of the segment's or the rows' blocks. -/
theorem OpStep.not_own (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hseg : ¬ SegW sa h s.seg pg n p) (hrb : ¬ InRegions rb p) : ¬ σ1.own p := fun ho' ↦ by
  rcases hs.own ho' with h' | h' | h' | h'
  · exact ho h'
  · exact absurd hm (by simpa using h')
  · exact hseg (segW_of_blocks h')
  · exact hrb h'

/-- **A run, then an error's call**: the run's `OpStep` from `m` (the rows' blocks `rb` to `rb1`);
from its end `m1` to `m2` a call that keeps the machine `s1` in its tables `h1` (`hf`, `hH`) and
hands out the error's blocks `eb` (`hls`, `hhd`), RSP as at `m`; the rows' blocks `rb1` live after
the run and none of its tables', `rb1` and `eb` apart from the machine's and `TABLE`'s blocks
after: one `OpStep`, `rb1` kept, `eb` new. -/
theorem OpStep.err (hs1 : OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ1 h1 s1 tb1 rb1 m m1)
    (hown : s1.seg.own = s.seg.own) (hrsp : rspOf m1 = rspOf m)
    (hf : Frame rt σ1 σ2 (fun p ↦ SegW sa h1 s1.seg pg n p ∨ TableMem tb1 p ∨ W1 p)
      (InRegions h1.blocks) m1 m2)
    (hH : SegHeld σ2 m2.dmem sa h1 s1 pg pgt ga n gh tb1) {eb : List Region}
    (hls : LiveSwap σ1 σ2 h1.blocks (h1.blocks ++ tableNew tb1 tb1 ++ eb))
    (hhd : ∀ b ∈ eb, b ∈ h1.blocks ∨ Handed S σ1 σ2 (InRegions h1.blocks) m1 m2 b.1 b.2)
    (hrb1 : ∀ c ∈ rb1, c ∈ σ1.live ∧ c ∉ h1.blocks)
    (hap : ∀ b ∈ rb1 ++ eb, ∀ r ∈ h1.blocks ++ tableNew tb tb1, Apart b.1 b.2 r.1 r.2)
    (hhk : HoleKept m1 m2) :
    OpStep rt S σ sa h s pg pgt ga n gh tb W1 rb σ2 h1 s1 tb1 (rb1 ++ eb) m m2 := by
  have hla2 : LiveApart σ2 m2.dmem := hf.2.2.1
  have hseg1 : ∀ p, SegW sa h1 s1.seg pg n p → SegW sa h s.seg pg n p ∨ InRegions rb p ∨
      σ.own p ∨ (m.dmem.get? p).isNone := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact .inl (.inl hp)
    · rcases hs1.blocks_src hp with h' | h' | h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
      · exact .inl (segW_of_blocks h')
      · exact .inr (.inl h')
    · exact .inl (.inr (.inr (by unfold OwnCells segOwn at hp ⊢; rw [← hown]; exact hp)))
  -- A block of `h1` or `rb1`, handed from `m` or old.
  have early : ∀ b ∈ h1.blocks ++ rb1, b ∈ σ2.live → b ∈ h.blocks ++ rb ∨
      Handed S σ σ2 (fun p ↦ InRegions h.blocks p ∨ InRegions rb p) m m2 b.1 b.2 :=
    fun b hb hl ↦ (hs1.handed b hb).imp_right fun hd ↦
      handed_later hd (hla2.2.2 _ hl).1 fun p hp ↦ not_own_of_live hla2 hl hp
  refine ⟨?_, hH, hs1.g, hs1.table, fun b ↦ ?_, fun b hb' ↦ ?_, fun b hbt ↦ ?_, hs1.empty, hap,
    hs1.hole.trans hhk⟩
  · -- the frame: the run's, then the call's
    refine Frame.mono_src (ProverX64V3Clmul.KeccakGkr.Frame.trans hs1.frame hf)
      (fun p hp ↦ ?_) fun p hp ↦ ?_
    · rcases hp with (hp | hp | hp | hp) | (hp | hp | hp)
      · exact .inl (.inl hp)
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr (.inl hp)))
      · exact .inl (.inr (.inr (.inr hp)))
      · rcases hseg1 p hp with h' | h' | h' | h'
        · exact .inl (.inl h')
        · exact .inl (.inr (.inr (.inr h')))
        · exact .inr (.inl h')
        · exact .inr (.inr h')
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr (.inl hp)))
    · rcases hp with hp | hp
      · exact .inl hp
      · rcases hs1.blocks_src hp with h' | h' | h'
        · exact .inr (.inl h')
        · exact .inr (.inr h')
        · exact .inl h'
  · -- the live blocks: `h1`'s, the rows', the error's, `TABLE`'s new ones
    have hr : b ∈ rb1 → b ∉ h1.blocks := fun hr ↦ (hrb1 b hr).2
    rw [hls b, hs1.live b, tableNew_self]
    simp only [List.mem_append, List.append_nil]
    tauto
  · -- the new blocks
    rcases List.mem_append.1 hb' with hb1 | hb'
    · exact early b (List.mem_append_left _ hb1) (hH.live b hb1).1
    rcases List.mem_append.1 hb' with hr | he
    · exact early b (List.mem_append_right _ hr) ((hls b).2 (.inl (hrb1 b hr)))
    rcases hhd b he with hb1 | hd
    · exact early b (List.mem_append_left _ hb1) (hH.live b hb1).1
    · exact .inr (handed_earlier_op hd hs1 hrsp)
  · -- `TABLE`'s new blocks
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    exact handed_later (hs1.tableHanded b hbt) (hla2.2.2 _ (SegHeld.table_live (hx ▸ hH) hbx)).1 fun p hp ↦
      not_own_of_live hla2 (SegHeld.table_live (hx ▸ hH) hbx) hp

end

/-! ## What `ExecError::new` reads after a run -/

public section

variable [Kraken.Labels] {c : HCtx}

/-- **What `ExecError::new` reads lies outside the blocks `rb`**: the program's sites (by the
bytes `P` of a `SitesFoot` at the entry) and the strings. -/
structure ReadsOff (c : HCtx) (rb : List Region) : Prop where
  sites : ∃ P, SitesFoot c P ∧ ∀ p, P p → ¬ InRegions rb p
  consts : ∀ r ∈ errConstRegions, ∀ i < r.2, ¬ InRegions rb (r.1 + BitVec.ofNat 64 i)

/-- **What `ExecError::new` reads after a run** from the handler's entry, the run's rows' blocks
`rb` off it (`ReadsOff`): at a call (RSP `R - 8`) from memory that agrees with the run's end
outside the frame, the program's sites (`SitesAt`, `SitesOff`) and the strings (`ErrConstsAt`)
under the run's runtime (`CellsKit.ErrReads` at the run's end). -/
theorem PieceCore.errReads_op (H : PieceCore c) {rb : List Region} (hR : ReadsOff c rb)
    {S : Nat} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {rb' : List Region} {m : MachineData}
    (hs : OpStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W rb σ' h' s' tb' rb'
      c.m0 m) :
    ∀ m' : MachineData, rspOf m' = c.R - 8#64 →
      (∀ p, ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p → m'.dmem.get? p = m.dmem.get? p) →
      SitesAt m'.dmem (BitVec.ofNat 64 c.prog) ∧ SitesOff σ' m' c.S (BitVec.ofNat 64 c.prog) ∧
        ErrConstsAt σ' m' c.S := by
  intro m' hrsp hd
  obtain ⟨P, hP, hPr⟩ := hR.sites
  have hag : ∀ p, P p → m'.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦
    (hd p fun hin ↦ hP.w p hp (.inr hin)).trans (hs.keeps (hP.mapped p hp) (hP.notOwned p hp)
      (hP.seg p hp) (hP.table p hp) (hP.w p hp) (hPr p hp))
  -- A string's byte: data memory at the entry, kept by the run and the frame's writes.
  have hbyte : ∀ r ∈ errConstRegions, ∀ i < r.2,
      (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome →
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ'.own (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hm ↦ by
    obtain ⟨ho, hw, hseg, htb⟩ := (H.errConsts.2 r hr).2.2 i hi
    exact ⟨(hd _ fun hf ↦ hw (.inr hf)).trans (hs.keeps hm ho hseg htb hw (hR.consts r hr i hi)),
      hs.not_own hm ho hseg (hR.consts r hr i hi)⟩
  have hmap : ∀ pr ∈ ProverX64V3Clmul.Execute.errConsts, ∀ i < pr.2.length,
      (c.m0.dmem.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome := fun pr hpr i hi ↦ by
    rw [H.errConsts.1 pr hpr i hi]; rfl
  refine ⟨hP.sites _ hag, fun q hq ↦ ?_, fun pr hpr i hi ↦ ?_, fun r hr ↦ ?_⟩
  · have hPq := hP.foot m'.dmem hag q hq
    exact ⟨hs.not_own (hP.mapped q hPq) (hP.notOwned q hPq) (hP.seg q hPq) (hPr q hPq),
      fun hsc ↦ hP.w q hPq (H.w_of_scratch hrsp hsc)⟩
  · rw [(hbyte _ (List.mem_map_of_mem hpr) i hi (hmap pr hpr i hi)).1]
    exact H.errConsts.1 pr hpr i hi
  · obtain ⟨hnw, hap, -⟩ := H.errConsts.2 r hr
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
    exact ⟨hnw, by rw [hrsp]; exact hap, fun i hi ↦ (hbyte _ hr i hi (hmap pr hpr i hi)).2⟩

end

#guard_axioms OpStep.trans_seg
#guard_axioms OpStep.congr'
#guard_axioms OpStep.mono
#guard_axioms OpStep.keeps
#guard_axioms OpStep.not_own
#guard_axioms OpStep.err
#guard_axioms PieceCore.errReads_op

end ProverX64V3Clmul.Execute.SegWalk
