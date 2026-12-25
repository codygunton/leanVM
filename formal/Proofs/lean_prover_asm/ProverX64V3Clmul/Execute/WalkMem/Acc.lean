module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Step

/-!
# `walk::<Mem>`'s run since its entry

`Acc c a s eb m`: what the walk did from its entry (`c.m0`, the start `a`) to the loop's state `s`
at `m`, the error's blocks `eb` handed out: `TABLE` at the entry in the start's state; memory changed only in the regions the loop writes
(`Ctx.fixedRegs`), `TABLE`'s memory and the callees' stack, besides the start's blocks; the runtime owns only what it
owned, what was unmapped and the start's blocks; the start's live blocks swapped for the loop's,
the error's and `TABLE`'s new ones; each block it holds was the start's, or its bytes were the
runtime's, unmapped or the start's blocks', off the walk's stack (`Origin`); none of the error's
blocks one of `TABLE`'s new ones.

`Acc.step`: a handler's or a piece's `Step` from a state the loop holds extends it.
`Acc.handed`: at the end, each block the walk holds is the start's or handed out (`Handed`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Run)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (handed_byte tableMem_mono tableStep_trans tableNew_trans
  mem_tableNew inRange_of_lt base_off)

@[expose] public section

/-- **The walk's start**: the runtime's state, the model's state, the steps handed, the live
blocks the objects own, `bounded_dlog`'s table. -/
structure Start where
  σ0 : RtState
  x0 : Mem GPow × Run × Array LeanVM.Semantics.KeccakState
  es0 : List ProverAsm.Model.Trace.Emit
  bl0 : List Region
  tb0 : Option GPowHdr

/-- Where a block the walk comes to hold may lie: the runtime's at the start, unmapped then, or one
of the start's blocks; not the walk's stack. -/
def Origin (c : Ctx) (a : Start) (p : BitVec 64) : Prop :=
  (a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p) ∧
    ¬ scratchRet c.m0 (c.S + walkFrame) p

/-- The blocks the loop holds at `s`, the error's `eb` and `TABLE`'s new ones. -/
def heldBlocks (a : Start) (s : LS) (eb : List Region) : List Region :=
  s.blocks ++ eb ++ tableNew a.tb0 s.tb

/-- **The run since the entry**, to the loop's state `s` at `m`, the error's blocks `eb`. -/
structure Acc [Kraken.Labels] (c : Ctx) (a : Start) (s : LS) (eb : List Region) (m : MachineData) :
    Prop where
  start : LiveApart a.σ0 c.m0.dmem ∧ BlocksLive a.σ0 c.m0.dmem a.bl0 ∧
    StackOk c.m0 (c.S + walkFrame) ∧ DlogTableAt a.σ0 c.m0.dmem a.tb0
  frame : Frame c.rt a.σ0 s.σ (fun p ↦ InRegions c.fixedRegs p ∨ TableMem s.tb p ∨
    InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p) (InRegions a.bl0) c.m0 m
  table : TableStep a.tb0 s.tb
  live : LiveSwap a.σ0 s.σ a.bl0 (heldBlocks a s eb)
  src : ∀ b ∈ heldBlocks a s eb, b ∈ a.bl0 ∨ ∀ i < b.2, Origin c a (b.1 + BitVec.ofNat 64 i)
  errNew : ∀ b ∈ eb, b ∉ tableNew a.tb0 s.tb
  /-- The links' table empty now was empty at the entry, at the same static group. -/
  links : s.hm.t.mask = 0 → WordAt c.m0.dmem (c.ma + 696#64) 8 s.hm.ctrl.toNat ∧
    WordAt c.m0.dmem (c.ma + 704#64) 8 0
  /-- The `Mem`'s program pointer at the entry. -/
  prog : WordAt c.m0.dmem (c.ma + 728#64) 8 c.ph.program.toNat

/-- The header's words of an empty links' table. -/
theorem memFull_emptyWords {d : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}
    (h : MemFullAt d ma hm x) (h0 : hm.t.mask = 0) :
    WordAt d (ma + 696#64) 8 hm.ctrl.toNat ∧ WordAt d (ma + 704#64) 8 0 := by
  have e : ma + 696#64 + 8#64 = ma + 704#64 := by rw [BitVec.add_assoc]; rfl
  have hmask := h.mem.links.hdr.mask
  rw [e, h0] at hmask
  exact ⟨h.mem.links.hdr.ptr, hmask⟩

/-- **`LinksKept` at the walk's end**, from the objects held there and `Acc.links`. -/
theorem memFull_linksKept {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}
    (h : MemFullAt d' ma hm x) (hl : hm.t.mask = 0 → WordAt d (ma + 696#64) 8 hm.ctrl.toNat ∧
      WordAt d (ma + 704#64) 8 0) : LinksKept ma d d' := by
  intro ctrl h1 h2
  have e : ma + 696#64 + 8#64 = ma + 704#64 := by rw [BitVec.add_assoc]; rfl
  have hmask := h.mem.links.hdr.mask
  rw [e] at hmask
  obtain rfl : ctrl = hm.ctrl := BitVec.eq_of_toNat_eq (h1.2.symm.trans h.mem.links.hdr.ptr.2)
  exact hl (hmask.2.symm.trans h2.2)

variable [Host] {c : Ctx} {a : Start} {s s' : LS} {eb : List Region} {m m' : MachineData}

/-- A byte of a block the loop holds was the runtime's, unmapped or a start's block's. -/
theorem Acc.byte (h : Acc c a s eb m) {b : Region} (hb : b ∈ heldBlocks a s eb) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) :
    a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p := by
  rcases h.src b hb with hb0 | ho
  · exact .inr (.inr ⟨b, hb0, hp⟩)
  · have := (ho _ hp).1
    rwa [base_off] at this

/-- **A frame whose gifts were the runtime's, unmapped or `G`** is one with the gifts `G`. -/
theorem frame_absorb {rt : Runtime} {σ σ' : RtState} {W G G' : BitVec 64 → Prop}
    (h : Frame rt σ σ' W (fun p ↦ G p ∨ G' p) m m')
    (hG : ∀ p, G' p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) : Frame rt σ σ' W G m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rcases hG p h' with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inr (.inr h''))
      · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact hG p h'

omit [Host] in
/-- The walk's stack at its entry: the loop's callees' stack, or the frame. -/
theorem scratch_split (hrsp : rspOf m = c.R) (hs : StackOk c.m0 (c.S + walkFrame)) {p : BitVec 64}
    (hp : scratchRet c.m0 (c.S + walkFrame) p) (hn : ¬ scratchRet m (c.S + 8) p) :
    InRange c.frameReg.1 c.frameReg.2 p := by
  obtain ⟨hN, hR, -⟩ := hs
  have hw : walkFrame = 2688 := rfl
  rw [hw] at hN hp
  have hRe : c.R = rspOf c.m0 - BitVec.ofNat 64 2680 := rfl
  have h1 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 2688)).toNat = (rspOf c.m0).toNat - (c.S + 2688) :=
    KeccakGkr.toNat_sub_of_le hN
  have h2 : c.R.toNat = (rspOf c.m0).toNat - 2680 := by
    rw [hRe]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h3 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have h4 : (c.R - BitVec.ofNat 64 8).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (by omega)
  unfold scratchRet at hp hn
  rw [hrsp] at hn
  show InRange (c.R - BitVec.ofNat 64 8) (2688 + 8) p
  unfold InRange at hp hn ⊢
  rw [BitVec.toNat_sub, h1] at hp
  rw [BitVec.toNat_sub, h3] at hn
  rw [BitVec.toNat_sub, h4]
  have hpl := p.isLt
  generalize p.toNat = q at hp hn ⊢ hpl
  generalize c.R.toNat = R at h2 hn ⊢
  generalize (rspOf c.m0).toNat = r0 at hN hR h2 hp
  clear h1 h3 h4 hRe hrsp hw
  omega

omit [Host] in
/-- The loop's regions: the frame first, then the rest. -/
theorem regions_cons (s : LS) : s.regions c = c.frameReg :: ((c.fixedRegs.drop 1) ++ s.blocks) := rfl

/-- A byte of the frame is in no block the loop holds. -/
theorem Held.frame_not_block {d : DataMem} {s : LS} (h : Held c s d) {p : BitVec 64}
    (hp : InRange c.frameReg.1 c.frameReg.2 p) : ¬ InRegions s.blocks p := by
  rintro ⟨b, hb, hin⟩
  have hd := h.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  have hap := List.rel_of_pairwise_cons hpw (List.mem_append_right _ hb)
  exact not_inRange_of_apart' (hnw _ List.mem_cons_self)
    (hnw _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))) hap hp hin

/-- A byte of the frame is data memory, not the runtime's. -/
theorem Held.frame_mapped {d : DataMem} {s : LS} (h : Held c s d) {p : BitVec 64}
    (hp : InRange c.frameReg.1 c.frameReg.2 p) : (d.get? p).isSome ∧ ¬ s.σ.own p := by
  have hm := h.mapped c.frameReg List.mem_cons_self
  refine ⟨?_, h.notOwned p ⟨c.frameReg, by rw [regions_cons]; exact List.mem_cons_self, hp⟩⟩
  have := hm _ (h.disj.1 _ (by rw [regions_cons]; exact List.mem_cons_self) |> fun hnw ↦ by
    have : (p - c.frameReg.1).toNat < c.frameReg.2 := hp
    exact this)
  rwa [base_off] at this

/-- **A block live at a state of the loop and none of the state's** is none that a step from it hands
out (those were the runtime's, unmapped or that state's blocks'). -/
theorem Step.not_handed {s2 : LS} {L2 : Nat} {m2 m3 : MachineData} (hon2 : On c s2 L2 m2)
    {b : Region} (hbl : b ∈ s2.σ.live) (hb2 : b ∉ s2.blocks) (hpos : 0 < b.2) {σ3 : RtState}
    {S : Nat} (hd : Handed S s2.σ σ3 (InRegions s2.blocks) m2 m3 b.1 b.2) : False := by
  have hla := hon2.rt.2.2.1
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]; exact hpos
  rcases (handed_byte hd h0).1 with ho | hu | ⟨c', hc, hin⟩
  · exact hla.1 b hbl 0 hpos (by
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  · have := (hla.2.2 b hbl).1 0 hpos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact not_isNone_of_isSome this hu
  · have hne : b ≠ c' := fun e ↦ hb2 (e ▸ hc)
    have hc1 := hon2.held.live c' hc
    exact not_inRange_of_apart' (hla.2.2 b hbl).2.1 (hla.2.2 c' hc1.1).2.1
      (apart_of_pairwise hla.2.1 hbl hc1.1 hne) h0 hin

/-- **A step of the loop extends the run since the entry.** -/
theorem Acc.step {L : Nat} (h : Acc c a s [] m) (hon : On c s L m) (hst : Step c s s' eb m m') :
    Acc c a s' eb m' := by
  have hla0 := h.start.1
  have hbl0 := h.start.2.1
  have hk : Kept m.dmem m'.dmem := hst.frame.1
  have htn : ∀ {b : Region}, b ∈ tableNew a.tb0 s'.tb ↔
      b ∈ tableNew a.tb0 s.tb ∨ b ∈ tableNew s.tb s'.tb :=
    tableNew_trans h.table hst.table
  -- A byte of the blocks the loop held was the runtime's, unmapped or a start's block's.
  have hblk : ∀ p, InRegions s.blocks p →
      a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p := fun p ⟨b, hb, hin⟩ ↦
    h.byte (by simp [heldBlocks, hb]) hin
  -- A σ0-live block outside the start's blocks shares no byte with a block the loop holds.
  have hnot : ∀ b ∈ a.σ0.live, b ∉ a.bl0 → b ∈ heldBlocks a s [] → 0 < b.2 → False := by
    intro b hbl hb0 hb hpos
    have h0 : InRange b.1 b.2 b.1 := by
      show (b.1 - b.1).toNat < b.2
      rw [BitVec.sub_self]; exact hpos
    rcases h.src b hb with h' | ho
    · exact hb0 h'
    have := (ho 0 hpos).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rcases this with ho' | hu | ⟨c', hc, hin⟩
    · exact hla0.1 b hbl 0 hpos (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    · have := (hla0.2.2 b hbl).1 0 hpos
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact not_isNone_of_isSome this hu
    · have hne : b ≠ c' := fun e ↦ hb0 (e ▸ hc)
      exact not_inRange_of_apart' (hla0.2.2 b hbl).2.1 (hbl0 c' hc).2.2
        (apart_of_pairwise hla0.2.1 hbl (hbl0 c' hc).1 hne) h0 hin
  -- One of `TABLE`'s new blocks before the step is live, and none of the loop's.
  have hold : ∀ b ∈ tableNew a.tb0 s.tb, b ∈ s.σ.live ∧ b ∉ s.blocks := fun b hbt ↦ by
    refine ⟨(h.live b).2 (.inr (by simp [heldBlocks, hbt])), fun hb1 ↦ ?_⟩
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    have hap := (hon.held.offTable b (List.mem_append_right _ hb1)).2 x hx b hbx
    have := hon.held.pos b hb1
    unfold Apart at hap; omega
  refine ⟨h.start, ?_, tableStep_trans h.table hst.table, ?_, ?_, fun b hb hbt ↦ ?_,
    fun h0 ↦ by rw [(hst.mask h0).2]; exact h.links (hst.mask h0).1, h.prog⟩
  · -- memory
    refine frame_absorb (G' := InRegions s.blocks)
      ((ProverX64V3Clmul.KeccakGkr.Frame.trans h.frame hst.frame).mono (fun p hp ↦ ?_) (fun _ h ↦ h))
      hblk
    rcases hp with (hp | hp | hp) | (hp | hp | hp)
    · exact .inl hp
    · exact .inr (.inl (tableMem_mono hst.table hp))
    · exact .inr (.inr hp)
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr hp)
  · -- the live blocks
    intro b
    rw [hst.live b, h.live b]
    simp only [heldBlocks, List.mem_append, List.not_mem_nil, or_false, htn]
    constructor
    · rintro (⟨(⟨hbl, hb0⟩ | hb1 | hbt), hb1'⟩ | (hb2 | hbt) | heb)
      · exact .inl ⟨hbl, hb0⟩
      · exact absurd hb1 hb1'
      · exact .inr (.inr (.inl hbt))
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inr (.inr hbt))
      · exact .inr (.inl (.inr heb))
    · rintro (⟨hbl, hb0⟩ | (hb2 | heb) | (hbt | hbt))
      · by_cases hb1 : b ∈ s.blocks
        · exact (hnot b hbl hb0 (by simp [heldBlocks, hb1]) (hon.held.pos b hb1)).elim
        · exact .inl ⟨.inl ⟨hbl, hb0⟩, hb1⟩
      · exact .inr (.inl (.inl hb2))
      · exact .inr (.inr heb)
      · exact .inl ⟨.inr (.inr hbt), (hold b hbt).2⟩
      · exact .inr (.inl (.inr hbt))
  · -- where the blocks came from
    intro b hb
    have hstep : ∀ b ∈ s'.blocks ++ tableNew s.tb s'.tb ++ eb,
        b ∈ a.bl0 ∨ ∀ i < b.2, Origin c a (b.1 + BitVec.ofNat 64 i) := by
      intro b hb
      rcases hst.handed b hb with hb1 | hd
      · exact h.src b (by simp [heldBlocks, hb1])
      · refine .inr fun i hi ↦ ?_
        obtain ⟨hsrc, -, hsr⟩ := hd.2.2 i hi
        have hsrc0 : a.σ0.own (b.1 + BitVec.ofNat 64 i) ∨
            (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
            InRegions a.bl0 (b.1 + BitVec.ofNat 64 i) := by
          rcases hsrc with h' | h' | h'
          · exact h.frame.2.2.2.2.1 _ h'
          · exact .inr (.inl (isNone_of_kept h.frame.1 h'))
          · exact hblk _ h'
        refine ⟨hsrc0, fun hs0 ↦ ?_⟩
        have hfr := scratch_split hon.rsp h.start.2.2.1 hs0 hsr
        obtain ⟨hmap, hown⟩ := hon.held.frame_mapped hfr
        rcases hsrc with h' | h' | h'
        · exact hown h'
        · exact not_isNone_of_isSome hmap h'
        · exact hon.held.frame_not_block hfr h'
    simp only [heldBlocks, List.mem_append, htn] at hb
    rcases hb with (hb | hb) | (hb | hb)
    · exact hstep b (by simp [hb])
    · exact hstep b (by simp [hb])
    · exact h.src b (by simp [heldBlocks, hb])
    · exact hstep b (by simp [hb])
  · -- none of the error's blocks one of `TABLE`'s new ones
    rcases htn.1 hbt with ht | ht
    · obtain ⟨hl, hn⟩ := hold b ht
      rcases hst.handed b (by simp [hb]) with hb1 | hd
      · exact hn hb1
      · exact Step.not_handed hon hl hn (hon.rt.2.2.1.2.2 b hl).2.2.2.2.1 hd
    · exact hst.errNew b hb ht

end

end ProverX64V3Clmul.Execute.WalkMem
