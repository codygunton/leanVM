module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Acc
public import ProverX64V3Clmul.Execute.SegWalk.Step

/-!
# `walk::<Segment>`'s run since its entry, across a step

`Acc.step`: a handler's or a piece's `Step` from a state the loop holds (`On`), the segment's own
ranges the start's, extends the run since the entry. As `walk::<Mem>`'s (`WalkMem/Acc.lean`),
with the segment's blocks beside the loop's and the segment's writes (`SegW`) split into the
segment's bytes and own cells (`segW0`) and its blocks (handed to the gifts).

- `frame_mono'`, `frame_absorb`: a frame's writes moved to its gifts, gifts that were the
  runtime's, unmapped or other gifts absorbed;
- `scratch_split`: a byte of the walk's stack off the callees' is the frame's;
- `Held.frame_apart`, `Held.frame_mapped`: a frame byte is in no block, data memory, not the
  runtime's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')

public section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {m m' : MachineData}

/-- **A frame's writes moved to its gifts.** -/
theorem frame_mono' {W G W' G' : BitVec 64 → Prop} (h : Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → W' p ∨ G' p) (hG : ∀ p, G p → G' p) : Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp ↦ hk p fun h ↦ hp (h.imp_right (hG p)), hinv, hla, fun p hp ↦ hs p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · rcases hW p h' with h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr (.inl h''))
    · exact .inr (.inr (.inl (hG p h')))
    · exact .inr (.inr (.inr h'))
  · rcases ho p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (hG p h'))

/-- **A frame whose gifts were the runtime's, unmapped or `G`** is one with the gifts `G`. -/
theorem frame_absorb {W G G' : BitVec 64 → Prop}
    (h : Frame rt σ σ' W (fun p ↦ G p ∨ G' p) m m')
    (hG : ∀ p, G' p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) : Frame rt σ σ' W G m m' :=
  h.shrink fun p hp ↦ hp.elim .inl fun hp ↦ Or.comm.1 (or_assoc.2 (hG p hp))

variable {c : Ctx} {a : Start} {s s' : LS} {eb : List Region}

omit [Kraken.Labels] in
/-- **A byte of the walk's stack off the callees'** (and their return slot) is the frame's. -/
theorem scratch_split (hrsp : rspOf m = c.R) (hs : StackOk c.m0 c.S) (hS : walkFrame + 8 ≤ c.S)
    {p : BitVec 64} (hp : scratchRet c.m0 c.S p) (hn : ¬ scratchRet m (c.hS + 8) p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  obtain ⟨hN, hT, -⟩ := hs
  have hw : walkFrame = 2792 := rfl
  have hhS : c.hS = c.S - 2800 := rfl
  have hRe : c.R = rspOf c.m0 - BitVec.ofNat 64 2792 := rfl
  rw [hw] at hS
  have h1 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    KeccakGkr.toNat_sub_of_le hN
  have h2 : c.R.toNat = (rspOf c.m0).toNat - 2792 := by
    rw [hRe]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h3 : (c.R - BitVec.ofNat 64 (c.hS + 8)).toNat = c.R.toNat - (c.hS + 8) :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have h4 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (by omega)
  unfold scratchRet at hp hn
  rw [hrsp] at hn
  show InRange (c.R - 8#64) frameRegBytes p
  unfold InRange at hp hn ⊢
  rw [BitVec.toNat_sub, h1] at hp
  rw [BitVec.toNat_sub, h3] at hn
  rw [BitVec.toNat_sub, h4]
  have hpl := p.isLt
  have hfb : frameRegBytes = 2808 := rfl
  rw [hfb]
  generalize p.toNat = q at hp hn ⊢ hpl
  generalize c.R.toNat = R at h2 hn ⊢
  generalize c.hS = hS' at hhS hn
  generalize (rspOf c.m0).toNat = r0 at hN hT h2 hp
  clear h1 h3 h4 hRe hrsp hw
  omega

omit [Kraken.Labels] in
/-- The loop's regions: the frame first. -/
theorem regions_cons (s : LS) : s.regions c = frameReg c.R ::
    (([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++
      segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) := rfl

/-- **A byte of the frame is in no block the loop holds**, the segment's or its own. -/
theorem Held.frame_apart {d : DataMem} (H : Held c s d) {b : Region}
    (hb : b ∈ s.h.blocks ∨ b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : ¬ InRange b.1 b.2 p := by
  have hd := H.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  have hmem : b ∈ ([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++
      segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks := by
    rcases hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_segRegions hb))
    · exact List.mem_append_right _ hb
  exact not_inRange_of_apart' (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hmem))
    (List.rel_of_pairwise_cons hpw hmem) hp

/-- **A byte of the frame is data memory, not the runtime's.** -/
theorem Held.frame_mapped {d : DataMem} (H : Held c s d) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : (d.get? p).isSome ∧ ¬ s.σ.own p := by
  refine ⟨?_, H.notOwned p ⟨frameReg c.R, List.mem_append_left _ List.mem_cons_self, hp⟩⟩
  have := H.mapped (frameReg c.R) List.mem_cons_self _ hp
  rwa [base_off] at this

/-- A byte of a block the loop holds was the runtime's, unmapped or a start's block's. -/
theorem Acc.byte {m : MachineData} (h : Acc c a s eb m) {b : Region} (hb : b ∈ heldBlocks a s eb)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p := by
  rcases h.src b hb with hb0 | ho
  · exact .inr (.inr ⟨b, hb0, hp⟩)
  · have := (ho _ hp).1
    rwa [base_off] at this

omit [Kraken.Labels] in
/-- The segment's own cells depend only on its own ranges. -/
theorem ownCells_congr {g g' : ProverAsm.Model.Segments.Segment} (h : g.own = g'.own)
    {pg : Nat → BitVec 64} {n : Nat} {p : BitVec 64} (hp : OwnCells g pg n p) : OwnCells g' pg n p := by
  obtain ⟨k, hk, ho, hin⟩ := hp
  exact ⟨k, hk, by unfold segOwn at ho ⊢; rwa [← h], hin⟩

/-- **A step writes none of the bytes of the program's sites**, so they are where they were. -/
theorem Step.sites (hst : Step c s s' eb m m') (hon : On c s m) {q : BitVec 64} (hq : sitesFoot m'.dmem (BitVec.ofNat 64 c.ph.program.toNat) q) :
    sitesFoot m.dmem (BitVec.ofNat 64 c.ph.program.toNat) q := by
  refine sitesFoot_of_agree (fun p hp ↦ ?_) hq
  obtain ⟨hno, hreg, htb, hstk⟩ := hon.held.sites.2 p hp
  have hmap : ¬ (m.dmem.get? p).isNone := not_isNone_of_isSome (hon.held.sites.1.foot_mapped hp)
  have segR : ∀ {r : Region}, r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g → InRange r.1 r.2 p → False := fun hr hin ↦
    hreg ⟨_, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩
  have hold : ¬ (InRegions s.h.blocks p ∨ InRegions s.blocks p) := by
    rintro (⟨r, hr, hin⟩ | ⟨r, hr, hin⟩)
    · exact segR (mem_segRegions hr) hin
    · exact hreg ⟨r, List.mem_append_right _ hr, hin⟩
  refine hst.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with h | (⟨r, hr, hin⟩ | h | h | h) | h | h
  · exact hno h
  · exact hreg ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩
  · rcases h with hin | ⟨r, hr, hin⟩ | h
    · exact segR List.mem_cons_self hin
    · exact segR (mem_segRegions hr) hin
    · obtain ⟨r, hr, hin⟩ := ownCells_page hon.on.held h
      exact segR hr hin
  · rcases h with h | ⟨x, hx, b, hb, hin⟩
    · exact htb (.inl h)
    cases hs : s.tb with
    | some y => exact htb (.inr ⟨x, (hst.table (by rw [hs]; rfl)).symm.trans hx, b, hb, hin⟩)
    | none =>
      rcases hst.handed b (by simp [hs, hx, tableNew, hb]) with h | h
      · exact hold ((List.mem_append.1 h).imp (fun h ↦ ⟨b, h, hin⟩) fun h ↦ ⟨b, h, hin⟩)
      · rcases (handed_byte h hin).1 with h | h | h
        · exact hno h
        · exact hmap h
        · exact hold h
  · exact hstk (Nat.lt_of_lt_of_le h (by omega))
  · exact hold h
  · exact hmap h

/-- **A step of the loop extends the run since the entry**, the segment's own ranges the start's. -/
theorem Acc.step (h : Acc c a s [] m) (hon : On c s m) (hown : s.mem.seg.own = a.x0.2.2.1.own)
    (hst : Step c s s' eb m m') : Acc c a s' eb m' := by
  have hla0 := h.start.1
  have hbl0 := h.start.2.1
  have htn : ∀ {b : Region}, b ∈ tableNew a.tb0 s'.tb ↔
      b ∈ tableNew a.tb0 s.tb ∨ b ∈ tableNew s.tb s'.tb :=
    tableNew_trans h.table hst.table
  have hpos : ∀ b, b ∈ s.h.blocks ∨ b ∈ s.blocks → 0 < b.2 := by
    rintro b (hb | hb)
    · exact hon.on.held.pos b hb
    · exact hon.held.pos b hb
  have hheld : ∀ b, b ∈ s.h.blocks ∨ b ∈ s.blocks → b ∈ heldBlocks a s [] := by
    rintro b (hb | hb) <;> simp [heldBlocks, hb]
  -- A byte of the blocks the loop held was the runtime's, unmapped or a start's block's.
  have hblk : ∀ p, (InRegions s.h.blocks p ∨ InRegions s.blocks p) →
      a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p := by
    rintro p (⟨b, hb, hin⟩ | ⟨b, hb, hin⟩)
    · exact h.byte (hheld b (.inl hb)) hin
    · exact h.byte (hheld b (.inr hb)) hin
  -- A σ0-live block outside the start's blocks shares no byte with a block the loop holds.
  have hnot : ∀ b ∈ a.σ0.live, b ∉ a.bl0 → b ∈ heldBlocks a s [] → 0 < b.2 → False := by
    intro b hbl hb0 hb hp
    have h0 : InRange b.1 b.2 b.1 := by
      show (b.1 - b.1).toNat < b.2
      rw [BitVec.sub_self]; exact hp
    rcases h.src b hb with h' | ho
    · exact hb0 h'
    have := (ho 0 hp).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rcases this with ho' | hu | ⟨c', hc, hin⟩
    · exact hla0.1 b hbl 0 hp (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
    · have := (hla0.2.2 b hbl).1 0 hp
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact not_isNone_of_isSome this hu
    · have hne : b ≠ c' := fun e ↦ hb0 (e ▸ hc)
      exact not_inRange_of_apart' (hla0.2.2 b hbl).2.1 (hbl0 c' hc).2.2
        (apart_of_pairwise hla0.2.1 hbl (hbl0 c' hc).1 hne) h0 hin
  -- A new table block is none of the blocks the loop holds.
  have htab : ∀ b, b ∈ tableNew a.tb0 s.tb → ¬ (b ∈ s.h.blocks ∨ b ∈ s.blocks) := by
    intro b hbt hb1
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    have hap : Apart b.1 b.2 b.1 b.2 := by
      rcases hb1 with hb1 | hb1
      · exact (hon.on.held.offTable b (mem_segRegions hb1)).2 x hx b hbx
      · exact (hon.held.offTable b (List.mem_append_right _ hb1)).2 x hx b hbx
    have := hpos b hb1
    unfold Apart at hap; omega
  refine ⟨h.start, ?_, tableStep_trans h.table hst.table, ?_, ?_,
    fun e he ↦ h.empty e (hst.empty e he), h.hole.trans hst.hole, hst.g.trans h.g, fun q hq ↦ h.sites q (hst.sites hon hq), by
      rw [hst.taken.1]
      exact ⟨h.names.1, fun i hi j hj ↦ (hst.names i hi j hj).trans (h.names.2 i hi j hj)⟩⟩
  · -- memory
    refine frame_absorb (G' := fun p ↦ InRegions s.h.blocks p ∨ InRegions s.blocks p)
      (frame_mono' (Frame.trans h.frame hst.frame) (fun p hp ↦ ?_) (fun _ h ↦ h)) hblk
    rcases hp with (hp | hp | hp | hp) | (hp | (hp | hp | hp) | hp | hp)
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inl hp))
    · exact .inl (.inr (.inr (.inl (tableMem_mono hst.table hp))))
    · exact .inl (.inr (.inr (.inr hp)))
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inl (.inl hp)))
    · exact .inr (.inr (.inl hp))
    · exact .inl (.inr (.inl (.inr (ownCells_congr hown hp))))
    · exact .inl (.inr (.inr (.inl hp)))
    · exact .inl (.inr (.inr (.inr hp)))
  · -- the live blocks
    intro b
    rw [hst.live b, h.live b]
    simp only [heldBlocks, List.mem_append, List.not_mem_nil, or_false, htn]
    constructor
    · rintro (⟨(⟨hbl, hb0⟩ | hb1 | hbt), hn⟩ | (((hh' | hb') | ht1) | he))
      · exact .inl ⟨hbl, hb0⟩
      · exact absurd hb1 hn
      · exact .inr (.inr (.inl hbt))
      · exact .inr (.inl (.inl (.inl hh')))
      · exact .inr (.inl (.inl (.inr hb')))
      · exact .inr (.inr (.inr ht1))
      · exact .inr (.inl (.inr he))
    · rintro (⟨hbl, hb0⟩ | ((hh' | hb') | he) | (hbt | ht1))
      · by_cases hb1 : b ∈ s.h.blocks ∨ b ∈ s.blocks
        · exact (hnot b hbl hb0 (hheld b hb1) (hpos b hb1)).elim
        · exact .inl ⟨.inl ⟨hbl, hb0⟩, hb1⟩
      · exact .inr (.inl (.inl (.inl hh')))
      · exact .inr (.inl (.inl (.inr hb')))
      · exact .inr (.inr he)
      · exact .inl ⟨.inr (.inr hbt), htab b hbt⟩
      · exact .inr (.inl (.inr ht1))
  · -- where the blocks came from
    intro b hb
    have hstep : ∀ b ∈ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb,
        b ∈ a.bl0 ∨ ∀ i < b.2, Origin c a (b.1 + BitVec.ofNat 64 i) := by
      intro b hb
      rcases hst.handed b hb with hb1 | hd
      · rcases List.mem_append.mp hb1 with hb1 | hb1
        · exact h.src b (hheld b (.inl hb1))
        · exact h.src b (hheld b (.inr hb1))
      · refine .inr fun i hi ↦ ?_
        obtain ⟨hsrc, -, hsr⟩ := hd.2.2 i hi
        have hsrc0 : a.σ0.own (b.1 + BitVec.ofNat 64 i) ∨
            (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
            InRegions a.bl0 (b.1 + BitVec.ofNat 64 i) := by
          rcases hsrc with h' | h' | h'
          · exact h.frame.2.2.2.2.1 _ h'
          · exact or_assoc.1 (or_right_comm.1 (h.frame.none_at h'))
          · exact hblk _ h'
        refine ⟨hsrc0, fun hs0 ↦ ?_⟩
        have hfr := scratch_split hon.rsp h.start.2.2.1 h.start.2.2.2.1 hs0 hsr
        obtain ⟨hmap, hown'⟩ := hon.held.frame_mapped hfr
        rcases hsrc with h' | h' | (⟨b', hb', hin⟩ | ⟨b', hb', hin⟩)
        · exact hown' h'
        · exact not_isNone_of_isSome hmap h'
        · exact hon.held.frame_apart (.inl hb') hfr hin
        · exact hon.held.frame_apart (.inr hb') hfr hin
    simp only [heldBlocks, List.mem_append, htn] at hb
    rcases hb with ((hb | hb) | hb) | (hb | hb)
    · exact hstep b (by simp [hb])
    · exact hstep b (by simp [hb])
    · exact hstep b (by simp [hb])
    · exact h.src b (by simp [heldBlocks, hb])
    · exact hstep b (by simp [hb])

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
