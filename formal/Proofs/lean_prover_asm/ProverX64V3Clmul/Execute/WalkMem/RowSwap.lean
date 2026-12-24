module

public import ProverX64V3Clmul.Execute.WalkMem.RowHeld
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.RowChunk
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# A push that changes the rows' blocks (x86-64)

`On.of_rows` (`RowHeld.lean`) puts the loop back together after a push in place: the rows' blocks
the same. A push into a new chunk (`RowChunk.lean`) changes them: the runtime hands out the new
chunk and perhaps moves the chunks' `Vec`. `On.of_rowBlocks` is the loop after such a run: the
blocks `Ob` (the old `Vec`'s) leave, the blocks `N` (the new `Vec`'s, the chunk) come, each an old
one or fresh (each byte the runtime's, unmapped or `Ob`'s), the others `KB` stay; memory changed
where the runtime owned it, where it was unmapped, in `Ob`, on the callees' stack, in the handler's
spills (`OpScratch`), in the `RowSet` and in `N` (`hW`). The argument is `Held.of_call`'s
(`MemCall.lean`) for the rows' blocks: a fresh block is apart from every region with none of
those bytes (`Safe`, `apart_of_fresh`).

- `On.heldReads_safe`: a byte `Held` reads is data memory, not the runtime's, off the callees'
  stack.
- `frame_mono_fresh`: a run's `Frame` with its writes counted among the runtime's or
  unmapped bytes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Hints (TableMem inRange_off0 tableLabel tableBytes)
open ProverX64V3Clmul.Execute.SegWalk (mapped_byte)
open ProverX64V3Clmul.Execute.SegRun (linkBucket)
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverAsm.Model.Hints (babyTable)

public section

/-- **A run's frame, its writes among the runtime's bytes, unmapped ones, `W'` or `G'`.** -/
theorem frame_mono_fresh [Kraken.Labels] {rt : Runtime} {σ σ' : RtState}
    {W G W' G' : BitVec 64 → Prop} {m m' : MachineData} (h : KeccakGkr.Frame rt σ σ' W G m m')
    (hW : ∀ p, W p → σ.own p ∨ W' p ∨ G' p ∨ (m.dmem.get? p).isNone) (hG : ∀ p, G p → G' p) :
    KeccakGkr.Frame rt σ σ' W' G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact hW p h
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

section
variable [Host] {c : Ctx} {s : LS}

/-- The callees' stack below `R` does not wrap. -/
theorem On.stack_noWrap {L : Nat} {m : MachineData} (h : On c s L m) :
    NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) ∧
      (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
  obtain ⟨hS, hR⟩ := h.stackN
  have e := toNat_sub_of_le hS
  refine ⟨?_, e⟩
  unfold NoWrap; rw [e]; omega

/-- **A frame slot is off the callees' stack**: it is at `R` or above. -/
theorem On.slot_not_stack {L : Nat} {m : MachineData} (h : On c s L m) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  obtain ⟨hS, hR⟩ := h.stackN
  obtain ⟨-, e⟩ := h.stack_noWrap
  have hfb : frameBytes = 2696 := rfl
  have hn : 0 < n := by unfold InRange at hp; omega
  have e1 : (c.slot o).toNat = c.R.toNat + o := by
    unfold Ctx.slot; exact toNat_add_of_lt (a := c.R) (i := o) (by omega)
  rw [KeccakGkr.inRange_num (n := n) e1 (by omega)] at hp
  rw [KeccakGkr.inRange_num (n := c.S + 8) e (by omega)]
  omega

/-- **A byte `Held` reads is safe**: data memory, not the runtime's, off the callees' stack. -/
theorem On.heldReads_safe {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : HeldReads c s p) :
    (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
  have H := h.held
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hnwS16 : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    unfold NoWrap; rw [hN1]; omega
  have hst16 : ∀ {q : BitVec 64}, InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) q →
      InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) q := inRange_mono (by omega)
  -- A byte of a region of the loop's, its region besides the frame.
  have ofReg : ∀ {r : Region}, r ∈ s.regions c → Mapped m.dmem r.1 r.2 →
      r ∈ s.blocks ++ c.fixedRegs.tail → InRange r.1 r.2 p →
      (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
        ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p :=
    fun hr hm hst hp ↦ ⟨mapped_byte hm hp, H.notOwned p ⟨_, hr, hp⟩,
      not_inRange_of_apart (H.stack.1 _ hst) (H.disj.1 _ hr) hnwS hp⟩
  have ofFixed : ∀ {r : Region}, r ∈ c.fixedRegs.tail → InRange r.1 r.2 p →
      (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
        ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := fun hr hp ↦
    have hrF : _ ∈ c.fixedRegs := List.mem_of_mem_tail hr
    ofReg (List.mem_append_left _ hrF) (H.mapped _ hrF) (List.mem_append_right _ hr) hp
  have ofBlock : InRegions s.blocks p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := fun ⟨b, hb, hpb⟩ ↦
    ofReg (List.mem_append_right _ hb) (H.live b hb).2.1 (List.mem_append_left _ hb) hpb
  have ofSlot : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → InRange (c.slot o) n p →
      (m.dmem.get? p).isSome ∧ ¬ s.σ.own p ∧
        ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := fun hle hp ↦
    let hf := H.frame_mapped (c.slot_in_frame hle hp)
    ⟨hf.1, hf.2, h.slot_not_stack hle hp⟩
  -- The links' bytes, in their block once allocated.
  have hlinks : s.hm.t.mask ≠ 0 →
      (InRange s.hm.ctrl (s.hm.t.mask + 16) p ∨ ∃ i ≤ s.hm.t.mask,
        InRange (linkBucket s.hm.ctrl i) 32 p) → InRegions s.blocks p := fun hm hq ↦ by
    have hin : ∀ r ∈ HashTable.block 32 s.hm.ctrl s.hm.t.mask, r ∈ s.blocks := fun r hr ↦
      LS.mem_blocks.1 (by simp only [MemHdrs.blocks, List.mem_append]; exact .inl (.inl (.inl (.inr hr))))
    exact inRegions_mono hin (links_inBlock hm
      (fun r hr ↦ H.disj.1 r (List.mem_append_right _ (hin r hr))) hq)
  have hempty : s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧
      BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) ∧ NotOwned s.σ [(s.hm.ctrl, 16)] := by
    intro hm0
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, hbt, hown, -, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    exact ⟨hnw, hbt, hown⟩
  have hMem : (c.ma, memBytes) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
  rcases hp with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | ⟨i, hi, hfull, h1⟩ | h1 | h1 | ⟨q, hq, h1⟩ |
    ⟨q, hq, h1⟩
  · exact ofSlot (o := 92) (by decide) h1
  · exact ofSlot (o := 956) (by decide) h1
  · exact ofSlot (o := 1488) (n := 192) (by decide) h1
  · refine ofFixed hMem ?_
    rcases h1 with h1 | h1
    · exact inRange_mono (by decide : 744 ≤ memBytes) h1
    · exact Hints.inRange_sub (o := 760) (N := 4) (M := memBytes) (by decide) h1
  · exact ofFixed (r := (c.ra, SegRun.runBytes)) (by simp [Ctx.fixedRegs]) h1
  · exact ofFixed (r := (c.la, 24)) (by simp [Ctx.fixedRegs]) h1
  · exact ofBlock h1
  · by_cases hm0 : s.hm.t.mask = 0
    · obtain ⟨hnw, hbt, hown⟩ := hempty hm0
      rw [hm0, Nat.zero_add] at h1
      exact ⟨mapped_byte (fun i hi ↦ by rw [hbt i (by simpa using hi)]; rfl) h1,
        hown p ⟨_, List.mem_cons_self, h1⟩,
        not_inRange_of_apart (H.stack.2.1 hm0) hnw hnwS h1⟩
    · exact ofBlock (hlinks hm0 (.inl h1))
  · by_cases hm0 : s.hm.t.mask = 0
    · -- The empty table's one bucket is `EMPTY` (`0xFF`), not full.
      obtain ⟨-, hbt, -⟩ := hempty hm0
      have hc := H.mem.mem.links.hdr.ctrlBytes 0 (by omega)
      have hb := hbt 0 (by simp)
      rw [hb] at hc
      obtain rfl : i = 0 := by omega
      rw [← Option.some_inj.mp hc] at hfull
      exact absurd hfull (by decide)
    · exact ofBlock (hlinks hm0 (.inr ⟨i, hi, h1⟩))
  · obtain ⟨hno, hmap, -, hnS⟩ := H.readsOk p h1
    exact ⟨hmap, hno, fun hs ↦ hnS (hst16 hs)⟩
  · have hT0 := h.tableOff
    unfold Hints.TableOffStack Hints.TableBlocksOffStack at hT0
    rw [h.rsp] at hT0
    rcases h1 with hT | ⟨x, hx, b, hb, hpb⟩
    · exact ⟨mapped_byte H.table.1 hT, H.table.2.2.1 p ⟨_, List.mem_cons_self, hT⟩,
        fun hs ↦ not_inRange_of_apart hT0.1 H.table.2.1 hnwS16 hT (hst16 hs)⟩
    · have ht := H.table
      unfold Hints.DlogTableAt at ht
      rw [hx] at ht
      obtain ⟨hlive, hmb, hnwb⟩ := ht.2.2.2.2.2.2.2.1 b hb
      obtain ⟨i, hi, rfl⟩ := inRange_byte hpb
      exact ⟨mapped_byte hmb hpb, h.rt.2.2.1.1 b hlive i hi,
        fun hs ↦ not_inRange_of_apart (hT0.2 x hx b hb) hnwb hnwS16 hpb (hst16 hs)⟩
  · obtain ⟨hmq, hnwq, hoq⟩ := H.roOk q hq
    exact ⟨mapped_byte hmq h1, of_byte (P := fun p ↦ ¬ s.σ.own p) hoq h1,
      not_inRange_of_apart (H.stack.2.2 q hq) hnwq hnwS h1⟩
  · obtain ⟨hnwq, hoq, -, -, hstq⟩ := H.errConsts.2 q hq
    exact ⟨mapped_byte (errBytesAt_mapped H.errConsts.1 hq) h1,
      of_byte (P := fun p ↦ ¬ s.σ.own p) hoq h1, not_inRange_of_apart hstq hnwq hnwS h1⟩

/-- **A frame local of the handler's** (`slotBytes`, `iterBytes`): a frame byte at `R` or above,
off the `RowSet`. -/
theorem On.local_facts {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p) :
    InRange (c.R - 8#64) frameBytes p ∧ ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∧
      ¬ InRange c.rows 192 p := by
  have hnwF := h.frame_noWrap
  obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnwF (by
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr (.inl hp))
  have hle := localRanges_le false r hr
  have h8 : ∀ r ∈ localRanges false, 8 ≤ r.1 := by decide
  have hmiss : ∀ r ∈ localRanges false, r.1 + r.2 ≤ 1496 ∨ 1688 ≤ r.1 := by decide
  have h8r := h8 r hr
  have hmr := hmiss r hr
  obtain ⟨hS, hRtop⟩ := h.stackN
  obtain ⟨-, e⟩ := h.stack_noWrap
  have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hfb : frameBytes = 2696 := rfl
  refine ⟨?_, ?_, fun hrw ↦ ?_⟩
  · unfold NoWrap at hnwF
    rw [inRange_iff hnwF]
    omega
  · rw [KeccakGkr.inRange_num (n := c.S + 8) e (by omega)]
    omega
  · have := rows_frame (c := c) hnwF hrw
    omega

/-- **The loop after a run that swaps some of the rows' blocks** (see the module's docstring): the
loop holds `s` with the runtime at `σ'`, the step `e` appended and the rows `rh'`, a `Step` from
`m` handing nothing out, the handler's locals kept. -/
theorem On.of_rowBlocks {L : Nat} {m m' : MachineData} (h : On c s L m) {σ' : RtState}
    {W : BitVec 64 → Prop} {Ob N KB : List Region}
    (hF : KeccakGkr.Frame c.rt s.σ σ' W (InRegions Ob) m m')
    (hW : ∀ p, W p → InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
      InRange c.rows 192 p ∨ InRegions N p)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) {rh' : List RowsHdr}
    {e : ProverAsm.Model.Trace.Emit}
    (hrp : RowsPushed m.dmem m'.dmem c.rows s.rh rh' (esCnt s.es) (esBc s.es) e)
    (hB : s.blocks.Perm (Ob ++ KB))
    (hB' : ({ s with σ := σ', es := s.es ++ [e], rh := rh' } : LS).blocks.Perm (N ++ KB))
    (hObR : ∀ b ∈ Ob, b ∈ rowSetBlocks s.rh) (hls : LiveSwap s.σ σ' Ob N)
    (hfresh : ∀ b ∈ N, b ∈ Ob ∨ ∀ i < b.2, s.σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions Ob (b.1 + BitVec.ofNat 64 i))
    (hNm : ∀ b ∈ N, Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2)
    (hNd : N.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hNS : ∀ b ∈ N, Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)) :
    On c { s with σ := σ', es := s.es ++ [e], rh := rh' } L m' ∧
      Step c s { s with σ := σ', es := s.es ++ [e], rh := rh' } [] m m' ∧ KeepsLocals c false m m' := by
  have H := h.held
  obtain ⟨hk, hinv', hla', hso, hown, hgs'⟩ := id hF
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  -- The regions: the fixed ones, the leaving blocks `Ob`, the new `N`, the kept `KB`.
  have hRP : (s.regions c).Perm (c.fixedRegs ++ (Ob ++ KB)) := hB.append_left c.fixedRegs
  obtain ⟨hpF, hpOK, hcF⟩ := List.pairwise_append.1 ((hRP.pairwise_iff hsym).1 H.disj.2)
  obtain ⟨-, hpK, hcOK⟩ := List.pairwise_append.1 hpOK
  have memOld : ∀ {r : Region}, r ∈ c.fixedRegs ∨ r ∈ Ob ∨ r ∈ KB → r ∈ s.regions c :=
    fun hr ↦ hRP.mem_iff.2 (by simpa only [List.mem_append] using hr)
  have memNew : ∀ r, r ∈ ({ s with σ := σ', es := s.es ++ [e], rh := rh' } : LS).regions c ↔
      r ∈ c.fixedRegs ∨ r ∈ N ∨ r ∈ KB := fun r ↦
    ((hB'.append_left c.fixedRegs).mem_iff).trans (by simp only [List.mem_append])
  have hKBb : ∀ {r : Region}, r ∈ KB → r ∈ s.blocks := fun hr ↦ hB.mem_iff.2 (List.mem_append_right _ hr)
  have hObb : ∀ {r : Region}, r ∈ Ob → r ∈ s.blocks := fun hr ↦ hB.mem_iff.2 (List.mem_append_left _ hr)
  have hnwR : ∀ {r : Region}, r ∈ s.regions c → NoWrap r.1 r.2 := fun hr ↦ H.disj.1 _ hr
  have hFrF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  -- `Ob` apart from the kept regions.
  have apOK : ∀ a ∈ Ob, ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Apart a.1 a.2 r.1 r.2 := by
    intro a ha r hr
    rcases hr with hr | hr
    · exact (hcF r hr a (List.mem_append_left _ ha)).symm
    · exact hcOK a ha r hr
  have hKnotOb : ∀ {r : Region}, r ∈ KB → r ∉ Ob := fun {r} hr hro ↦ by
    have := apOK r hro r (.inr hr)
    have := H.pos r (hKBb hr)
    unfold Apart at *
    omega
  -- The kept regions are safe: no byte the runtime's, unmapped or `Ob`'s.
  have safeK : ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Safe s.σ m.dmem (InRegions Ob) r := by
    intro r hr
    have hrR : r ∈ s.regions c := memOld (hr.elim .inl (fun h ↦ .inr (.inr h)))
    have hpm : 0 < r.2 ∧ Mapped m.dmem r.1 r.2 := by
      rcases hr with hr | hr
      · exact ⟨c.fixedRegs_pos r hr, H.mapped r hr⟩
      · exact ⟨H.pos r (hKBb hr), (H.live r (hKBb hr)).2.1⟩
    refine ⟨hnwR hrR, hpm.1, fun q hq ↦ ⟨mapped_byte hpm.2 hq, H.notOwned q ⟨r, hrR, hq⟩,
      fun ⟨a, ha, hqa⟩ ↦ not_inRange_of_apart (apOK a ha r hr) (hnwR (memOld (.inr (.inl ha))))
        (hnwR hrR) hqa hq⟩⟩
  -- A safe byte is in no new block.
  have hNfresh : ∀ q, (m.dmem.get? q).isSome → ¬ s.σ.own q → ¬ InRegions Ob q → ¬ InRegions N q := by
    rintro q hm ho hO ⟨b, hb, hqb⟩
    rcases hfresh b hb with hbO | hf
    · exact hO ⟨b, hbO, hqb⟩
    · rcases of_byte (P := fun q ↦ s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions Ob q) hf hqb with
        h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm h'
      · exact hO h'
  -- A new block is apart from a safe region.
  have apSafe : ∀ b ∈ N, ∀ r : Region, Safe s.σ m.dmem (InRegions Ob) r →
      (∀ a ∈ Ob, Apart a.1 a.2 r.1 r.2) → Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr hO
    rcases hfresh b hb with hbO | hf
    · exact hO b hbO
    · exact apart_of_fresh hf (hNm b hb).2.2 hr
  have apNK : ∀ b ∈ N, ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Apart b.1 b.2 r.1 r.2 :=
    fun b hb r hr ↦ apSafe b hb r (safeK r hr) fun a ha ↦ apOK a ha r hr
  -- **What the run keeps**: a safe byte off the callees' stack, the spills and the `RowSet`.
  have keep : ∀ p, (m.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions Ob p →
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p → ¬ OpScratch c s p →
      ¬ InRange c.rows 192 p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro p hm ho hO hst hop hrw
    refine ⟨hso p fun h' ↦ ?_, fun h' ↦ ?_⟩
    · rcases h' with h' | h' | h' | h'
      · exact ho h'
      · rcases hW p h' with h'' | h'' | h'' | h''
        · exact hst h''
        · exact hop h''
        · exact hrw h''
        · exact hNfresh p hm ho hO h''
      · exact hO h'
      · exact not_isNone_of_isSome hm h'
    · rcases hown p h' with h'' | h'' | h''
      · exact ho h''
      · exact not_isNone_of_isSome hm h''
      · exact hO h''
  -- The runtime takes no safe byte.
  have notOwn' : ∀ p, (m.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions Ob p → ¬ σ'.own p :=
    fun p hm ho hO h' ↦ by
      rcases hown p h' with h'' | h'' | h''
      · exact ho h''
      · exact not_isNone_of_isSome hm h''
      · exact hO h''
  -- A region apart from the loop's regions and the callees' stack, of safe bytes, is kept.
  have keepR : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      (∀ p, InRange a n p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p) →
      (∀ r ∈ s.regions c, Apart a n r.1 r.2) →
      Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro a n hnw hb hap hst p hp
    have hF0 : ¬ InRange (c.R - 8#64) frameBytes p :=
      not_inRange_of_apart (hap _ (memOld (.inl hFrF))) hnw hnwF hp
    exact keep p (hb p hp).1 (hb p hp).2
      (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hap r (memOld (.inr (.inl hr)))) hnw
        (hnwR (memOld (.inr (.inl hr)))) hp hpr)
      (not_inRange_of_apart hst hnw hnwS hp) (fun hop ↦ hF0 hop.1)
      (fun hrw ↦ hF0 (rows_frame (c := c) hnwF hrw).1)
  -- What `Held` reads off the push's bytes is kept.
  have agR : ∀ p, HeldReads c s p → (RowW c s p → False) → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hw
    obtain ⟨hm, ho, hst⟩ := h.heldReads_safe hp
    exact (keep p hm ho (fun ⟨b, hb, hpb⟩ ↦ hw (.inr ⟨b, hObR b hb, hpb⟩)) hst
      (fun hop ↦ hop.2.1 hp) (fun hrw ↦ hw (.inl hrw))).1
  -- A fixed region but the frame, and a block's byte off the push's, are kept.
  have keepF : ∀ {r : Region}, r ∈ c.fixedRegs.tail → ∀ p, InRange r.1 r.2 p →
      m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro r hr p hp
    have hrF : r ∈ c.fixedRegs := List.mem_of_mem_tail hr
    obtain ⟨hm, ho, -⟩ := (safeK r (.inl hrF)).2.2 p hp
    have hF0 : ¬ InRange (c.R - 8#64) frameBytes p := fun hf ↦
      not_inRange_of_apart ((List.pairwise_cons.1 hpF).1 r hr) hnwF (h.fixed_noWrap hrF) hf hp
    exact keep p hm ho (fun ⟨b, hb, hpb⟩ ↦ H.fixed_not_block hrF hp ⟨b, hObb hb, hpb⟩)
      (not_inRange_of_apart (H.stack.1 r (List.mem_append_right _ hr)) (hnwR (memOld (.inl hrF)))
        hnwS hp) (fun hop ↦ hF0 hop.1) (fun hrw ↦ hF0 (rows_frame (c := c) hnwF hrw).1)
  have off := fun {p : BitVec 64} (h : RowW c s p) ↦ H.rowW_off h
  -- A byte of a block off the push's bytes is kept.
  have keepB : ∀ p, InRegions s.blocks p → ¬ RowW c s p →
      m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    rintro p ⟨b, hb, hpb⟩ hw
    have hbR : b ∈ s.regions c := List.mem_append_right _ hb
    have hF0 : ¬ InRange (c.R - 8#64) frameBytes p := fun hf ↦ H.frame_not_block hf ⟨b, hb, hpb⟩
    exact keep p (mapped_byte (H.live b hb).2.1 hpb) (H.notOwned p ⟨b, hbR, hpb⟩)
      (fun ⟨a, ha, hpa⟩ ↦ hw (.inr ⟨a, hObR a ha, hpa⟩))
      (not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hb)) (hnwR hbR) hnwS hpb)
      (fun hop ↦ hF0 hop.1) (fun hrw ↦ hw (.inl hrw))
  -- The handler's locals are kept.
  have keepL : ∀ p, slotBytes c p ∨ iterBytes c p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨hf, hst, hrw⟩ := h.local_facts hp
    obtain ⟨hm, ho⟩ := H.frame_mapped hf
    exact (keep p hm ho (fun ⟨b, hb, hpb⟩ ↦ H.frame_not_block hf ⟨b, hObb hb, hpb⟩) hst
      (fun hop ↦ hop.2.2 (hp.elim .inl (fun h ↦ .inr h))) hrw).1
  -- **The objects.**
  obtain ⟨n, -, hrs', -⟩ := id hrp
  have hlanes : LanesPushed m.dmem m'.dmem c.la s.hk s.hk s.ks s.ks :=
    .inl ⟨rfl, rfl, fun p hp ↦ by
      rcases hp with hp | ⟨y, hy, hpy⟩
      · exact agR p (.inr (.inr (.inr (.inr (.inr (.inl hp)))))) fun hw ↦ (off hw).2.2.2.1 hp
      · exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨y, LS.mem_blocks.2.2.2.2 hy, hpy⟩))))))) fun hw ↦
          (off hw).2.2.2.2.1 ⟨y, by simp [hy], hpy⟩⟩
  have hheld := c.K.held_push _ _ _ _ _ _ _ _ _ _ _ _ H.held hrp hlanes
  have hMemR : ∀ p, InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p →
      m'.dmem.get? p = m.dmem.get? p := by
    rintro p ⟨r, hr, hp⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (keepF (by simp [Ctx.fixedRegs]) p hp).1
    · exact (keepB p ⟨r, LS.mem_blocks.1 hr, hp⟩ fun hw ↦ (off hw).1 ⟨r, List.mem_cons_of_mem _ hr, hp⟩).1
  have hM : MemFullAt m'.dmem c.ma s.hm s.mem := by
    refine MemFullAt.of_agree H.mem (fun hm0 ↦ ?_)
      (ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨_, List.mem_cons_self, hp⟩))
      (fun r hr ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨r, List.mem_cons_of_mem _ hr, hp⟩))
      (fun hm0 ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp)))))))))
          fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hp⟩))
    have hmask := H.mem.mem.links.hdr.mask
    rw [show c.ma + 696#64 + 8#64 = c.ma + 704#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.1
  have hreads : ∀ p, c.K.reads p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.1 hp
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))))
      fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.1 hp
  have herr : ∀ p, InRegions errConstRegions p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))))))
      fun hw ↦ by
        rcases hw with hw | ⟨b, hb, hpb⟩
        · exact H.err_off (List.mem_append_left _ List.mem_cons_self) (rows_frame hnwF hw).1 hp
        · exact H.err_off (List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb)) hpb hp
  have hother : ∀ p, InRegions (s.hs.block 40 ++ s.hc.block 4 ++ s.hk.block lanesBytes) p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    obtain ⟨y, hy, hpy⟩ := hp
    have hyB : y ∈ s.blocks := by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact LS.mem_blocks.2.1 hy
      · exact LS.mem_blocks.2.2.1 hy
      · exact LS.mem_blocks.2.2.2.2 hy
    exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, hyB, hpy⟩))))))) fun hw ↦
      (off hw).2.2.2.2.1 ⟨y, hy, hpy⟩
  have htaken : TakenAt c s m'.dmem := takenAt_of_agree H.taken fun p hp ↦ by
    rcases hp with ⟨y, hy, hpy⟩ | ⟨y, hy, hpy⟩ | hp
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hreads p hp
  -- The safe regions: `TABLE`, its blocks, the constants, the read-only data, the empty group.
  have hOR : ∀ {a : Region}, a ∈ Ob → a ∈ s.regions c := fun ha ↦ memOld (.inr (.inl ha))
  have notOb : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → (∀ r ∈ s.regions c, Apart r.1 r.2 a n) →
      ∀ p, InRange a n p → ¬ InRegions Ob p := fun hnw hap p hp ⟨r, hr, hpr⟩ ↦
    not_inRange_of_apart (hap r (hOR hr)) (hnwR (hOR hr)) hnw hpr hp
  have hsafeT : Safe s.σ m.dmem (InRegions Ob) (addrOf tableLabel, tableBytes) :=
    ⟨H.table.2.1, by dsimp only; decide, fun q hq ↦ ⟨mapped_byte H.table.1 hq,
      H.table.2.2.1 q ⟨_, List.mem_cons_self, hq⟩,
      notOb H.table.2.1 (fun r hr ↦ (H.offTable r hr).1) q hq⟩⟩
  have tbFacts : ∀ x, s.tb = some x → ∀ b ∈ x.blocks babyTable,
      b ∈ s.σ.live ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
    intro x hx b hb
    have ht := H.table
    unfold Hints.DlogTableAt at ht
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.1 b hb
  -- `TABLE`'s blocks, if built, stay live: none is one of `Ob`, which are not empty.
  have tbLive : ∀ x, s.tb = some x → ∀ b ∈ x.blocks babyTable, b ∈ σ'.live := by
    intro x hx b hb
    refine (hls b).2 (.inl ⟨(tbFacts x hx b hb).1, fun hbO ↦ ?_⟩)
    have h1 := (H.offTable b (hOR hbO)).2 x hx b hb
    have h2 := H.pos b (hObb hbO)
    unfold Apart at h1
    omega
  have liveAp : ∀ a ∈ σ'.live, ∀ b ∈ σ'.live, a ≠ b → Apart a.1 a.2 b.1 b.2 :=
    haveI : Std.Symm (fun x y : BitVec 64 × Nat ↦ Apart x.1 x.2 y.1 y.2) := ⟨fun _ _ h ↦ Or.symm h⟩
    fun a ha b hb hne ↦ hla'.2.1.forall ha hb hne
  obtain ⟨hcs0, hvt0, hvo0, hcot⟩ := h.consts
  have constFacts : ∀ q ∈ constRegs, NoWrap q.1 q.2 ∧ 0 < q.2 ∧
      (∀ p, InRange q.1 q.2 p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p) ∧
      (∀ r ∈ s.regions c, Apart q.1 q.2 r.1 r.2) ∧
      Apart q.1 q.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    intro q hq
    have hst : ∀ {a : BitVec 64} {n : Nat},
        Apart a n (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) →
        Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := fun hap ↦ by
      rw [h.rsp] at hap; unfold Apart at hap ⊢; omega
    simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with ⟨l, hl, rfl⟩ | rfl | rfl
    · obtain ⟨hb, -, hnw, hap, hown⟩ := hcs0.1 l hl
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (fun i hi ↦ by
          rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).1 l hl, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hcs0.2.2
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (SegWalk.frob_mapped hcs0.2.1) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).2, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hvo0
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte hvt0.1.1 hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ H.vtable r hr, hst hap⟩
  have hsafeC : ∀ q ∈ constRegs, Safe s.σ m.dmem (InRegions Ob) q := fun q hq ↦
    let f := constFacts q hq
    ⟨f.1, f.2.1, fun p hp ↦ ⟨(f.2.2.1 p hp).1, (f.2.2.1 p hp).2,
      notOb f.1 (fun r hr ↦ (f.2.2.2.1 r hr).symm) p hp⟩⟩
  have hapC : ∀ q ∈ constRegs, ∀ a ∈ Ob, Apart a.1 a.2 q.1 q.2 := fun q hq a ha ↦
    ((constFacts q hq).2.2.2.1 a (hOR ha)).symm
  have keepC : ∀ q ∈ constRegs, ∀ p, InRange q.1 q.2 p →
      m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := fun q hq ↦
    let f := constFacts q hq
    keepR f.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have hLk : ∀ l ∈ Hints.lookupLabels, ((addrOf l, 16) : Region) ∈ constRegs := fun l hl ↦ by
    simp only [constRegs, List.mem_append, List.mem_map]; exact .inl ⟨l, hl, rfl⟩
  have hFr : ((addrOf Field.Inv.frobLabel, 6144) : Region) ∈ constRegs := by simp [constRegs]
  have hVt : ((addrOf Hints.vtableLabel + 32#64, 8) : Region) ∈ constRegs := by simp [constRegs]
  have hsafeRo : ∀ q ∈ roData, Safe s.σ m.dmem (InRegions Ob) q := by
    intro q hq
    obtain ⟨hm, hnwq, hno⟩ := H.roOk q hq
    exact ⟨hnwq, roData_pos q hq, fun p hp ↦ ⟨mapped_byte hm hp,
      of_byte (P := fun q ↦ ¬ s.σ.own q) hno hp, notOb hnwq (fun r hr ↦ H.ro r hr q hq) p hp⟩⟩
  have hsafeErr : ∀ q ∈ errConstRegions, Safe s.σ m.dmem (InRegions Ob) q := by
    intro q hq
    obtain ⟨hnwq, hno, hap, -⟩ := H.errConsts.2 q hq
    exact ⟨hnwq, errConstRegions_pos q hq, fun p hp ↦ ⟨mapped_byte (errBytesAt_mapped H.errConsts.1 hq) hp,
      of_byte (P := fun q ↦ ¬ s.σ.own q) hno hp, notOb hnwq hap p hp⟩⟩
  -- The new blocks, live in the runtime's new state, none of their bytes its.
  have hNlive : ∀ b ∈ N, b ∈ σ'.live := fun b hb ↦ (hls b).2 (.inr hb)
  have hNown : ∀ b ∈ N, ∀ p, InRange b.1 b.2 p → ¬ σ'.own p := fun b hb p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_byte hp
    exact hla'.1 b (hNlive b hb) i hi
  have hKlive : ∀ b ∈ KB, b ∈ σ'.live := fun b hb ↦
    (hls b).2 (.inl ⟨(H.live b (hKBb hb)).1, hKnotOb hb⟩)
  -- `Held` after the run.
  have hemp : EmptyGroupOk σ' m'.dmem c.ma
      (({ s with σ := σ', es := s.es ++ [e], rh := rh' } : LS).regions c) := fun ctrl h1 h2 ↦ by
    have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hmask0 := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask0
    obtain ⟨hnw, hbt, hown0, hgot, hap⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask0
    subst hc
    have hin : ∀ i < 16, InRange s.hm.ctrl 16 (s.hm.ctrl + BitVec.ofNat 64 i) :=
      fun i hi ↦ inRange_off0 hi
    have hsafeE : Safe s.σ m.dmem (InRegions Ob) (s.hm.ctrl, 16) :=
      ⟨hnw, by dsimp only; decide, fun q hq ↦ ⟨mapped_byte (fun i hi ↦ by rw [hbt i (by simpa using hi)]; rfl) hq,
        hown0 q ⟨_, List.mem_cons_self, hq⟩,
        notOb hnw (fun r hr ↦ (hap r hr).symm) q hq⟩⟩
    refine ⟨hnw, ProverX64V3Clmul.Hints.BytesAt.of_agree hbt fun i hi ↦
      agR _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
        rw [hm0]; exact hin i (by simpa using hi)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hin i (by simpa using hi)⟩,
      fun q hq ↦ ?_, hgot, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hq⟩ := hq
      rw [List.mem_singleton.1 hr] at hq
      obtain ⟨a1, a2, a3⟩ := hsafeE.2.2 q hq
      exact notOwn' q a1 a2 a3
    · rcases (memNew r).1 hr with hr | hr | hr
      · exact hap r (memOld (.inl hr))
      · exact (apSafe r hr _ hsafeE fun a ha ↦ (hap a (hOR ha)).symm).symm
      · exact hap r (memOld (.inr (.inr hr)))
  have htab0 : Hints.DlogTableAt s.σ m'.dmem s.tb := by
    have hrT : ∀ p, TableMem s.tb p → HeldReads c s p := fun p hp ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))
    exact ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.table hk fun p hp ↦
      agR p (hrT p hp) fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.1 hp
  have hheld' : Held c { s with σ := σ', es := s.es ++ [e], rh := rh' } m'.dmem := by
    refine
      { mem := hM
        fp := wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ agR p (.inl hp) fun hw ↦
          (off hw).2.2.2.2.2.1 hp
        nextFree := wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦
          agR p (.inr (.inl hp)) fun hw ↦ (off hw).2.2.2.2.2.2.1 hp
        taken := htaken
        rows := hrs'
        lanes := Hints.VecHdrAt.of_agree H.lanes fun p hp ↦
          agR p (.inr (.inr (.inr (.inr (.inr (.inl hp)))))) fun hw ↦ (off hw).2.2.2.1 hp
        held := hheld
        places := runTaken_of_agree H.places fun p hp ↦
          agR p (.inr (.inr (.inr (.inr (.inl hp))))) fun hw ↦ (off hw).2.2.1 hp
        shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
        prog := wordAt_of_agree0 H.prog (le_refl _) fun p hp ↦ hMemR p ⟨(c.ma, memBytes),
          List.mem_cons_self, Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp⟩
        table := DlogTableAt.of_rt htab0
          (fun p ⟨r, hr, hp⟩ ↦ by
            rw [List.mem_singleton.1 hr] at hp
            let f := hsafeT.2.2 p hp; exact notOwn' p f.1 f.2.1 f.2.2)
          fun x hx b hb ↦ tbLive x hx b hb
        live := fun b hb ↦ by
          rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
          · exact ⟨hNlive b hb, (hNm b hb).1, (hNm b hb).2.1⟩
          · exact ⟨hKlive b hb, fun i hi ↦ hk _ ((H.live b (hKBb hb)).2.1 i hi),
              (H.live b (hKBb hb)).2.2⟩
        mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
        disj := ⟨fun r hr ↦ ((memNew r).1 hr).elim (fun hr ↦ hnwR (memOld (.inl hr)))
            fun hr ↦ hr.elim (fun hr ↦ (hNm r hr).2.1) fun hr ↦ hnwR (memOld (.inr (.inr hr))),
          ((hB'.append_left c.fixedRegs).pairwise_iff hsym).2 (List.pairwise_append.2 ⟨hpF,
            List.pairwise_append.2 ⟨hNd, hpK, fun a ha b hb ↦ apNK a ha b (.inr hb)⟩,
            fun a ha b hb ↦ (List.mem_append.1 hb).elim (fun hb ↦ (apNK b hb a (.inl ha)).symm)
              fun hb ↦ hcF a ha b (List.mem_append_right _ hb)⟩)⟩
        notOwned := fun p ⟨r, hr, hp⟩ ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · obtain ⟨a1, a2, a3⟩ := (safeK r (.inl hr)).2.2 p hp
            exact notOwn' p a1 a2 a3
          · exact hNown r hr p hp
          · obtain ⟨a1, a2, a3⟩ := (safeK r (.inr hr)).2.2 p hp
            exact notOwn' p a1 a2 a3
        got := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.got r (memOld (.inl hr))
          · rcases hfresh r hr with hrO | hf
            · exact H.got r (hOR hrO)
            · intro l hl i hi hin
              obtain ⟨hw, -, hno⟩ := h.rt.2.2.2.2.1.1 l hl
              exact hNfresh _ (hw.1 i hi) (hno i hi)
                (fun ⟨a, ha, hqa⟩ ↦ H.got a (hOR ha) l hl i hi hqa) ⟨r, hr, hin⟩
          · exact H.got r (memOld (.inr (.inr hr)))
        offTable := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.offTable r (memOld (.inl hr))
          · refine ⟨apSafe r hr _ hsafeT fun a ha ↦ (H.offTable a (hOR ha)).1, fun x hx b hb ↦ ?_⟩
            rcases hfresh r hr with hrO | hf
            · exact (H.offTable r (hOR hrO)).2 x hx b hb
            · -- A fresh block is not one of `TABLE`'s, so the live blocks' apartness holds.
              obtain ⟨hlive, hmb, hnwb⟩ := tbFacts x hx b hb
              by_cases hrb : r = b
              · subst hrb
                have h0 := (hNm r hr).2.2
                exfalso
                rcases hf 0 h0 with h' | h' | ⟨a, ha, hpa⟩
                · exact h.rt.2.2.1.1 r hlive 0 h0 h'
                · exact not_isNone_of_isSome (hmb 0 h0) h'
                · exact not_inRange_of_apart ((H.offTable a (hOR ha)).2 x hx r hb) (hnwR (hOR ha))
                    hnwb hpa (inRange_off0 h0)
              · exact liveAp r (hNlive r hr) b (tbLive x hx b hb) hrb
          · exact H.offTable r (memOld (.inr (.inr hr)))
        consts := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.consts r (memOld (.inl hr))
          · exact ⟨fun l hl ↦ (apSafe r hr _ (hsafeC _ (hLk l hl)) (hapC _ (hLk l hl))).symm,
              (apSafe r hr _ (hsafeC _ hFr) (hapC _ hFr)).symm⟩
          · exact H.consts r (memOld (.inr (.inr hr)))
        vtable := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.vtable r (memOld (.inl hr))
          · exact (apSafe r hr _ (hsafeC _ hVt) (hapC _ hVt)).symm
          · exact H.vtable r (memOld (.inr (.inr hr)))
        ro := fun r hr q hq ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.ro r (memOld (.inl hr)) q hq
          · exact apSafe r hr q (hsafeRo q hq) fun a ha ↦ H.ro a (hOR ha) q hq
          · exact H.ro r (memOld (.inr (.inr hr))) q hq
        reads := fun p ⟨r, hr, hp⟩ hrd ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.reads p ⟨r, memOld (.inl hr), hp⟩ hrd
          · obtain ⟨hno, hm, -⟩ := H.readsOk p hrd
            exact hNfresh p hm hno (fun ⟨a, ha, hpa⟩ ↦ H.reads p ⟨a, hOR ha, hpa⟩ hrd) ⟨r, hr, hp⟩
          · exact H.reads p ⟨r, memOld (.inr (.inr hr)), hp⟩ hrd
        readsOk := fun p hp ↦ by
          obtain ⟨hno, hm, hT, hst⟩ := H.readsOk p hp
          exact ⟨notOwn' p hm hno fun ⟨a, ha, hpa⟩ ↦ H.reads p ⟨a, hOR ha, hpa⟩ hp, hk _ hm, hT, hst⟩
        jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hk hro
        wconsts := walkConsts_of_agree H.wconsts hro
        roTable := H.roTable
        constsTable := H.constsTable
        memLiveOff := fun b hb p hpb hpm ↦ by
          rcases (hls b).1 hb with ⟨hb, -⟩ | hb
          · exact H.memLiveOff b hb p hpb hpm
          · obtain ⟨a1, a2, a3⟩ := (safeK _ (.inl (show (c.ma, memBytes) ∈ c.fixedRegs by
              simp [Ctx.fixedRegs]))).2.2 p hpm
            exact hNfresh p a1 a2 a3 ⟨b, hb, hpb⟩
        roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2.1,
          fun i hi ↦ let f := (hsafeRo q hq).2.2 _ (inRange_off0 hi); notOwn' _ f.1 f.2.1 f.2.2⟩
        pos := fun b hb ↦ by
          rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
          · exact (hNm b hb).2.2
          · exact H.pos b (hKBb hb)
        empty := ⟨hemp, H.empty.2⟩
        stack := ⟨fun r hr ↦ by
          rcases List.mem_append.1 hr with hr | hr
          · rcases List.mem_append.1 (hB'.mem_iff.1 hr) with hr | hr
            · exact hNS r hr
            · exact H.stack.1 r (List.mem_append_left _ (hKBb hr))
          · exact H.stack.1 r (List.mem_append_right _ hr), H.stack.2.1, H.stack.2.2⟩
        errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, fun q hq ↦ ⟨(H.errConsts.2 q hq).1,
          fun i hi ↦ let f := (hsafeErr q hq).2.2 _ (inRange_off0 hi); notOwn' _ f.1 f.2.1 f.2.2,
          fun r hr ↦ by
            rcases (memNew r).1 hr with hr | hr | hr
            · exact (H.errConsts.2 q hq).2.2.1 r (memOld (.inl hr))
            · exact apSafe r hr q (hsafeErr q hq) fun a ha ↦ (H.errConsts.2 q hq).2.2.1 a (hOR ha)
            · exact (H.errConsts.2 q hq).2.2.1 r (memOld (.inr (.inr hr))),
          (H.errConsts.2 q hq).2.2.2.1, (H.errConsts.2 q hq).2.2.2.2⟩⟩ }
  -- **The loop's state.**
  have hG : ∀ p, InRegions Ob p → ¬ scratchRet m (c.S + 8) p := by
    rintro p ⟨b, hbm, hpb⟩ hsc
    rcases h.scratch_split hsc with h1 | h1
    · have hbs := hObb hbm
      exact not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hbs)) (H.live b hbs).2.2 hnwS
        hpb h1
    · exact H.frame_not_block h1 ⟨b, hObb hbm, hpb⟩
  have hon : On c { s with σ := σ', es := s.es ++ [e], rh := rh' } L m' := by
    refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hF hr (le_refl _) hG,
      ⟨?_, ?_, ?_, hcot⟩, ?_, hheld', h.slots.of_agree fun p hp ↦ keepL p (.inl hp)⟩
    · obtain ⟨hl, hf, hfa⟩ := Hints.HintsConsts.of_agree (m' := m') (n' := c.S + 8) hcs0
        (fun p hp ↦ by
          rcases hp with ⟨l, hl, hp⟩ | hp
          · exact (keepC _ (hLk l hl) p hp).1
          · exact (keepC _ hFr p hp).1)
        h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
      exact ⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1,
        fun i hi ↦ (keepC _ (hLk l hlm) _ (inRange_off0 hi)).2⟩, hf,
        ⟨hfa.1, hfa.2.1, fun i hi ↦ (keepC _ hFr _ (inRange_off0 hi)).2⟩⟩
    · exact ⟨hvt0.1.of_agree fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).1, hvt0.2⟩
    · exact ⟨hvo0.1, by rw [hr]; exact hvo0.2.1, fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).2⟩
    · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff
  -- **The step.**
  have htn : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  have hstep : Step c s { s with σ := σ', es := s.es ++ [e], rh := rh' } [] m m' := by
    refine ⟨frame_mono_fresh hF (fun p hp ↦ ?_) fun p hp ↦ ?_, fun b ↦ ?_, fun b hb ↦ ?_,
      fun _ ↦ rfl, rfl, rfl, rfl, rfl⟩
    · rcases hW p hp with h1 | h1 | h1 | ⟨b, hb, hpb⟩
      · exact .inr (.inl (.inr (.inr h1)))
      · exact .inr (.inl (.inl ⟨_, hFrF, h1.1⟩))
      · exact .inr (.inl (.inl ⟨_, hFrF, (rows_frame (c := c) hnwF h1).1⟩))
      · rcases hfresh b hb with hbO | hf
        · exact .inr (.inr (.inl ⟨b, hObb hbO, hpb⟩))
        · rcases of_byte (P := fun q ↦ s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions Ob q) hf
            hpb with h' | h' | ⟨a, ha, hpa⟩
          · exact .inl h'
          · exact .inr (.inr (.inr h'))
          · exact .inr (.inr (.inl ⟨a, hObb ha, hpa⟩))
    · obtain ⟨a, ha, hpa⟩ := hp
      exact ⟨a, hObb ha, hpa⟩
    · simp only [htn, List.append_nil]
      rw [hls b]
      constructor
      · rintro (⟨hl, hnO⟩ | hN)
        · by_cases hbs : b ∈ s.blocks
          · rcases List.mem_append.1 (hB.mem_iff.1 hbs) with h' | h'
            · exact absurd h' hnO
            · exact .inr (hB'.mem_iff.2 (List.mem_append_right _ h'))
          · exact .inl ⟨hl, hbs⟩
        · exact .inr (hB'.mem_iff.2 (List.mem_append_left _ hN))
      · rintro (⟨hl, hbs⟩ | hb')
        · exact .inl ⟨hl, fun hbO ↦ hbs (hObb hbO)⟩
        · rcases List.mem_append.1 (hB'.mem_iff.1 hb') with h' | h'
          · exact .inr h'
          · exact .inl ⟨(H.live b (hKBb h')).1, hKnotOb h'⟩
    · simp only [htn, List.append_nil] at hb
      rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
      · rcases hfresh b hb with hbO | hf
        · exact .inl (hObb hbO)
        · refine .inr ⟨(hNm b hb).1, (hNm b hb).2.1, fun i hi ↦ ⟨?_, hNown b hb _ (inRange_off0 hi),
            fun hsc ↦ ?_⟩⟩
          · rcases hf i hi with h' | h' | ⟨a, ha, hpa⟩
            · exact .inl h'
            · exact .inr (.inl h')
            · exact .inr (.inr ⟨a, hObb ha, hpa⟩)
          · rcases h.scratch_split hsc with h1 | h1
            · exact not_inRange_of_apart (hNS b hb) (hNm b hb).2.1 hnwS (inRange_off0 hi) h1
            · obtain ⟨hm, ho⟩ := H.frame_mapped h1
              exact hNfresh _ hm ho (fun ⟨a, ha, hpa⟩ ↦ H.frame_not_block h1 ⟨a, hObb ha, hpa⟩)
                ⟨b, hb, inRange_off0 hi⟩
      · exact .inl (hKBb hb)
  exact ⟨hon, hstep, fun p hp ↦ keepL p (by
    rcases hp with hp | hp | ⟨h0, -⟩
    · exact .inl hp
    · exact .inr hp
    · exact absurd h0 (by decide))⟩

end

end

end ProverX64V3Clmul.Execute.WalkMem
