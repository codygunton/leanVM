module

public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read

/-!
# `walk::<Mem>`'s dispatch: the bytecode count's write and the loop's state

The dispatch counts the pc: it writes the count's word, in the bytecode counts' block
(`s.hc.block 4`), and keeps the count before in its frame. `Held.cnt_off`: a byte of that block is
in no other region of the loop's, none of the plan's reads, `TABLE`'s or the read-only data's.
`Held.of_cnt`, `On.of_cnt`, `Step.of_cnt`: the loop's state with the counts `f`, after writes in the
block and in the frame off what `Held` reads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints (TableMem tableNew)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Runtime (inRange_iff)

public section

variable [Host] {c : Ctx} {s : LS} {d d' : DataMem}

omit [Host] in
/-- The loop's regions, the bytecode counts' block between the others. -/
theorem LS.regions_cnt (c : Ctx) (s : LS) : s.regions c = c.fixedRegs ++
    ((s.hm.blocks s.mem ++ s.hs.block 40) ++ (s.hc.block 4 ++ (rowSetBlocks s.rh ++
      s.hk.block lanesBytes))) := by
  simp only [LS.regions, LS.blocks, List.append_assoc]

omit [Host] in
theorem LS.mem_blocks_cnt {b : Region} (hb : b ∈ s.hc.block 4) : b ∈ s.blocks :=
  LS.mem_blocks.2.2.1 hb

/-- **A byte of the bytecode counts' block** is in none of the fixed regions and none of the other
blocks, and is none of the plan's reads, `TABLE`'s memory, the read-only data's or the links'
static empty group's. -/
theorem Held.cnt_off (H : Held c s d) {b : Region} (hb : b ∈ s.hc.block 4) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) :
    (∀ x ∈ c.fixedRegs, ¬ InRange x.1 x.2 p) ∧
    (∀ x ∈ s.hm.blocks s.mem ++ s.hs.block 40 ++ rowSetBlocks s.rh ++ s.hk.block lanesBytes,
      ¬ InRange x.1 x.2 p) ∧
    ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
    ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) := by
  have hbR : b ∈ s.regions c := List.mem_append_right _ (LS.mem_blocks_cnt hb)
  have hnwR : ∀ x ∈ s.regions c, NoWrap x.1 x.2 := H.disj.1
  have hnwb := hnwR b hbR
  have hpw := H.disj.2
  rw [LS.regions_cnt] at hpw
  obtain ⟨-, hB, hFB⟩ := List.pairwise_append.mp hpw
  obtain ⟨-, hCD, hACD⟩ := List.pairwise_append.mp hB
  obtain ⟨-, -, hCD'⟩ := List.pairwise_append.mp hCD
  have hbB : b ∈ (s.hm.blocks s.mem ++ s.hs.block 40) ++ (s.hc.block 4 ++ (rowSetBlocks s.rh ++
      s.hk.block lanesBytes)) := List.mem_append_right _ (List.mem_append_left _ hb)
  have hbCD : b ∈ s.hc.block 4 ++ (rowSetBlocks s.rh ++ s.hk.block lanesBytes) :=
    List.mem_append_left _ hb
  have inR : ∀ {x : Region}, x ∈ s.blocks → x ∈ s.regions c := fun hx ↦ List.mem_append_right _ hx
  refine ⟨fun x hx ↦ not_inRange_of_apart' hnwb (hnwR x (List.mem_append_left _ hx))
      (hFB x hx b hbB).symm hp, fun x hx ↦ ?_, fun hr ↦ H.reads p ⟨b, hbR, hp⟩ hr, ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.1 hx)))
        (hACD x (List.mem_append_left _ hx) b hbCD).symm hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.1 hx)))
        (hACD x (List.mem_append_right _ hx) b hbCD).symm hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.2.2.1 hx)))
        (hCD' b hb x (List.mem_append_left _ hx)) hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.2.2.2 hx)))
        (hCD' b hb x (List.mem_append_right _ hx)) hp
  · obtain ⟨hT, hTb⟩ := H.offTable b hbR
    rintro (hq | ⟨hb', htb, x, hxm, hq⟩)
    · exact not_inRange_of_apart' hnwb H.table.2.1 hT hp hq
    · have hT := H.table.2.2.2.2
      rw [htb] at hT
      exact not_inRange_of_apart' hnwb (hT.2.2.2.2.1.1 x (List.mem_cons_of_mem _ hxm))
        (hTb hb' htb x hxm) hp hq
  · rintro ⟨q, hq, hpq⟩
    exact not_inRange_of_apart' hnwb (H.roOk q hq).2.1 (H.ro b hbR q hq) hp hpq
  · rintro ⟨hm0, hq⟩
    have hl := H.mem.mem.links.hdr
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hl.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, -, -, -, hap⟩ := H.empty.1 s.hm.ctrl hl.ptr hmask
    exact not_inRange_of_apart' hnw hnwb (hap b hbR) hq hp

/-- A byte of a region of the loop's other than the frame is not the frame's. -/
theorem Held.not_frame (H : Held c s d) {x : Region} (hx : x ∈ c.fixedRegs.tail ++ s.blocks)
    {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ InRange (c.R - 8#64) frameBytes p := by
  have hd := H.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  exact not_inRange_of_apart' (hnw x (List.mem_cons_of_mem _ hx)) (hnw _ List.mem_cons_self)
    ((List.pairwise_cons.mp hpw).1 x hx).symm hp

/-- **`Held` with the bytecode counts `f`**: memory changed only in the counts' block `b` and in
frame bytes off what `Held` reads; the counts' words `f`. -/
theorem Held.of_cnt (H : Held c s d) (hk : Kept d d') {b : Region} (hb : b ∈ s.hc.block 4)
    (hag : ∀ p, ¬ InRange b.1 b.2 p → (HeldReads c s p ∨ ¬ InRange (c.R - 8#64) frameBytes p) →
      d'.get? p = d.get? p)
    {f : Nat → Nat} (hcnt : ∀ i < s.pcs, WordAt d' (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (f i)) :
    Held c { s with r := { s.r with bytecodeCount := f } } d' := by
  have off := fun {p : BitVec 64} (h : InRange b.1 b.2 p) ↦ H.cnt_off hb h
  have hbB : b ∈ s.blocks := LS.mem_blocks_cnt hb
  -- What `Held` reads, off the block, agrees.
  have agR : ∀ p, HeldReads c s p → ¬ InRange b.1 b.2 p → d'.get? p = d.get? p :=
    fun p hr hn ↦ hag p hn (.inl hr)
  have hfix : ∀ {x : Region}, x ∈ c.fixedRegs → ∀ p, InRange x.1 x.2 p → ¬ InRange b.1 b.2 p :=
    fun {x} hx p hp hb' ↦ (off hb').1 x hx hp
  have hblk : ∀ {x : Region}, x ∈ s.hm.blocks s.mem ++ s.hs.block 40 ++ rowSetBlocks s.rh ++
      s.hk.block lanesBytes → ∀ p, InRange x.1 x.2 p → ¬ InRange b.1 b.2 p :=
    fun {x} hx p hp hb' ↦ (off hb').2.1 x hx hp
  have hfr : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → ∀ p, InRange (c.slot o) n p →
      ¬ InRange b.1 b.2 p := fun hle p hp ↦
    hfix (x := c.frameReg) List.mem_cons_self p (c.slot_in_frame hle hp)
  have hreads : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))
      fun hb' ↦ (off hb').2.2.1 hp
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))))
      fun hb' ↦ (off hb').2.2.2.2.1 hp
  have herr : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))))))
      fun hb' ↦ H.err_off (List.mem_append_right _ hbB) hb' hp
  have hrows : ∀ p, InRange c.rows 192 p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inl hp))) (hfr (o := 1488) (n := 192) (by decide) p hp)
  have hla : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
      (hfix (x := (c.la, 24)) (by simp [Ctx.fixedRegs]) p hp)
  have hob : ∀ {x : Region}, x ∈ s.hm.blocks s.mem ++ s.hs.block 40 ++ rowSetBlocks s.rh ++
      s.hk.block lanesBytes → ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p := by
    intro x hx p hp
    have hxB : x ∈ s.blocks := by
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact LS.mem_blocks.1 hx
      · exact LS.mem_blocks.2.1 hx
      · exact LS.mem_blocks.2.2.2.1 hx
      · exact LS.mem_blocks.2.2.2.2 hx
    exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hxB, hp⟩))))))) (hblk hx p hp)
  have hMemR : ∀ p, InRange c.ma memBytes p → d'.get? p = d.get? p := fun p hp ↦
    hag p (hfix (x := (c.ma, memBytes)) (by simp [Ctx.fixedRegs]) p hp)
      (.inr (H.not_frame (x := (c.ma, memBytes)) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) hp))
  have hM : MemFullAt d' c.ma s.hm s.mem := by
    refine MemFullAt.of_agree H.mem (fun hm0 ↦ ?_) (SegWalk.AgreeAt.of_inRange hMemR)
      (fun r hr ↦ SegWalk.AgreeAt.of_inRange fun p hp ↦
        hob (by simp only [List.mem_append]; exact .inl (.inl (.inl hr))) p hp)
      (fun hm0 ↦ SegWalk.AgreeAt.of_inRange fun p hp ↦
        agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp))))))))) fun hb' ↦
          (off hb').2.2.2.2.2 ⟨hm0, hp⟩)
    have hmask := H.mem.mem.links.hdr.mask
    rw [show c.ma + 696#64 + 8#64 = c.ma + 704#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.1
  have htaken : TakenAt c { s with r := { s.r with bytecodeCount := f } } d' := by
    obtain ⟨hsz, hst, hpc, hpl, -⟩ := H.taken
    have hsB : ∀ i < s.r.streams.size, ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 40 p →
        d'.get? p = d.get? p := fun i hi p hp ↦ by
      obtain ⟨x, hx, hpx⟩ := VecHdr.inBlock_of (lt_of_lt_of_le hi hsz) hp
      exact hob (by simp only [List.mem_append]; exact .inl (.inl (.inr hx))) p hpx
    exact ⟨hsz, fun i hi ↦ ⟨streamAt_of_agree (hst i hi).1 (hsB i hi),
      c.K.entries_frame _ _ _ _ (hst i hi).2.1 hreads, (hst i hi).2.2.agree (hsB i hi)⟩,
      hpc, hpl, hcnt⟩
  have hemp : EmptyGroupOk s.σ d' c.ma (s.regions c) := fun ctrl h1 h2 ↦ by
    have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hmask0 := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask0
    obtain ⟨hnw, hbt, hown, hgot, hap⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask0
    subst hc
    have hin : ∀ i < 16, InRange s.hm.ctrl 16 (s.hm.ctrl + BitVec.ofNat 64 i) :=
      fun i hi ↦ Hints.inRange_off0 hi
    exact ⟨hnw, ProverX64V3Clmul.Hints.BytesAt.of_agree hbt fun i hi ↦
      agR _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
        rw [hm0]; exact hin i (by simpa using hi)))))))))) fun hb' ↦
      (off hb').2.2.2.2.2 ⟨hm0, hin i (by simpa using hi)⟩, hown, hgot, hap⟩
  exact { H with
    mem := hM
    fp := wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦
      agR p (.inl hp) (hfr (o := 92) (n := 4) (by decide) p hp)
    nextFree := wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦
      agR p (.inr (.inl hp)) (hfr (o := 956) (n := 4) (by decide) p hp)
    taken := htaken
    rows := rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p) fun ⟨x, hx, hpx⟩ ↦
      hob (by simp only [List.mem_append]; exact .inl (.inr hx)) p hpx
    lanes := Hints.VecHdrAt.of_agree H.lanes hla
    held := c.K.held_move _ _ _ _ _ _ _ _ H.held (fun i hi ↦ hrows _ (Hints.inRange_off0 hi))
      fun p hp ↦ hp.elim (hla p) fun ⟨x, hx, hpx⟩ ↦ (List.mem_append.mp hx).elim
        (fun hx ↦ hob (by simp only [List.mem_append]; exact .inl (.inr hx)) p hpx)
        (fun hx ↦ hob (by simp only [List.mem_append]; exact .inr hx) p hpx)
    places := runTaken_of_agree H.places fun p hp ↦
      agR p (.inr (.inr (.inr (.inr (.inl hp)))))
        (hfix (x := (c.ra, SegRun.runBytes)) (by simp [Ctx.fixedRegs]) p hp)
    shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
    prog := wordAt_of_agree0 H.prog (le_refl _) fun p hp ↦
      hMemR p (Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp)
    pcAt := fun pc hpc ↦ wordAt_of_agree0 (H.pcAt pc hpc) (le_refl _) fun p hp ↦
      hMemR p (Hints.inRange_sub (o := 764) (N := 4) (M := memBytes) (by decide) hp)
    table := ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.table fun p hp ↦
      agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))) fun hb' ↦
        (off hb').2.2.2.1 hp
    live := fun x hx ↦ ⟨(H.live x hx).1, fun i hi ↦ hk _ ((H.live x hx).2.1 i hi),
      (H.live x hx).2.2⟩
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    readsOk := fun p hp ↦ ⟨(H.readsOk p hp).1, hk _ (H.readsOk p hp).2.1, (H.readsOk p hp).2.2⟩
    jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hro
    wconsts := walkConsts_of_agree H.wconsts hro
    roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2⟩
    empty := ⟨hemp, H.empty.2⟩
    errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, H.errConsts.2⟩ }

/-- A block's byte is none of the frame's locals'. -/
theorem Held.block_not_local (H : Held c s d) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) {hl : Bool} :
    ¬ (slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) := by
  intro hs
  have hnwF : NoWrap (c.R - 8#64) frameBytes :=
    H.disj.1 c.frameReg (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨r, hr, h1, h2⟩ := local_range hnwF hs
  have hle := localRanges_le hl r hr
  have hnw' := hnwF
  unfold NoWrap at hnw'
  exact H.frame_not_block (show InRange (c.R - 8#64) frameBytes p by rw [inRange_iff hnw']; omega) ⟨b, hb, hp⟩

/-- A block's byte is none of the fixed locals'. -/
theorem Held.block_not_slot (H : Held c s d) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ slotBytes c p := fun hs ↦
  H.block_not_local (hl := false) hb hp (.inl hs)

/-- **The blocks are off the callees' stack.** -/
theorem On.blocks_off_stack {L : Nat} {m : MachineData} (h : On c s L m) :
    ∀ p, InRegions s.blocks p → ¬ scratchRet m (c.S + 8) p := by
  have H := h.held
  rintro p ⟨b, hbm, hpb⟩ hsc
  have hT := h.rt.1
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hT.1 hT.2.1, h.rsp] at hsc
  have hbR : b ∈ s.regions c := List.mem_append_right _ hbm
  have hnwb := H.disj.1 b hbR
  have hap1 := H.stack.1 b (List.mem_append_left _ hbm)
  have hapF : Apart b.1 b.2 c.frameReg.1 c.frameReg.2 := by
    have hd := H.disj.2
    rw [regions_cons] at hd
    exact ((List.pairwise_cons.mp hd).1 b (List.mem_append_right _ hbm)).symm
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  unfold NoWrap at hnwb hnwF
  unfold Apart at hap1 hapF
  rw [inRange_iff hnwb] at hpb
  have hS : c.S + 8 ≤ c.R.toNat := by rw [← h.rsp]; exact hT.1
  have e1 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS
  have e2 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  simp only [Ctx.frameReg] at hapF
  rw [e1] at hap1
  rw [e2] at hapF hnwF
  have : frameBytes = walkFrame + 8 := rfl
  have : walkFrame = 2688 := rfl
  omega

/-- **The loop's state with the bytecode counts `f`**: memory changed only in frame bytes off what
`Held` reads and the fixed locals, and in the counts' block `b`, the counts' words `f`; RSP back
at `R`. -/
theorem On.of_cnt {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {b : Region} (hb : b ∈ s.hc.block 4)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
      InRange b.1 b.2 p)
    {f : Nat → Nat} (hcnt : ∀ i < s.pcs, WordAt m'.dmem (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (f i)) :
    On c { s with r := { s.r with bytecodeCount := f } } L m' := by
  have H := h.held
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hbB : b ∈ s.blocks := LS.mem_blocks_cnt hb
  have hreg : ∀ p, W p → InRegions (s.regions c) p := fun p hw ↦ by
    rcases hW p hw with ⟨hf, -⟩ | hp
    · exact ⟨_, hfrR, hf⟩
    · exact ⟨b, List.mem_append_right _ hbB, hp⟩
  have hf := h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hreg p hw)
  have hfr : ∀ (a : BitVec 64) (n : Nat), (∀ r ∈ s.regions c, Apart a n r.1 r.2) → NoWrap a n →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p := fun a n hap hnw p hp ↦
    hs p fun hw ↦ by
      obtain ⟨r, hr', hpr⟩ := hreg p hw
      exact not_inRange_of_apart' hnw (H.disj.1 r hr') (hap r hr') hp hpr
  obtain ⟨hc, hv, hvo, hco⟩ := h.consts
  refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hf hr (le_refl _)
    h.blocks_off_stack, ⟨?_, ?_, ?_, hco⟩, ?_, ?_, ?_⟩
  · exact Hints.HintsConsts.of_agree hc (fun p hp ↦ by
      rcases hp with ⟨l, hl, hp⟩ | hp | hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).1 l hl) (hc.1 l hl).2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).2.1) hc.2.2.1 p hp
      · exact hfr _ _ (fun r hr ↦ (H.consts r hr).2.2) hc.2.1.2.1.2.1 p hp)
      h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
  · exact ⟨hv.1.of_agree fun i hi ↦ hfr _ _ (fun r hr ↦ H.vtable r hr) hv.2 _
      (Hints.inRange_off0 hi), hv.2⟩
  · unfold Hints.VtableOffStack Hints.ConstArea; rw [hr]; exact hvo
  · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff
  · refine H.of_cnt hk hb (fun p hn hr ↦ hs p fun hw ↦ ?_) hcnt
    rcases hW p hw with ⟨hf, hnr, -⟩ | hw'
    · rcases hr with hr | hr
      · exact hnr hr
      · exact hr hf
    · exact hn hw'
  · exact h.slots.of_agree fun p hp ↦ hs p fun hw ↦ by
      rcases hW p hw with ⟨-, -, hn⟩ | hw'
      · exact hn hp
      · exact H.block_not_slot hbB hw' hp

/-- **Writes in the loop's regions are a step** to the state with the bytecode counts `f`. -/
theorem Step.of_cnt {L : Nat} {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) (f : Nat → Nat) :
    Step c s { s with r := { s.r with bytecodeCount := f } } [] m m' := by
  have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  have hbl : ({ s with r := { s.r with bytecodeCount := f } } : LS).blocks = s.blocks := rfl
  refine ⟨(h.frame_of_same hk fun p hp ↦ hs p fun hw ↦ hp (hW p hw)).mono
      (fun p hp ↦ .inl hp) (fun _ h ↦ h), fun x ↦ ?_, fun x hx ↦ ?_, fun _ ↦ rfl,
    ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ ⟨h, rfl⟩, fun _ hb ↦ absurd hb List.not_mem_nil⟩
  · simp only [hbl, ht, List.append_nil]
    constructor
    · intro hx
      by_cases hx' : x ∈ s.blocks
      · exact .inr hx'
      · exact .inl ⟨hx, hx'⟩
    · rintro (⟨hx, -⟩ | hx)
      · exact hx
      · exact (h.held.live x hx).1
  · simp only [hbl, ht, List.append_nil] at hx
    exact .inl hx

end

end ProverX64V3Clmul.Execute.WalkMem
