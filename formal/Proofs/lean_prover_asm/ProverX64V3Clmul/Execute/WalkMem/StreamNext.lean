module

public import ProverX64V3Clmul.Execute.WalkMem.DispCount

/-!
# `walk::<Mem>`'s taken streams: a cursor's write and the loop's state

`Stream::pop` advances a taken stream's cursor: the word at `32` of the stream's 40 bytes, in the
taken streams' block (`s.hs.block 40`).

- `Held.stream_off`: a byte of that block is in no other region of the loop's, none of the plan's
  reads, `TABLE`'s, the read-only data's or `ExecError::new`'s strings'.
- `Held.of_run`, `On.of_run`, `Step.of_run`: the loop's state with the run `r'` (its `fp`,
  `next_free` and streams' count the same) after writes in that block and in frame bytes off what
  `Held` reads, the taken streams at the new memory (`TakenAt`).
- `LS.withStream`, `TakenAt.of_next`: stream `i` with its cursor `k` (`Array.set!`, as `popStream`
  sets it), after a write of the cursor's word alone in the block.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Hints (TableMem tableNew)
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverX64V3Clmul.Execute.SegRun (StreamAt)

public section

variable [Host] {c : Ctx} {s : LS} {d d' : DataMem}

/-- **A byte of the taken streams' block** is in none of the fixed regions and none of the other
blocks, and is none of the plan's reads, `TABLE`'s memory, the read-only data's or the links'
static empty group's. -/
theorem Held.stream_off (H : Held c s d) {b : Region} (hb : b ∈ s.hs.block 40) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) :
    (∀ x ∈ c.fixedRegs, ¬ InRange x.1 x.2 p) ∧
    (∀ x ∈ s.hm.blocks s.mem ++ s.hc.block 4 ++ rowSetBlocks s.rh ++ s.hk.block lanesBytes,
      ¬ InRange x.1 x.2 p) ∧
    ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
    ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) ∧ ¬ InRegions errConstRegions p := by
  have hbR : b ∈ s.regions c := List.mem_append_right _ (LS.mem_blocks.2.1 hb)
  have hnwR : ∀ x ∈ s.regions c, NoWrap x.1 x.2 := H.disj.1
  have hnwb := hnwR b hbR
  have hpw := H.disj.2
  rw [LS.regions_cnt] at hpw
  obtain ⟨-, hB, hFB⟩ := List.pairwise_append.mp hpw
  obtain ⟨hAB, -, hACD⟩ := List.pairwise_append.mp hB
  obtain ⟨-, -, hAB'⟩ := List.pairwise_append.mp hAB
  have hbB : b ∈ (s.hm.blocks s.mem ++ s.hs.block 40) ++ (s.hc.block 4 ++ (rowSetBlocks s.rh ++
      s.hk.block lanesBytes)) := List.mem_append_left _ (List.mem_append_right _ hb)
  have hbAB : b ∈ s.hm.blocks s.mem ++ s.hs.block 40 := List.mem_append_right _ hb
  have inR : ∀ {x : Region}, x ∈ s.blocks → x ∈ s.regions c := fun hx ↦ List.mem_append_right _ hx
  refine ⟨fun x hx ↦ not_inRange_of_apart' hnwb (hnwR x (List.mem_append_left _ hx))
      (hFB x hx b hbB).symm hp, fun x hx ↦ ?_, fun hr ↦ H.reads p ⟨b, hbR, hp⟩ hr, ?_, ?_, ?_,
    fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart' hnwb (H.errConsts.2 r hr).1
      ((H.errConsts.2 r hr).2.2.1 b hbR) hp hpr⟩
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.1 hx)))
        (hAB' x hx b hb).symm hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.2.1 hx)))
        (hACD b hbAB x (List.mem_append_left _ hx)) hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.2.2.1 hx)))
        (hACD b hbAB x (List.mem_append_right _ (List.mem_append_left _ hx))) hp
    · exact not_inRange_of_apart' hnwb (hnwR x (inR (LS.mem_blocks.2.2.2.2 hx)))
        (hACD b hbAB x (List.mem_append_right _ (List.mem_append_right _ hx))) hp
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

/-- **`Held` with the run `r'`**, its `fp` and `next_free` the same: memory changed only in the
taken streams' block `b` and in frame bytes off what `Held` reads; the taken streams at the new
memory (`htaken`). -/
theorem Held.of_run (H : Held c s d) (hk : Kept d d') {b : Region} (hb : b ∈ s.hs.block 40)
    (hag : ∀ p, ¬ InRange b.1 b.2 p → (HeldReads c s p ∨ ¬ InRange (c.R - 8#64) frameBytes p) →
      d'.get? p = d.get? p)
    {r' : ProverAsm.Model.Execute.Run} (hfp : r'.fp = s.r.fp) (hnf : r'.nextFree = s.r.nextFree)
    (htaken : TakenAt c { s with r := r' } d') : Held c { s with r := r' } d' := by
  have off := fun {p : BitVec 64} (h : InRange b.1 b.2 p) ↦ H.stream_off hb h
  have agR : ∀ p, HeldReads c s p → ¬ InRange b.1 b.2 p → d'.get? p = d.get? p :=
    fun p hr hn ↦ hag p hn (.inl hr)
  have hfix : ∀ {x : Region}, x ∈ c.fixedRegs → ∀ p, InRange x.1 x.2 p → ¬ InRange b.1 b.2 p :=
    fun {x} hx p hp hb' ↦ (off hb').1 x hx hp
  have hblk : ∀ {x : Region}, x ∈ s.hm.blocks s.mem ++ s.hc.block 4 ++ rowSetBlocks s.rh ++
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
      fun hb' ↦ (off hb').2.2.2.2.2.2 hp
  have hrows : ∀ p, InRange c.rows 192 p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inl hp))) (hfr (o := 1488) (n := 192) (by decide) p hp)
  have hla : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
      (hfix (x := (c.la, 24)) (by simp [Ctx.fixedRegs]) p hp)
  have hob : ∀ {x : Region}, x ∈ s.hm.blocks s.mem ++ s.hc.block 4 ++ rowSetBlocks s.rh ++
      s.hk.block lanesBytes → ∀ p, InRange x.1 x.2 p → d'.get? p = d.get? p := by
    intro x hx p hp
    have hxB : x ∈ s.blocks := by
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact LS.mem_blocks.1 hx
      · exact LS.mem_blocks.2.2.1 hx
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
          (off hb').2.2.2.2.2.1 ⟨hm0, hp⟩)
    have hmask := H.mem.mem.links.hdr.mask
    rw [show c.ma + 696#64 + 8#64 = c.ma + 704#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.1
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
      (off hb').2.2.2.2.2.1 ⟨hm0, hin i (by simpa using hi)⟩, hown, hgot, hap⟩
  exact { H with
    mem := hM
    fp := by
      show WordAt d' (c.slot 92) 4 r'.fp
      rw [hfp]
      exact wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦
        agR p (.inl hp) (hfr (o := 92) (n := 4) (by decide) p hp)
    nextFree := by
      show WordAt d' (c.slot 956) 4 r'.nextFree
      rw [hnf]
      exact wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦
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

/-- **The loop's state with the run `r'`**, its `fp`, `next_free` and streams' count the same:
memory changed only in frame bytes off what `Held` reads and the fixed locals, and in the taken
streams' block `b`; the taken streams at the new memory; RSP back at `R`. -/
theorem On.of_run {L : Nat} {m m' : MachineData} (h : On c s L m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {b : Region} (hb : b ∈ s.hs.block 40)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∨
      InRange b.1 b.2 p)
    {r' : ProverAsm.Model.Execute.Run} (hfp : r'.fp = s.r.fp) (hnf : r'.nextFree = s.r.nextFree)
    (hsz : r'.streams.size = s.r.streams.size)
    (htaken : TakenAt c { s with r := r' } m'.dmem) :
    On c { s with r := r' } L m' := by
  have H := h.held
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  have hfrR : c.frameReg ∈ s.regions c := List.mem_append_left _ List.mem_cons_self
  have hbB : b ∈ s.blocks := LS.mem_blocks.2.1 hb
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
  have hslots : Slots c s L m'.dmem := h.slots.of_agree fun p hp ↦ hs p fun hw ↦ by
    rcases hW p hw with ⟨-, -, hn⟩ | hw'
    · exact hn hp
    · exact H.block_not_slot hbB hw' hp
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
  · refine H.of_run hk hb (fun p hn hr ↦ hs p fun hw ↦ ?_) hfp hnf htaken
    rcases hW p hw with ⟨hf, hnr, -⟩ | hw'
    · rcases hr with hr | hr
      · exact hnr hr
      · exact hr hf
    · exact hn hw'
  · obtain ⟨hw, hstop, hsv⟩ := hslots
    refine ⟨fun w hw' ↦ ?_, hstop, hsv⟩
    have e : slotWords c { s with r := r' } L = slotWords c s L := by
      simp only [slotWords, hsz]
    exact hw w (e ▸ hw')

/-- **Writes in the loop's regions are a step** to the state with the run `r'`. -/
theorem Step.of_run {L : Nat} {m m' : MachineData} (h : On c s L m) (hk : Kept m.dmem m'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → InRegions (s.regions c) p) (r' : ProverAsm.Model.Execute.Run) :
    Step c s { s with r := r' } [] m m' := by
  have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  have hbl : ({ s with r := r' } : LS).blocks = s.blocks := rfl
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

/-! ## A stream's cursor -/

/-- **The loop's state with stream `i` now `st'`** (`Array.set!`, as `popStream` sets it). -/
@[expose] def LS.withStream (s : LS) (i : Nat) (st' : ProverAsm.Model.Execute.Stream) : LS :=
  { s with r := { s.r with streams := s.r.streams.set! i st' } }

omit [Host] in
/-- **Stream `i`'s cursor**: the word at `32` of its 40 bytes. -/
theorem cursor_eq (a : BitVec 64) : a + 32#64 = a + BitVec.ofNat 64 32 := rfl

omit [Host] in
/-- **Stream `j`'s bytes and stream `i`'s cursor**: in the taken streams' block (not wrapping),
the cursor misses stream `j`'s 40 bytes for `j ≠ i`, and stream `i`'s first 32. -/
theorem cursor_off {ptr : BitVec 64} {cap : Nat} (hnw : ptr.toNat + 40 * cap ≤ 2 ^ 64) {i j : Nat}
    (hi : i < cap) (hj : j < cap) {n : Nat} (hn : n = if j = i then 32 else 40) {p : BitVec 64}
    (hp : InRange (ptr + BitVec.ofNat 64 (40 * j)) n p) :
    ¬ InRange (ptr + BitVec.ofNat 64 (40 * i) + 32#64) 8 p := by
  have e1 : (ptr + BitVec.ofNat 64 (40 * j)).toNat = ptr.toNat + 40 * j :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e2 : (ptr + BitVec.ofNat 64 (40 * i)).toNat = ptr.toNat + 40 * i :=
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e3 : (ptr + BitVec.ofNat 64 (40 * i) + 32#64).toNat = ptr.toNat + 40 * i + 32 := by
    rw [cursor_eq, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e2]
  have hn40 : n ≤ 40 := by split at hn <;> omega
  rw [inRange_iff (by omega), e1] at hp
  rw [inRange_iff (by omega), e3]
  intro hq
  by_cases hji : j = i
  · subst hji; simp at hn; omega
  · simp only [hji, ↓reduceIte] at hn
    rcases Nat.lt_or_gt_of_ne hji with h | h <;> omega

/-- **The taken streams with stream `i`'s cursor `k`**: memory changed in the taken streams'
block only at the cursor's word, which holds `k`; the plan's reads kept. -/
theorem TakenAt.of_next (H : Held c s d) {i : Nat} {st : ProverAsm.Model.Execute.Stream}
    (hst : s.r.streams[i]? = some st) {k : Nat}
    (hag : ∀ p, ¬ InRange (s.hs.ptr + BitVec.ofNat 64 (40 * i) + 32#64) 8 p →
      InRegions (s.hs.block 40) p ∨ InRegions (s.hc.block 4) p ∨ c.K.reads p →
      d'.get? p = d.get? p)
    (hnext : WordAt d' (s.hs.ptr + BitVec.ofNat 64 (40 * i) + 32#64) 8 k) :
    TakenAt c (s.withStream i { st with next := k }) d' := by
  obtain ⟨hsz, hstm, hpc, hpl, hcnt⟩ := H.taken
  obtain ⟨hi, hsti⟩ := Array.getElem?_eq_some_iff.mp hst
  have hcap : i < s.hs.cap.toNat := lt_of_lt_of_le hi hsz
  have hcap0 : s.hs.cap ≠ 0 := fun h0 ↦ by simp [h0] at hcap
  have hblk : (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.hs.block 40 := by
    simp only [VecHdr.block, hcap0, ↓reduceIte, List.mem_singleton]
  have hnwB : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 :=
    H.disj.1 _ (List.mem_append_right _ (LS.mem_blocks.2.1 hblk))
  -- The cursor is in the block: a plan's read or a count's byte is not.
  have hcurB : ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * i) + 32#64) 8 p →
      InRegions (s.hs.block 40) p := fun p hp ↦
    VecHdr.inBlock_of hcap (Hints.inRange_sub (o := 32) (N := 8) (M := 40) (by decide) hp)
  have hreads : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    hag p (fun hc ↦ H.reads p (inRegions_mono (fun r hr ↦ List.mem_append_right _
      (LS.mem_blocks.2.1 hr)) (hcurB p hc)) hp) (.inr (.inr hp))
  have hsz' : (s.r.streams.set! i { st with next := k }).size = s.r.streams.size := by
    rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  refine ⟨by show (s.r.streams.set! i _).size ≤ _; rw [hsz']; exact hsz, fun j hj ↦ ?_, hpc, hpl,
    fun j hj ↦ (hcnt j hj).of_agree fun t ht ↦ hag _ ?_
      (.inr (.inl (VecHdr.inBlock (lt_of_lt_of_le hj hpc) ht)))⟩
  · have hj' : j < s.r.streams.size := by
      have : j < (s.r.streams.set! i { st with next := k }).size := hj
      rwa [hsz'] at this
    have hjc : j < s.hs.cap.toNat := lt_of_lt_of_le hj' hsz
    show StreamAt d' (s.hs.ptr + BitVec.ofNat 64 (40 * j)) (s.ent j)
        (s.r.streams.set! i { st with next := k })[j] ∧
      c.K.Entries d' (s.ent j) (s.r.streams.set! i { st with next := k })[j] ∧
      SegWalk.StreamNameIn c.K.reads d' (s.hs.ptr + BitVec.ofNat 64 (40 * j))
    obtain ⟨hS, hE, hN⟩ := hstm j hj'
    by_cases hji : i = j
    · subst hji
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
      rw [hsti] at hS hE
      have hoff : ∀ {o : Nat}, o + 8 ≤ 32 → ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * i)) 32 p →
          d'.get? p = d.get? p := fun _ p hp ↦
        hag p (cursor_off hnwB hcap hcap (j := i) (n := 32) (by simp) hp)
          (.inl (VecHdr.inBlock_of hcap (inRange_mono (by decide) hp)))
      refine ⟨⟨Hints.WordAt.of_agreeIn (N := 32) (o := 16) hS.entries (by decide) (hoff (o := 16) (by decide)),
        Hints.WordAt.of_agreeIn (N := 32) (o := 24) hS.len (by decide) (hoff (o := 24) (by decide)),
        hS.present, hS.size, hnext⟩, c.K.entries_next _ _ _ _
        (c.K.entries_frame _ _ _ _ hE hreads),
        hN.transfer (fun _ h ↦ h) fun t ht ↦
          hoff (o := 0) (by decide) _ (Hints.inRange_off0 (n := 32) (by omega))⟩
    · simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_ne hj' hji]
      have hoff : ∀ p, InRange (s.hs.ptr + BitVec.ofNat 64 (40 * j)) 40 p →
          d'.get? p = d.get? p := fun p hp ↦ hag p
        (cursor_off hnwB hcap hjc (n := 40) (by simp [Ne.symm hji]) hp)
        (.inl (VecHdr.inBlock_of hjc hp))
      exact ⟨streamAt_of_agree hS hoff, c.K.entries_frame _ _ _ _ hE hreads, hN.agree hoff⟩
  · intro hc
    obtain ⟨x, hx, hpx⟩ := VecHdr.inBlock (size := 4) (h := s.hc) (lt_of_lt_of_le hj hpc) ht
    obtain ⟨y, hy, hpy⟩ := hcurB _ hc
    exact (H.stream_off hy hpy).2.1 x (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hx))) hpx

end

end ProverX64V3Clmul.Execute.WalkMem
