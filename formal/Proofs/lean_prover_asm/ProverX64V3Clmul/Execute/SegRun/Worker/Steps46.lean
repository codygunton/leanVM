module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps45
public import ProverAsm.Witness.X64.Tramp.Round.Words
public import ProverAsm.Runtime.X64.CallRule

/-!
# The segment worker (x86-64): output `c` written (node 46)

`slot`'s leaf writes the tag (ghost 165) to the slot's first word, and `memcpy` the out's other
576 bytes from frame 1472: the slot holds the walk's objects' image (`Img`), so an out
(`objs_img`) or `None`. Segment `cc` ran (`SegRan`) and `Between` holds at `cc + 1`
(`Mid.finish`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segOut segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## After a segment -/

/-- The outputs' blocks with segment `cc`'s `xb`. -/
def blU (bl : Nat → List Region) (cc : Nat) (xb : List Region) (c' : Nat) : List Region :=
  if c' = cc then xb else bl c'

theorem blU_self {bl : Nat → List Region} {cc : Nat} {xb : List Region} : blU bl cc xb cc = xb := by
  simp [blU]

theorem blU_ne {bl : Nat → List Region} {cc c' : Nat} {xb : List Region} (h : c' ≠ cc) :
    blU bl cc xb c' = bl c' := by
  simp [blU, h]

/-- The outputs' blocks up to segment `cc`, with its `xb`. -/
theorem segBlocks_blU {bl : Nat → List Region} {lo cc : Nat} {xb : List Region} (h : lo ≤ cc) :
    segBlocks (blU bl cc xb) lo (cc + 1) = segBlocks bl lo cc ++ xb := by
  have e1 : cc + 1 - lo = cc - lo + 1 := by omega
  have e2 : lo + (cc - lo) = cc := by omega
  have e3 : (List.range' lo (cc - lo)).flatMap (blU bl cc xb) =
      (List.range' lo (cc - lo)).flatMap bl := List.flatMap_congr fun c' hc' ↦ blU_ne (by
    rw [List.mem_range'_1] at hc'
    omega)
  unfold segBlocks
  rw [e1, List.range'_1_concat, List.flatMap_append, List.flatMap_singleton, e2, blU_self, e3]

section
variable [Kraken.Labels]

/-- `RtNow` depends on its blocks' membership only. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Fr.RtNow.congr {f : Fr} {σ' : RtState}
    {bl bl' : List Region} {d : MachineData} (h : f.RtNow σ' bl d) (hp : ∀ b, b ∈ bl ↔ b ∈ bl') :
    f.RtNow σ' bl' d :=
  ⟨h.at', h.own, fun b ↦ by rw [h.live b, hp], fun b hb ↦ h.handed b ((hp b).mpr hb),
    h.hole, h.threads⟩

variable [GPowTable T] [SharedGPowTable T] {c : Call T}

/-- **After segment `cc`**: from `Mid` and writes into what the runtime may hand out, the stack and
segment `cc`'s slot, off the done segments' footprint, with segment `cc` run, `Between` at
`cc + 1`, its output owning the segment's blocks. -/
theorem Mid.finish {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d d' : MachineData} (h : Mid c cc σ' bl xb F d) (h1 : c.lo ≤ cc)
    (h2 : cc < c.hi) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → c.fr.Heapish q ∨ scratch c.m0 (c.S + workerFrame) q ∨
      InRange (SegRun.slot c.E.base cc) outBytes q)
    (hfoot : ∀ q, R q → ¬DoneFoot c cc bl q)
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d')
    (hran : SegRanL c.K c.plan c.s c.p c.bs cc c.E.base c.pg xb c.pcs d'.dmem) :
    Between c (cc + 1) σ' (blU bl cc xb) d' where
  rt := hrt.congr fun b ↦ by
    have ht : blU bl cc xb tabIdx = bl tabIdx := blU_ne (ne_tabIdx h2).symm
    rw [List.mem_append, mem_doneBlocks, mem_doneBlocks, ht]
    constructor
    · rintro (hb | ⟨c', a, b', hb⟩ | hb)
      · exact .inl ⟨cc, h1, Nat.lt_succ_self _, by rw [blU_self]; exact hb⟩
      · exact .inl ⟨c', a, by omega, by rw [blU_ne (by omega)]; exact hb⟩
      · exact .inr hb
    · rintro (⟨c', a, b', hb⟩ | hb)
      · by_cases e : c' = cc
        · subst e; rw [blU_self] at hb; exact .inl hb
        · rw [blU_ne e] at hb; exact .inr (.inl ⟨c', a, by omega, hb⟩)
      · exact .inr (.inr hb)
  kept := h.kept.trans hk
  frame := (h.frame.trans hs).mono fun q hq ↦ by
    rcases hq with (hq | hq | ⟨c', a, b, hq⟩ | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl ⟨c', a, by omega, hq⟩))
    · exact .inr (.inr (.inr hq))
    · rcases hR q hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl ⟨cc, h1, by omega, .inl hq⟩))
  done c' a b := by
    by_cases e : c' = cc
    · subst e; rw [blU_self]; exact hran
    · rw [blU_ne e]; exact done_keep h.done hs hfoot c' a (by omega)
  table := (h.table.keep hrt hs hfoot).congr (blU_ne (ne_tabIdx h2).symm)
  tabApart q hq hT := by
    rw [blU_ne (ne_tabIdx h2).symm] at hT
    obtain ⟨b, hb, hin⟩ := hq
    rw [mem_segBlocks] at hb
    obtain ⟨c', a, b', hb⟩ := hb
    by_cases e : c' = cc
    · subst e
      rw [blU_self] at hb
      obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      obtain ⟨t, ht, htin⟩ := hT
      exact h.xbFoot b hb i hi (.inr (.inl ⟨t, mem_doneBlocks_tab ht, htin⟩))
    · rw [blU_ne e] at hb
      exact h.tabApart q ⟨b, mem_segBlocks.mpr ⟨c', a, by omega, hb⟩, hin⟩ hT
  segDisj := by
    rw [segBlocks_blU h1]
    refine ⟨fun r hr ↦ (List.mem_append.mp hr).elim (h.segDisj.1 r) (h.xbDisj.1.1 r),
      List.pairwise_append.mpr ⟨h.segDisj.2, h.xbDisj.1.2, fun a ha b hb ↦ ?_⟩⟩
    -- `a` is a done output's block, `b` the segment's: two live blocks, `b` off the footprint
    have hal : a ∈ σ'.live := (h.rt.live a).mpr
      (.inl (List.mem_append_right _ (List.mem_append_left _ ha)))
    have hbl : b ∈ σ'.live := (h.rt.live b).mpr (.inl (List.mem_append_left _ hb))
    refine pw_apart h.rt.at'.2.1.2.1 hal hbl ?_
    rintro rfl
    have hpos := h.xbDisj.2 a hb
    exact h.xbFoot a hb 0 hpos
      (.inr (.inl ⟨a, List.mem_append_left _ ha, inRange_of_lt _ hpos⟩))

omit [Kraken.Labels] [GPowTable T] [SharedGPowTable T] in
/-- **The walk's objects' image is an out** (`objs_out`) owning the walk's blocks (`heap_move`),
its first word (the streams' capacity) below `2 ^ 63`. -/
theorem objs_img {y : WalkState T × SegOut} {bo : List Region} {dw d : DataMem} {o : BitVec 64}
    (hob : ObjsAt c.K dw c.runF c.segF c.lanesF c.hp.ptr c.E.ga c.n y bo)
    (hk : ∀ p, InRegions bo p ∨ c.K.reads p → d.get? p = dw.get? p)
    (hro : ∀ p, InRegions c.K.ro p → d.get? p = dw.get? p) (himg : Img c d dw o 0 584) :
    (∃ x, OutAt d o x y.2) ∧ c.K.Heap d o (o + 288#64) (o + 560#64) y.2.1 y.2.2.1 y.2.2.2 bo ∧
      ∃ v, WordAt d o 8 v ∧ v < 2 ^ 63 := by
  obtain ⟨⟨hs, es, hc, pcs, hrun, hcap, -⟩, ⟨x, hseg⟩, ⟨hl, hlanes⟩, hheap, -, -⟩ := hob
  have h1 : ∀ i < runBytes, d.get? (o + BitVec.ofNat 64 i) = dw.get? (c.runF + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have := himg i (Nat.zero_le _) (by unfold runBytes at hi; omega)
      have hi' : i < 288 := by unfold runBytes at hi; omega
      simpa only [Call.src, hi', ↓reduceIte] using this
  have h2 : ∀ i < segBytes, d.get? (o + 288#64 + BitVec.ofNat 64 i) =
      dw.get? (c.segF + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := himg (288 + i) (Nat.zero_le _) (by unfold segBytes at hi; omega)
    have hi' : 288 + i < 560 := by unfold segBytes at hi; omega
    simp only [Call.src, show ¬288 + i < 288 by omega, hi', ↓reduceIte,
      show 288 + i - 288 = i by omega] at this
    rw [show o + 288#64 + BitVec.ofNat 64 i = o + BitVec.ofNat 64 (288 + i) from addr_add _ _ _]
    exact this
  have h3 : ∀ i < 24, d.get? (o + 560#64 + BitVec.ofNat 64 i) =
      dw.get? (c.lanesF + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := himg (560 + i) (Nat.zero_le _) (by omega)
    simp only [Call.src, show ¬560 + i < 288 by omega, show ¬560 + i < 560 by omega, ↓reduceIte,
      show 560 + i - 560 = i by omega] at this
    rw [show o + 560#64 + BitVec.ofNat 64 i = o + BitVec.ofNat 64 (560 + i) from addr_add _ _ _]
    exact this
  have hw := hrun.streams.1
  refine ⟨c.K.objs_out dw d c.runF c.segF c.lanesF o y.2.1 y.2.2.1 y.2.2.2 bo hs es hc pcs x hl
      hheap hrun hseg hlanes h1 h2 h3 hk hro,
    c.K.heap_move dw d c.runF c.segF c.lanesF o (o + 288#64) (o + 560#64) y.2.1 y.2.2.1 y.2.2.2 bo
      hheap h1 h2 h3 (fun p hp ↦ hk p (.inl hp)) hro, hs.cap.toNat, ?_, hcap⟩
  have h8 : ∀ i < 8, d.get? (o + BitVec.ofNat 64 i) = dw.get? (c.runF + BitVec.ofNat 64 i) :=
    fun i hi ↦ h1 i (by unfold runBytes; omega)
  refine ⟨fun i hi ↦ by rw [h8 i hi]; exact hw.1 i hi, ?_⟩
  rw [ProverX64V3Clmul.Execute.SegRun.Worker.wordOf_congr h8]
  exact hw.2

end

/-! ## Node 46 -/

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- Two slots that share a byte are the same. -/
theorem slot_eq (he : c.Entry) {c' cc : Nat} (h2 : cc < c.hi) (h2' : c' < c.hi) {q : BitVec 64}
    (hq : InRange (SegRun.slot c.E.base cc) outBytes q)
    (hq' : InRange (SegRun.slot c.E.base c') outBytes q) : c' = cc := by
  obtain ⟨e, l⟩ := slot_toNat he h2
  obtain ⟨e', l'⟩ := slot_toNat he h2'
  unfold outBytes at *
  rw [inRange_iff (by rw [e]; omega), e] at hq
  rw [inRange_iff (by rw [e']; omega), e'] at hq'
  rcases Nat.lt_trichotomy c' cc with h | h | h
  · have : 584 * (c' + 1) ≤ 584 * cc := Nat.mul_le_mul_left _ h
    omega
  · exact h
  · have : 584 * (cc + 1) ≤ 584 * c' := Nat.mul_le_mul_left _ h
    omega

/-- **Output `c` written** (`slot`, node 46): the tag, then the out's other 576 bytes by
`memcpy`; segment `cc` ran, to `outW`. -/
theorem slot_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 46) slot (Pdec cbNone c) g st) : Goal k ρ c 46 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ok26⟩ :=
    ok_outs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, rs0, rs1, rs2, rs3⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, dw, hseg0, hpost, hdec⟩ := hA.p
  have hseg : InSeg c g cc bo (cellsOf y) st.data := by
    have h := hseg0
    rw [show cbNone c.nn (g 41) cb = [] from rfl, List.append_nil] at h
    exact h
  set E := slot.envAt k g st.data with hE
  have h0 := region0 (B := slot) rfl hA
  have hgh := hseg.gh
  have h166 : g 166 = SegRun.slot c.E.base cc := slot_ghost hA rfl rfl hgh
  have hbg : BaseG c g := base_of (B := slot) rfl rfl he hA
  have h16 : E.regions[16]? = some (SegRun.slot c.E.base cc, 584) := by
    change (slot.regions g)[16]? = _
    rw [← h166]
    rw [Cut.regions_get]
    rfl
  obtain ⟨h1, h2, -, hdf, σ', bl, hmid⟩ := hseg
  obtain ⟨sE, sL⟩ := slot_toNat he h2
  have hcl := slot_clean he h1 h2
  have hfr : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := hA.wf.noWrap 0 _ _ h0
  have fbN : ∀ o, o < frameSize + 8 → (c.fb o).toNat = c.fr.base.toNat + o := fun o ho ↦
    he.fb_toNat ho
  refine At2.walkE hρ.ok hp hA (hρ.cutM he hA rfl rfl (by decide) hgh h2 fun r hr b n hbn t ht ↦ by
    have hr17 : r < 17 := by
      have := regions_lt (B := slot.toCut) hbn
      simpa [slot, ocut, entryRs, envRs] using this
    obtain rfl : r = 16 := by omega
    rw [show (slot.regions g)[16]? = _ from h16] at hbn
    cases hbn
    exact (hρ.own _ _ (.inl ⟨cc, h1, h2, inRange_of_lt _ ht⟩)).imp_right fun h _ ↦ h) wSlot ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _hc, hpc⟩ ↦ ?_, trivial⟩
  simp only [callL, Bool.and_eq_true] at ok26
  obtain ⟨hok, hcv⟩ := ok26
  have hW : writesWithin wSlot.S0 (retLim ++ [(16, 0, 8)]) = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hs1 := hm.sameOutside_within hA.wf hW
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  -- the leaf's writes: the return address and the slot's first word
  have hLim : ∀ {a}, InLim E (retLim ++ [(16, 0, 8)]) a →
      InRange c.fr.base 8 a ∨ InRange (SegRun.slot c.E.base cc) 8 a := fun {a} ha ↦ by
    obtain ⟨q, hq, b, sz, hb, q1, q2⟩ := ha
    simp only [retLim, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      left; rw [inRange_iff (by omega)]; dsimp only at q1 q2; omega
    · rw [h16, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right; rw [inRange_iff (by unfold outBytes at *; omega)]; dsimp only at q1 q2; omega
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rs0,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
    exact BitVec.add_zero _
  have hdst : reg st1.data .rdi = SegRun.slot c.E.base cc + 8#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rs1]
    show BitVec.ofNat 64 8 + slotAddr.eval E = _
    rw [slotAddr_eval (env := E) hgh, BitVec.add_comm]
  have hsrc : reg st1.data .rsi = c.fb 1472 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rs2,
      show (Sym.ptr 0 1472 : Sym) = Sym.ptr 0 ((1472 : Nat) : Int) from rfl, eval_ptr h0]
  have hlen : (reg st1.data .rdx).toNat = 576 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rs3]
    rfl
  -- the slot's bytes and the frame's
  have sN : ∀ i, i < outBytes → (SegRun.slot c.E.base cc + BitVec.ofNat 64 i).toNat =
      c.E.base.toNat + outBytes * cc + i := fun i hi ↦ by
    rw [toNat_add_ofNat _ _ (by unfold outBytes at *; omega), sE]
  have dstE : ∀ i, SegRun.slot c.E.base cc + 8#64 + BitVec.ofNat 64 i =
      SegRun.slot c.E.base cc + BitVec.ofNat 64 (8 + i) := fun i ↦ addr_add _ _ _
  have slotW : ∀ {q}, InRange (SegRun.slot c.E.base cc) outBytes q → c.W q := slot_W h1 h2
  have frameNotSlot : ∀ o, o < frameSize + 8 →
      ¬InRange (SegRun.slot c.E.base cc) outBytes (c.fb o) := fun o ho h ↦
    he.frame_notW (i := o) (by simpa [frameSize, workerFrame] using ho) (slotW h)
  have hmapF : Mapped st1.data.dmem c.fr.base (frameSize + 8) := fun i hi ↦
    hk1 _ (hA.wf.mapped 0 _ _ h0 i hi)
  have hmapS : Mapped st1.data.dmem (SegRun.slot c.E.base cc) outBytes := fun i hi ↦
    hk1 _ (hA.wf.mapped 16 _ _ h16 i hi)
  have hrt1 : c.fr.RtNow σ' (bo ++ doneBlocks bl c.lo cc) st1.data :=
    hmid.rt.keep hs1 hk1 (fun a ha ↦ by
      rcases hLim ha with h | h
      · obtain ⟨i, hi, rfl⟩ := inRange_addr h
        exact he.ok.safe_frame hmid.rt.own (by simp only [workerFrame]; omega)
      · refine ⟨fun ho ↦ slot_not_heapish he h1 h2 (by
          obtain ⟨i, hi, rfl⟩ := inRange_addr h
          exact inRange_of_lt _ (by unfold outBytes; omega)) (hmid.rt.own a ho), ?_⟩
        rintro ⟨l, hl, i, hi, rfl⟩
        refine he.got_notW hl hi (slotW ?_)
        obtain ⟨j, hj, e⟩ := inRange_addr h
        rw [e]; exact inRange_of_lt _ (by unfold outBytes; omega))
      fun a ha ↦ by
        rcases hLim ha with h | h
        · obtain ⟨i, hi, rfl⟩ := inRange_addr h
          exact hA.wf.mapped 0 _ _ h0 i (by omega)
        · obtain ⟨j, hj, rfl⟩ := inRange_addr h
          exact hA.wf.mapped 16 _ _ h16 j (by omega)
  have hkm : Kept c.m0.dmem st1.data.dmem := hmid.kept.trans hk1
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm.toRel
  -- the copy's destination is the slot's bytes from 8, apart from the frame
  have dstIn : ∀ {q}, InRange (SegRun.slot c.E.base cc + 8#64) 576 q →
      InRange (SegRun.slot c.E.base cc) outBytes q := fun {q} h ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr h
    rw [dstE]; exact inRange_of_lt _ (by unfold outBytes; omega)
  have dstNW : NoWrap (SegRun.slot c.E.base cc + 8#64) 576 := by
    unfold NoWrap
    rw [show SegRun.slot c.E.base cc + 8#64 = SegRun.slot c.E.base cc + BitVec.ofNat 64 8 from rfl,
      sN 8 (by decide)]
    unfold outBytes at *; omega
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data c.S ∧ DataRule c.rt (CopyMem c.S st1.data) st1.data := by
    refine ⟨⟨⟨Nat.zero_le _, hpre.1.2.1, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpre.1,
      .of_rt (.of (by rw [hrsp1]; exact he.base_al) (hm.df.trans hdf)) hpre fun q hq ho ↦ by
        rw [hdst, hlen] at hq
        exact slot_not_heapish he h1 h2 (dstIn hq) (hrt1.own q ho)⟩
    · rw [hrsp1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hmapF i (by simp only [frameSize]; omega)
    · rw [hdst, hlen]; intro i hi; rw [dstE]; exact hmapS _ (by unfold outBytes; omega)
    · rw [hsrc, hlen]; intro i hi; rw [addr_add]; exact hmapF _ (by simp only [frameSize]; omega)
    · rw [hdst, hlen]; exact dstNW
    · rw [hsrc, hlen]; unfold NoWrap; rw [fbN 1472 (by decide)]
      have := hfr; simp only [frameSize] at this; omega
    · rw [hdst, hsrc, hlen]
      refine apart_of_bytes (by decide) (by decide) fun i hi h ↦ ?_
      exact frameNotSlot (1472 + i) (by simp only [frameSize]; omega)
        (by
          have e : c.fb 1472 + BitVec.ofNat 64 i = c.fb (1472 + i) := addr_add _ _ _
          rw [← e]; exact dstIn h)
    · rw [hdst, hlen, hrsp1]
      refine apart_of_bytes (by decide) (by decide) fun i hi h ↦ ?_
      exact frameNotSlot i (by simp only [frameSize]; omega) (dstIn h)
  have hpc' : Stop.Ok E k st1 (.call "memcpy" outW.i) := hpc
  have hrd : ∀ q, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat q → ρ.Rd st1.data.dmem q := fun q hq ↦ by
    rw [hsrc, hlen] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_addr hq
    rw [addr_add]
    exact (hρ.ok.stk _ _ (hρ.stk _ (he.fb_scratchRet (by simp only [frameSize]; omega)))).1
  have hwr : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → ρ.Wr st1.data.dmem q := fun q hq ↦ by
    rw [hdst, hlen] at hq
    exact (hρ.own _ _ (.inl ⟨cc, h1, h2, dstIn hq⟩)).2
  refine (At2.callR (B := outW) (P' := PoutW c) (H' := heap c 47) hA hm hpc' hρ.memcpy ⟨⟨hPc, hrd, hwr⟩, hρ.onStk he hrsp1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 17) (lim := retLim ++ [(16, 0, 8)])
    (clim := memcpyLim 539) (cp := []) (Rc := scratch st1.data c.S) hok
    fun st2 ⟨hup, hdf2⟩ ↦ ?_).monoR fun st2 h ↦ .inr ⟨47, _, h, μ_lt (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl⟩
  have hnsc : ∀ i < (reg st1.data .rdx).toNat,
      ¬scratch st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i) := by
    intro i hi
    rw [hlen] at hi
    rw [hdst, dstE]
    exact he.ok.not_scratch_clean hrsp1 hcl (by unfold outBytes; omega)
  obtain ⟨hcop, hso, hkept, hsaved⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hup
    (by rw [hsrc, hlen]; intro i hi; rw [addr_add]; exact hmapF _ (by simp only [frameSize]; omega))
    hnsc
  rw [hdst, hsrc, hlen] at hcop
  rw [hdst, hlen] at hso
  have hgC : gC [] [] [] E st2.data = g := rfl
  -- what the segment's part writes from `st`: the frame, the callees' stack, the slot
  set R : BitVec 64 → Prop := fun q ↦ FrameW c st1.data q ∨
    InRange (SegRun.slot c.E.base cc) outBytes q with hR
  have hs : SameOutside st.data.dmem st2.data.dmem R := fun a ha ↦ by
    refine (hso a fun h ↦ ha ?_).trans (hs1 a fun h ↦ ha ?_)
    · rcases h with h | h
      · exact .inr (dstIn h)
      · exact .inl (FrameW.of_scratch hrsp1 h)
    · rcases hLim h with h | h
      · refine .inl (FrameW.of_frame ?_)
        obtain ⟨i, hi, rfl⟩ := inRange_addr h
        exact inRange_of_lt _ (by simp only [frameSize]; omega)
      · right
        obtain ⟨i, hi, rfl⟩ := inRange_addr h
        exact inRange_of_lt _ (by unfold outBytes; omega)
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hkept
  -- the slot's bytes
  have slot8 : ∀ i < 8, st2.data.dmem.get? (SegRun.slot c.E.base cc + BitVec.ofNat 64 i) =
      some (Sym.byteOf (g 165) i) := fun i hi ↦ by
    have hnd : ¬(InRange (SegRun.slot c.E.base cc + 8#64) 576
        (SegRun.slot c.E.base cc + BitVec.ofNat 64 i) ∨
        scratch st1.data c.S (SegRun.slot c.E.base cc + BitVec.ofNat 64 i)) := by
      rintro (h | h)
      · obtain ⟨j, hj, e⟩ := inRange_addr h
        have := congrArg BitVec.toNat e
        rw [sN i (by unfold outBytes; omega), dstE, sN (8 + j) (by unfold outBytes; omega)] at this
        omega
      · exact he.ok.not_scratch_clean hrsp1 hcl (by unfold outBytes; omega) h
    rw [hso _ hnd, hm.mem 16 _ _ h16 i (by omega)]
    unfold memByte
    rw [ok_slotW i hi]
    rfl
  have slotR : ∀ i, 8 ≤ i → i < 584 →
      st2.data.dmem.get? (SegRun.slot c.E.base cc + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.fr.base + 1464#64 + BitVec.ofNat 64 i) := fun i h8 hi ↦ by
    have e1 := hcop (i - 8) (by omega)
    rw [dstE, show 8 + (i - 8) = i by omega] at e1
    rw [e1]
    have e2 : c.fb 1472 + BitVec.ofNat 64 (i - 8) = c.fr.base + 1464#64 + BitVec.ofNat 64 i := by
      rw [addr_add, addr_add, show 1472 + (i - 8) = 1464 + i by omega]
    rw [e2]
    refine hs1 _ fun h ↦ ?_
    have hf : c.fr.base + 1464#64 + BitVec.ofNat 64 i = c.fb (1464 + i) := by rw [addr_add]
    rcases hLim h with h | h
    · rw [hf, inRange_iff (by omega), fbN _ (by simp only [frameSize]; omega)] at h; omega
    · rw [hf] at h
      exact frameNotSlot (1464 + i) (by simp only [frameSize]; omega)
        (by obtain ⟨j, hj, e⟩ := inRange_addr h; rw [e]; exact inRange_of_lt _ (by
          unfold outBytes; omega))
  -- writes of `R` miss the segment's blocks and the shared reads
  have notR : ∀ p, InRegions bo p ∨ c.K.reads p → ¬R p := by
    rintro p (⟨b, hb, hin⟩ | hp') (hr | hr)
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact FrameW.not_xb he hmid hb hi hr
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact slot_not_heapish he h1 h2 hr
        (hmid.rt.heapish (List.mem_append_left _ hb) i hi)
    · exact FrameW.not_reads he hp' hr
    · exact he.read_notW (.inr (.inl hp')) (slotW hr)
  -- the segment's own cells are not written
  have cellsKept : ∀ F', cellsOf y = some F' → ∀ k' < pageCells * c.n,
      segOwn (seg0 c.s c.p c.bs cc) k' = true → CellAt st2.data.dmem (cellAddr c.pg k') (F' k') :=
    fun F' hF k' hk' ho ↦ cellAt_of_same (hmid.cells F' hF k' hk' ho) fun i hi ↦ hs _ fun hr ↦ by
      obtain ⟨-, hh, hsr⟩ := own_facts he h1 h2 hk' ho hi
      rcases hr with hr | hr
      · exact hsr (hr.scratchRet he)
      · exact (he.ownApart cc h1 h2 k' hk' ho _ (inRange_of_lt _ hi)).1 ⟨cc, h1, h2, hr⟩
  have ownsAt : ∀ c', c.lo ≤ c' → c' < c.hi → ∀ k',
      c.p.Owns (c.bs.getD c' 0) (c.bs.getD (c' + 1) 0) k' →
      k' < pageCells * c.n ∧ segOwn (seg0 c.s c.p c.bs c') k' = true := fun c' a b k' hk' ↦ by
    refine ⟨he.owned c' a b k' hk', ?_⟩
    simp only [SegRun.segOwn, seg0, ProverAsm.Model.Segments.segInit,
      ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact hk'
  have owns := ownsAt cc h1 h2
  -- each cell it owns holds the walk's end's, also when it gives up
  have ownCell : ∀ k', c.p.Owns (c.bs.getD cc 0) (c.bs.getD (cc + 1) 0) k' →
      ∃ z, CellAt st2.data.dmem (cellAddr c.pg k') z := fun k' hk' ↦
    ⟨_, cellsKept _ rfl k' (owns k' hk').1 (owns k' hk').2⟩
  -- segment `cc` ran
  have hran : SegRanL c.K c.plan c.s c.p c.bs cc c.E.base c.pg bo c.pcs st2.data.dmem := by
    have hw := hdec.walk
    have hout := hdec.out
    revert hout
    cases ho : (segOut (segMachine c.plan) r).map (·.2) with
    | none =>
      rintro ⟨h165, rfl⟩
      have hw1 : WordAt st2.data.dmem (SegRun.slot c.E.base cc) 8 (2 ^ 64 - 1) := by
        have := ProverAsm.Witness.X64.Tramp.Round.wordAt_of_wordBytes slot8
        rwa [h165] at this
      refine ⟨⟨r, hw, ?_, ?_, ?_, ?_, ?_, ownCell, fun g0 h ↦ by rw [ho] at h; cases h⟩, fun h ↦ absurd hw1 h⟩
      · rw [ho]
        exact hw1
      · intro x g0 hx
        simp [hx] at ho
      · intro g0 h
        rw [ho] at h
        cases h
      · exact fun _ ↦ rfl
      · intro b hb
        cases hb
    | some g0 =>
      rintro ⟨⟨b, rfl⟩, hob, -, hkp, hdro, himg, h165, hrows, hlen⟩
      have hb : b = true ∧ y.2.2.1.abandoned = false := by
        cases b
        · cases ho
        · cases ha : y.2.2.1.abandoned
          · exact ⟨rfl, rfl⟩
          · rw [segOut_aband ha] at ho; cases ho
      obtain ⟨rfl, hna⟩ := hb
      have hso' : (segOut (segMachine c.plan) (.ok (true, y))).map (·.2) = some y.2 :=
        segOut_kept hna
      rw [ho] at hso'
      cases hso'
      have hsx : segOut (segMachine c.plan) (.ok (true, y)) = some y := by
        obtain ⟨s0, gg⟩ := y
        change gg.2.1.abandoned = false at hna
        simp [ProverAsm.Model.Segments.segOut, segMachine, hna]
      -- the slot is the walk's objects' image
      have hmap8 : Mapped dw c.runF 8 := hob.run.choose_spec.choose_spec.choose_spec.choose_spec.1.streams.1.1
      have hwb := ProverAsm.Witness.X64.Tramp.Round.wordBytes_wordOf hmap8
      have himg2 : Img c st2.data.dmem dw (SegRun.slot c.E.base cc) 0 584 := fun i _ hi ↦ by
        by_cases h8 : i < 8
        · rw [slot8 i h8, h165, show c.src i = c.runF + BitVec.ofNat 64 i by
            simp only [Call.src, show i < 288 by omega, ↓reduceIte], hwb i h8]
        · rw [slotR i (by omega) hi]
          exact himg i (by omega) hi
      have hkp2 : ∀ p, InRegions bo p ∨ c.K.reads p → st2.data.dmem.get? p = dw.get? p :=
        fun p hp ↦ (hs p (notR p hp)).trans (hkp p hp)
      have hro2 : ∀ p, InRegions c.K.ro p → st2.data.dmem.get? p = dw.get? p := fun p hp ↦ by
        have hq := kitRo_safe he hp
        rw [hdro p hp, ← hmid.same_ro h2 hq]
        refine hs p fun hr ↦ ?_
        rcases hr with hr | hr
        · exact hq.2.2.1 (hr.scratchRet he)
        · exact hq.2.2.2.1 (slotW hr)
      obtain ⟨hout, hheap, hcap⟩ := objs_img hob hkp2 hro2 himg2
      -- a byte of the run in the slot
      have hrun : ∀ i < 288, st2.data.dmem.get? (SegRun.slot c.E.base cc + BitVec.ofNat 64 i) =
          dw.get? (c.runF + BitVec.ofNat 64 i) := fun i hi ↦ by
        have := himg2 i (Nat.zero_le _) (by omega)
        simpa only [Call.src, hi, ↓reduceIte] using this
      refine ⟨⟨.ok (true, y), hw, ?_, ?_, ?_, ?_, hmid.xbDisj.2, ownCell, fun _ _ ↦
        hrows.move (fun i hi ↦ ?_) fun p hp ↦ hkp2 p (.inl hp)⟩, fun _ ↦
          ⟨fun i hi ↦ ?_, (ProverX64V3Clmul.Execute.SegRun.Worker.wordOf_congr fun i hi ↦ ?_).trans hlen.2⟩⟩
      · rw [ho]; exact hout
      · intro x g1 hx k' hk'
        rw [hsx] at hx
        cases hx
        exact cellsKept _ rfl k' (owns k' hk').1 (owns k' hk').2
      · intro g1 h
        rw [ho] at h
        cases h
        exact ⟨hheap, hcap⟩
      · intro h
        rw [ho] at h
        cases h
      · rw [addr_add, addr_add]
        exact hrun _ (by omega)
      · rw [addr_add, hrun _ (by omega), ← addr_add]
        exact hlen.1 i hi
      · rw [addr_add, hrun _ (by omega), ← addr_add]
  have hBet : Between c (cc + 1) σ' (blU bl cc bo) st2.data := by
    refine hmid.finish h1 h2 hk2 hs (fun q hq ↦ ?_) (fun q hq hf ↦ ?_) ?_ hran
    · rcases hq with hq | hq
      · rcases hq.scratch he with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr hq)
    · rcases hq with hq | hq
      · exact (foot_facts he h2.le hmid.rt hmid.kept hf).2.2 (hq.scratchRet he)
      · rcases hf with ⟨c', a, b, hf | hf⟩ | ⟨bb, hbb, hin⟩ | hf | hf | hf
        · exact absurd (slot_eq he h2 (by omega) hq hf) (by omega)
        · obtain ⟨k', hk', hin⟩ := hf
          obtain ⟨a1, a2⟩ := ownsAt c' a (by omega) k' hk'
          exact (he.ownApart c' a (Nat.lt_trans b h2) k' a1 a2 q hin).1 ⟨cc, h1, h2, hq⟩
        · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
          exact slot_not_heapish he h1 h2 hq
            (hmid.rt.heapish (List.mem_append_right _ hbb) i hi)
        · exact he.read_notW (.inr (.inl hf)) (slotW hq)
        · exact (he.tabW hf).2.2.2 (slotW hq)
        · exact (kitRo_safe he hf).2.2.2.1 (slotW hq)
    · refine hrt1.keep hso hkept (fun a ha ↦ ?_) fun a ha ↦ ha.elim
        (fun ha ↦ hmapS.isSome_of_inRange (dstIn ha)) fun ha ↦ hpre.1.isSome_of_scratch (le_refl _) ha
      rcases ha with ha | ha
      · have hq := dstIn ha
        refine ⟨fun ho ↦ slot_not_heapish he h1 h2 hq (hmid.rt.own a ho), ?_⟩
        rintro ⟨l, hl, i, hi, rfl⟩
        exact he.got_notW hl hi (slotW hq)
      · exact he.ok.safe_scratch hmid.rt.own hrsp1 (scratch_ret ha)
  have hB16 : outW.rs.take 16 = segRs := rfl
  refine ⟨⟨fun a ha ↦ hso a fun h ↦ ha ?_, fun a h ↦ .inl (.inl (he.ok.scratch_out hrsp1 h)),
      fun r' b n' hr i hi h ↦ ?_, hkept, fun r' hr ↦ hsaved r' hr⟩,
    (fun x hx ↦ by cases hx), fresh2_none (by decide), ?_, ?_, fun a h ↦ ?_,
    ⟨cc, σ', blU bl cc bo, h1, h2, hgh, hBet, hdf2⟩⟩
  · rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := inRange_addr h
      have e := sN (8 + j) (by unfold outBytes; omega)
      rw [← dstE] at e
      refine .inl ⟨_, List.mem_singleton_self _, _, _, h16, ?_, ?_⟩ <;> dsimp only [memcpyLim] <;>
        rw [e, sE] <;> omega
    · exact .inr (.inl h)
  · have hr17 : r' < 17 := by
      have := regions_lt (B := slot.toCut) hr
      simpa [slot, ocut, segRs, entryRs, envRs] using this
    by_cases h16' : r' = 16
    · subst h16'
      rw [h16] at hr
      cases hr
      exact he.ok.not_scratch_clean hrsp1 hcl hi h
    · exact he.ok.not_scratch_clean hrsp1
        (seg_clean16 he hbg hgh h2 (B := slot) rfl (by omega) hr) hi h
  · exact slot_aliases rfl rfl rfl hgh h166
  · intro q hq
    simp only [outW, ocut, List.mem_singleton] at hq
    subst hq
    show (g 39).toNat < _
    rw [hpost.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hpost.nlt (by decide))]
    exact hpost.nlt
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) hcv h)
    · exact .inr (.inl h)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
