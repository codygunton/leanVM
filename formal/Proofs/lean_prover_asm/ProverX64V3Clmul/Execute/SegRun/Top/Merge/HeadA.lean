module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.LoopEntry
public import Elf.X64.Sym.LoadBytes

/-!
# `merge`'s head in `segments::run` (x86-64): the facts at `cAllocA`

`HeadA`: `MergeHead`'s facts but its pc, after the head's leaf and `__rust_alloc(8 nn, 8)`: the
frame's word `240` now `j + 1`, the runtime at `σ'`, `Sofar` with the call's live blocks and `end`'s
block `xb` (none if the allocation failed), the frame's saved words.

`HeadA.of_head`: from `MergeHead` (memory `d`), the leaf (memory `d1`: kept, changed only in
`limH`, `j + 1` at `240`) and the call (`Allocated`, from RSP `R - 8`). The leaf and the call are
steps (`Step.leaf`, `Step.alloc`, composed by `Step.trans`): the environments and the objects
carry over (`RunEnv.step`, `ArgsEnv.step`, `ObjsHeld.step`); the frame's words off `limH` by
`FrameKeep`; the bytes of the function's own blocks, the outputs' and the kit's data by `Safe`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segmentCount reach
  execDriver segMachine)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs mergedSeg mergeMems PredAt
  ArgsAt)
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)
open ProverX64V3Clmul.Execute.WalkMem (memBytes)
open ProverX64V3Clmul.Trace (add_ofNat_apply)

public section

variable [Host] {c : Ctx}

/-- **Steps compose.** -/
theorem Step.trans {σ σ1 σ2 : RtState} {d d1 d2 : DataMem} (h1 : Step c σ d σ1 d1)
    (h2 : Step c σ1 d1 σ2 d2) : Step c σ d σ2 d2 := by
  have unm : ∀ p, (d1.get? p).isNone → (d.get? p).isNone := fun p hp ↦ by
    cases e : d.get? p with
    | none => rfl
    | some v => exact (isSome_isNone (h1.kept p (by rw [e]; rfl)) hp).elim
  have own1 : ∀ p, σ1.own p ∨ (d1.get? p).isNone → σ.own p ∨ (d.get? p).isNone := fun p h ↦
    h.elim (h1.own p) fun h ↦ .inr (unm p h)
  refine ⟨fun p h ↦ h2.kept p (h1.kept p h),
    fun p hp ↦ (h2.safe p (Safe.step h1 hp)).trans (h1.safe p hp),
    fun p ho ↦ own1 p (h2.own p ho), fun x hx ↦ h2.live x (h1.live x hx), fun x hx hnx ↦ ?_⟩
  by_cases hx1 : x ∈ σ1.live
  · exact h1.fresh x hx1 hnx
  · obtain ⟨hpos, hb⟩ := h2.fresh x hx hx1
    exact ⟨hpos, fun p hp ↦ own1 p (hb p hp)⟩

/-! The frame's words the merge's head keeps, moved by `fw`: a word of the frame off the words
the head and the copy loops change (at `88`, `128`, `168` and `240`) moves from `d` to `d'`. -/

/-- **The frame's saved words move** (`fw`). -/
theorem saved_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    (h : Saved c d) : Saved c d' := by
  obtain ⟨hsv, hret⟩ := h
  have hlen : savedRegs.length = 6 := rfl
  exact ⟨fun i hi ↦ fw (hsv i hi) (by omega) (by omega), fw hret (by decide) (by decide)⟩

/-- **The loop head's frame slots move** (`fw`). -/
theorem slots_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {it : BitVec 64} (h : HeadSlots c it d) : HeadSlots c it d' :=
  ⟨fw h.ma (by decide) (by decide), fw h.ra (by decide) (by decide),
    fw h.la (by decide) (by decide), fw h.res (by decide) (by decide),
    fw h.pl (by decide) (by decide), fw h.plan8 (by decide) (by decide),
    fw h.plan16 (by decide) (by decide), fw h.plan40 (by decide) (by decide),
    fw h.plan32 (by decide) (by decide), fw h.links (by decide) (by decide),
    fw h.g (by decide) (by decide), fw h.prog (by decide) (by decide),
    fw h.counts (by decide) (by decide), fw h.rows (by decide) (by decide),
    fw h.inTask (by decide) (by decide), fw h.zero (by decide) (by decide),
    fw h.mask (by decide) (by decide), fw h.anon (by decide) (by decide)⟩

/-- **The merge's setup words move** (the prediction's copies, `nn` and its masks; `fw`). -/
theorem setup_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {p : Prediction Arg}
    (h : let nn := min p.at2.cursors.length p.dcur.length
      nn < 2 ^ 60 ∧ WordAt d (c.R + 224#64) 8 nn ∧ WordAt d (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d (c.R + 896#64) 4 p.at2.fp ∧ WordAt d (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d (c.R + 700#64) 4 p.stride ∧ WordAt d (c.R + 692#64) 4 p.dnf) :
    let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt d' (c.R + 224#64) 8 nn ∧ WordAt d' (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d' (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d' (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d' (c.R + 896#64) 4 p.at2.fp ∧ WordAt d' (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d' (c.R + 700#64) 4 p.stride ∧ WordAt d' (c.R + 692#64) 4 p.dnf := by
  obtain ⟨hnn, h224, h312, h952, h248, h896, h696, h700, h692⟩ := h
  exact ⟨hnn, fw h224 (by decide) (by decide), fw h312 (by decide) (by decide),
    fw h952 (by decide) (by decide), fw h248 (by decide) (by decide),
    fw h896 (by decide) (by decide), fw h696 (by decide) (by decide),
    fw h700 (by decide) (by decide), fw h692 (by decide) (by decide)⟩

/-- **The bounds' words move** (`fw`), memory agreeing on the bounds' block (`hag`). -/
theorem bounds_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {n : Nat} {own : List Region}
    (hag : ∀ bp : BitVec 64, (bp, 8 * (segmentCount n c.threads + 1)) ∈ own →
      ∀ x, InRange bp (8 * (segmentCount n c.threads + 1)) x → d'.get? x = d.get? x)
    (h : ∃ bp : BitVec 64,
      WordAt d (c.R + 112#64) 8 bp.toNat ∧
      WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)) :
    ∃ bp : BitVec 64,
      WordAt d' (c.R + 112#64) 8 bp.toNat ∧
      WordAt d' (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d' (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d' (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d' (c.R + 72#64) 8 (segmentCount n c.threads) := by
  obtain ⟨bp, h112, h80, hbs, hbo, h424, h72⟩ := h
  exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
    fun i hi ↦ WordAt.of_agree (hbs i hi) fun k hk ↦ hag bp hbo _ (inRange_off (by omega)),
    hbo, fw h424 (by decide) (by decide), fw h72 (by decide) (by decide)⟩

/-- **`HeadA` (`cAllocA`, 2259)**: `MergeHead`'s facts but its pc, the frame's word `240` at
`j + 1`, the runtime at `σ`, memory `d`; `Sofar` with `end`'s block `xb` beside the function's
blocks; the frame's saved words. -/
structure HeadA (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own xb : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) : Prop where
  sofar : Sofar c σ (xb ++ (bl ++ own)) tb d
  saved : Saved c d
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it d
  env : RunEnv c σ tb d ∧ ArgsEnv c σ d
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt d (c.R + 328#64) hc hd p ∧ ArgsAt d (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt d (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt d (c.R + 256#64) 8 hd.ptr.toNat
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt d (c.R + 224#64) 8 nn ∧ WordAt d (c.R + 312#64) 8 (8 * nn) ∧
    WordAt d (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt d (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt d (c.R + 896#64) 4 p.at2.fp ∧ WordAt d (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt d (c.R + 700#64) 4 p.stride ∧ WordAt d (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt d (c.R + 112#64) 8 bp.toNat ∧
    WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt d (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (ob : BitVec 64)
      (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ j < gs.length ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w ∧
    Fits w.1 w.2.1 (gs.drop j) ∧
    ObjsHeld c σ tb d w (c.es0 ++ es') bl ∧
    (∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < j then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt d (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (j ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2
        (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q ∨ InRegions c.KS.ro q) ∧
    (ob, outBytes * gs.length) ∈ own ∧ (∀ i < gs.length, obl i ⊆ own) ∧
    WordAt d (c.R + 24#64) 8 ob.toNat ∧
    WordAt d (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt d (c.R + 16#64) 8 gs.length ∧
    WordAt d (c.R + 240#64) 8 (j + 1) ∧
    WordAt d (c.R + 176#64) 8 (slot ob j).toNat
  ownLive : ∀ b ∈ own ++ xb, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own ++ xb)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own ++ xb) ∧ Mapped d (c.R - 8#64) 2456 ∧
    Mapped d c.ma memBytes ∧ Mapped d c.ra runBytes

/-- **`HeadA` from `MergeHead`** (memory `st`'s), the head's leaf (memory `m1`'s: kept, changed
only in `limH` of the template's environment `E`, region `0` the frame; `j + 1` at `240`,
`h240`) and `__rust_alloc(8 nn, 8)` from RSP `R - 8` (`hal`): `end`'s block `xb` the result's
`8 nn` bytes, none if it is `0`, apart from the frame, the objects and the function's blocks (its
bytes were the runtime's or unmapped). The workers' lines stay off the blocks
(`LinesOffLv.of_handed`, the lines live: `hlive`). -/
theorem HeadA.of_head (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {m1 m2 : MachineData}
    (hk1 : Kept st.data.dmem m1.dmem) (hsoL : SameOutside st.data.dmem m1.dmem (InLim E limH))
    (h240 : WordAt m1.dmem (c.R + 240#64) 8 (j + 1)) (hrsp : rspOf m1 = c.R - 8#64)
    {σ' : RtState} {q : BitVec 64} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' m1 m2 q
      (8 * min p.at2.cursors.length p.dcur.length) al)
    {lines : Nat → BitVec 64 × Nat} (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) :
    ∃ xb, (q = 0 ∧ xb = [] ∨ q ≠ 0 ∧ xb = [(q, 8 * min p.at2.cursors.length p.dcur.length)]) ∧
      HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem ∧
      LinesOffLv c.threads lines (xb ++ (bl ++ own)) := by
  set d := st.data.dmem
  have hso := hM.base.sofar
  have hW : ∀ x, InLim E limH x → scratch c.m0 (c.S + segRunFrame) x := fun x hx ↦
    frameLim_scratch hso h0 (by decide) hx
  have hS1 : Step c σ d σ m1.dmem :=
    Step.leaf hk1 hsoL fun x hx ↦ scratchRet_of_scratch (hW x hx)
  have hso1 : Sofar c σ (bl ++ own) tb m1.dmem := hso.write (fun x hx ↦ .inl (hW x hx)) hsoL hk1
  have henv1 := hM.env.1.step hL hso hS1
  have hS : Step c σ d σ' m2.dmem := Step.trans hS1 (Step.alloc hrsp hal)
  have hfr12 : ∀ x, InRange (c.R - 8#64) 2456 x → m2.dmem.get? x = m1.dmem.get? x :=
    fun x hx ↦ alloc_frame hL hso1 hrsp hal.1 hx
  have hfr : FrameKeep c d m2.dmem := frameKeep_head hso h0 hsoL hfr12
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧ (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt m2.dmem (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    frame_word hfr hw hon fun i hi ↦ by unfold AvH; omega
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 →
      (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧ (o + k ≤ 240 ∨ 248 ≤ o) →
      SegWalk.AgreeAt d m2.dmem (c.R + BitVec.ofNat 64 o) k := fun hon hav ↦
    frame_agree hfr hon fun i hi ↦ by unfold AvH; omega
  have hlive : ∀ x ∈ own, x ∈ σ.live := fun x hx ↦ (hM.ownLive x hx).1
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → m2.dmem.get? x = d.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ hS.safe x (hso.live_safe (hlive r (hL hr)) hin)
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)
  -- the frame's, the objects' and the function's blocks' bytes: good, none empty
  have goodL : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own,
      0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x := by
    have hobj : ∀ r ∈ objRegions c, ∀ x, InRange r.1 r.2 x → Good σ d x := fun r hr x hx ↦ by
      have hw := hso.wOk x (.inr ⟨r, List.mem_append_left _ hr, hx⟩)
      exact ⟨hw.1, hw.2.2.2.2⟩
    have hlv : ∀ r ∈ bl ++ own, 0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x := fun r hr ↦
      ⟨(hso.apart.2.2 r (hso.live_of_lv hr)).2.2.2.2.1,
        fun x hx ↦ live_good hso.apart (hso.live_of_lv hr) hx⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ⟨Nat.succ_pos _, fun x hx ↦ hso.stack_good (hso.frame_stack hx)⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
      · exact hlv r (List.mem_append_left _ hr)
    · exact hlv r (List.mem_append_right _ hr)
  -- the facts but `Sofar` and `end`'s block
  have hcore : ∀ xb, Sofar c σ' (xb ++ (bl ++ own)) tb m2.dmem →
      (∀ b ∈ xb, b ∈ σ'.live ∧ 0 < b.2) → Disjoint xb →
      (∀ b ∈ xb, 0 < b.2 ∧ ∀ x, InRange b.1 b.2 x → σ.own x ∨ (d.get? x).isNone) →
      HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem := by
    intro xb hsoX hxb hxbD hxbA
    have apN : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
        (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ b ∈ xb, Apart r.1 r.2 b.1 b.2 :=
      fun r hr b hb ↦ apart_of_inRange (goodL r hr).1 (hxbA b hb).1 fun x h1 h2 ↦ by
        have hg := (goodL r hr).2 x h1
        rcases (hxbA b hb).2 x h2 with ho | hn
        · exact hg.1 ho
        · exact isSome_isNone hg.2 hn
    have hsubL : ∀ r ∈ bl ++ own, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes),
        (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl ++ own := fun r hr ↦ by
      rcases List.mem_append.mp hr with h | h <;> simp [h]
    refine ⟨hsoX, ?_, hM.pass, hM.passE, ?_, ⟨hM.env.1.step hL hso hS, hM.env.2.step hS⟩, hM.fit,
      ?_, ?_, ?_, ?_, fun b hb ↦ ?_,
      LoopEntry.disjoint_append_iff.mpr ⟨hM.disj, hxbD, fun r hr ↦ apN r (hsubL r hr)⟩, ?_⟩
    · -- the saved words
      exact saved_of_frame (fun hw hon hav ↦ fw hw hon hav.2) hM.base.saved
    · -- the slots
      obtain ⟨it, h⟩ := hM.slots
      exact ⟨it, slots_of_frame (fun hw hon hav ↦ fw hw hon hav.2) h⟩
    · -- the prediction
      obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256⟩ := hM.pred
      refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_)
        (fun i hi k hk ↦ ?_), hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs,
        hds, has, fw h480 (by omega) (by omega), fw h256 (by omega) (by omega)⟩
      · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
      · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
      · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
    · -- the setup's words
      exact setup_of_frame (fun hw hon hav ↦ fw hw hon hav.2) hM.setup
    · -- the bounds
      exact bounds_of_frame (fun hw hon hav ↦ fw hw hon hav.2)
        (fun _ hbo x hx ↦ hS.safe x (hso.live_safe (hlive _ hbo) hx)) hM.bounds
    · -- the model
      obtain ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
        h16, -, h176⟩ := hM.model
      have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
          InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
          m2.dmem.get? x = d.get? x := fun i hi x hx ↦ by
        rcases hx with hx | hx | hx | hx
        · exact hS.safe x (hso.live_safe (hlive _ hob) hx)
        · exact inOwn _ (hobl i hi) x hx
        · exact hS.safe x (hM.env.1.kit_safe (.inl hx))
        · exact hS.safe x (hM.env.1.kit_safe (.inr hx))
      refine ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits,
        hobj.step hL hso hM.env.1 hbl hS, fun i g hg ↦ ?_, hob, hobl, fw h24 (by omega) (by omega),
        fw h104 (by omega) (by omega), fw h16 (by omega) (by omega), ?_,
        fw h176 (by omega) (by omega)⟩
      · have hi : i < gs.length := by
          by_contra hn
          rw [List.getElem?_eq_none (by omega)] at hg
          cases hg
        have ho := hoth i g hg
        dsimp only at ho ⊢
        obtain ⟨⟨x, hO, hx⟩, hH, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
        exact ⟨⟨x, outAt_keep hi hH hO (hagO i hi), hx⟩, heap_keep hi hH (hagO i hi), fx, fp,
          ctrl, tt, cp, nch, addr,
          fixups_keep hi hF hin fun x hx ↦ hagO i hi x
            (hx.elim .inl fun h ↦ .inr (h.elim .inl fun h ↦ .inr (.inl h))), hin⟩
      · -- `240`: the leaf's `j + 1`, kept by the call
        exact WordAt.of_agree h240 fun i hi ↦ hfr12 _ (hso.frame_hi (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_off0 (by omega)))
    · -- the function's blocks and `end`'s
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨hS.live b (hlive b hb), (hM.ownLive b hb).2⟩
      · exact hxb b hb
    · obtain ⟨hdj, hm1, hm2, hm3⟩ := hM.objs
      exact ⟨LoopEntry.disjoint_append_iff.mpr ⟨hdj, hxbD, apN⟩, fun i hi ↦ hS.kept _ (hm1 i hi),
        fun i hi ↦ hS.kept _ (hm2 i hi), fun i hi ↦ hS.kept _ (hm3 i hi)⟩
  rcases hso1.alloc hrsp henv1.table.1 hal with ⟨hq, hs2⟩ | ⟨hq, hs2⟩
  · exact ⟨[], .inl ⟨hq, rfl⟩,
      hcore [] hs2 (fun b hb ↦ absurd hb List.not_mem_nil)
        ⟨fun r hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
        (fun b hb ↦ absurd hb List.not_mem_nil), hlo⟩
  · obtain ⟨hpost, hcase, -⟩ := hal
    rcases hcase with ⟨hq0, -⟩ | ⟨-, hH, -, hl⟩
    · exact absurd hq0 hq
    · have hmem : (q, 8 * min p.at2.cursors.length p.dcur.length) ∈ σ'.live := by
        rw [hl]; exact List.mem_cons_self
      have hnx : (q, 8 * min p.at2.cursors.length p.dcur.length) ∉ σ.live := by
        have hnd := nodup_live hpost.2.2.1
        rw [hl] at hnd
        exact (List.nodup_cons.mp hnd).1
      have hfr' := hS.fresh _ hmem hnx
      refine ⟨_, .inr ⟨hq, rfl⟩,
        hcore _ hs2 (fun b hb ↦ ?_) ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩ (fun b hb ↦ ?_),
        LinesOffLv.of_handed (S := c.S + WalkMem.walkFrame) (σ' := σ') (m' := m2)
          (G := fun _ ↦ False) hlo hso1.apart hlines (fun _ h ↦ False.elim h) fun b hb ↦ ?_⟩
      · rw [List.mem_singleton] at hb
        subst hb
        exact ⟨hmem, hfr'.1⟩
      · rw [List.mem_singleton] at hr
        subst hr
        exact (hpost.2.2.1.2.2 _ hmem).2.1
      · rw [List.mem_singleton] at hb
        subst hb
        exact hfr'
      · rw [List.mem_singleton] at hb
        subst hb
        exact hH

omit [Host] in
/-- A word of `8` bytes a symbolic load reads. -/
theorem wordAt_of_loadInt {d : DataMem} {a x : BitVec 64}
    (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : WordAt d a 8 x.toNat := by
  have hb := bytesAt_of_loadInt h
  refine wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := hb i (by simpa using hi)
  rw [this, List.getElem_map, List.getElem_range, NativeRustcX64.Sym.byteOf, Nat.pow_mul]

/-- **The call leaf's `j + 1` at the frame's word `240`** (`wHead_load248`), from `j` there at
`cHead`, `j + 1` below `2 ^ 64`. -/
theorem head_240 {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead P g st) {j : Nat}
    (h240 : WordAt st.data.dmem (c.R + 240#64) 8 j) (hj : j + 1 < 2 ^ 64)
    (h0 : (cHead.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456))
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) wHead.S2 st1.data) :
    WordAt st1.data.dmem (c.R + 240#64) 8 (j + 1) := by
  have hb0 : (cHead.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  obtain ⟨hl, -⟩ := hm.loadSym_ro hA.wf h0 (o := 248) (n := 8) (by omega) (by omega)
  rw [wHead_load248, eval_mkBytes] at hl
  have hv : Sym.bytesOf (j1.eval (cHead.envAt c.k g st.data)) 0 8 = BitVec.ofNat 64 (j + 1) := by
    unfold Sym.bytesOf
    show BitVec.ofNat 64 ((BinOp.apply .add .W64 ((cHead.envAt c.k g st.data).load 0 (240 + 8) 8)
      (BitVec.ofNat 64 1)).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 8)) = _
    rw [frame_load hb0 h240, add_ofNat_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show j + 1 < 2 ^ (8 * 8) from hj)]
  rw [hv] at hl
  have hw := wordAt_of_loadInt hl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at hw
  rw [← frame_add c 240]
  exact hw

/-- **The facts at `cAllocA`**: `HeadA` for some runtime and `end`'s block the result's (RAX's)
`8 nn` bytes, none if it is `0`; the workers' lines off the blocks. -/
@[expose] def HeadAP (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun _ m ↦
  ∃ σ' xb, (reg m .rax = 0 ∧ xb = [] ∨
      reg m .rax ≠ 0 ∧ xb = [(reg m .rax, 8 * min p.at2.cursors.length p.dcur.length)]) ∧
    HeadA c s t yp p n j es' bl own xb σ' tb m.dmem ∧
    LinesOffLv c.threads lines (xb ++ (bl ++ own))

/-- **From `MergeHead` to `cAllocA`**: `wHead`'s call leaf (`head_step`'s `k2`, `0 < nn`) calls
`__rust_alloc(8 nn, 8)` and returns to `cAllocA` with `HeadAP`; the leaf writes `j + 1` at the
frame's word `240` (`head_240`). The workers' lines off the function's blocks (`hlo`) and live
(`hlines`): from `MergeHead`'s caller. -/
theorem mergeHead_toA (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {g : Nat → BitVec 64} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st)
    (hpos : 0 < min p.at2.cursors.length p.dcur.length)
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) wHead.S2 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (cHead.envAt c.k g st.data) limH))
    (hpc : Stop.Ok (cHead.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2259))
    {lines : Nat → BitVec 64 × Nat} (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA
      (HeadAP c s t yp p n j es' bl own tb lines)
      (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2) st1 := by
  set E := cHead.envAt c.k g st.data
  obtain ⟨⟨it, hg⟩, -⟩ := hA.p
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have h0 : E.regions[0]? = some (c.R - 8#64, 2456) :=
    show (cHead.regions g)[0]? = _ by rw [hRH]; rfl
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ wHead_callRegs.1]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨L, h240, h424, hjL, -⟩ := mergeHead_words hM
  have h240' := head_240 hA h240 (by have := wordAt8_lt h424; omega) h0 hm
  refine mergeHead_allocA hL hRA hM hA hpos hm hsoL hpc fun st2 σ' al hal _ ↦ ?_
  obtain ⟨xb, hxb, hH, hlo'⟩ := HeadA.of_head hL hM h0 hk1 hsoL h240' hrsp1 hal hlo hlines
  exact ⟨σ', xb, hxb, hH, hlo'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
