module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.AllocB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.RunSteps

/-!
# `merge`'s head in `segments::run` (x86-64): the facts past `run.steps += r.steps`

`HeadB`: `HeadA`'s facts with the objects holding the run whose steps are `run.steps + r.steps`
(`segments.rs:374`; `r` output `j`'s run, segment `j` of the model, `g`). `xb` the function's
extra blocks (`end`'s `A`, then `start_of`'s `B`).

- `HeadA.setSteps`: `wSteps`'s leaf writes the `Run`'s steps word (the new word the sum,
  `hv`) and the call's stack: the objects by `ObjsHeld.setSteps`, the rest by agreement off the
  steps word (`Layout.stepsWord_off`: no constant read is the `Run`'s; the live blocks apart from
  the objects, `Sofar.objsLive`) and off the call's stack (safe);
- `HeadB.of_step`: across a step that keeps the frame and makes the new blocks `nb` live (as
  `HeadA.of_step`): `__rust_alloc(8 len, 8)`'s `B`;
- `HeadB.merge_none`: with the steps word past `MAX_STEPS`, the model's merge of `j` fails.

`Sofar.congr` (the call's blocks up to order) and `AEnd.agree` are the pieces they share.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segmentCount reach
  execDriver segMachine segMerge)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs mergedSeg mergeMems PredAt
  ArgsAt)
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)
open ProverX64V3Clmul.Execute.WalkMem (memBytes)

public section

variable [Host] {c : Ctx}

/-- **`Sofar` with the call's blocks up to order** (`lv'` and `lv` with the same members). -/
theorem Sofar.congr {σ : RtState} {lv lv' : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) (hlv : ∀ b, b ∈ lv' ↔ b ∈ lv) : Sofar c σ lv' tb d :=
  { h with
    swap := fun b ↦ (h.swap b).trans (by simp only [List.mem_append, hlv])
    handed := fun b hb ↦ h.handed b ((hlv b).mp hb)
    fresh := fun b hb ↦ h.fresh b ((hlv b).mp hb)
    wOk := fun p hp ↦ h.wOk p (hp.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r,
      (List.mem_append.mp hr).elim (List.mem_append_left _) fun h' ↦
        List.mem_append_right _ ((hlv r).mp h'), hin⟩) }

/-- **`end`'s block where memory agrees** on the frame's word `128` and on `ab`'s bytes. -/
theorem AEnd.agree {p : Prediction Arg} {b : Nat} {ab : List Region} {d d' : DataMem}
    (h : AEnd c p b ab d)
    (h128 : ∀ i < 8, d'.get? (c.R + 128#64 + BitVec.ofNat 64 i) =
      d.get? (c.R + 128#64 + BitVec.ofNat 64 i))
    (hab : ∀ x, InRegions ab x → d'.get? x = d.get? x) : AEnd c p b ab d' := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h
  refine ⟨a, WordAt.of_agree h1 h128, h2, h3, fun i hi ↦ WordAt.of_agree (h4 i hi) fun k hk ↦
    hab _ ⟨(a, 8 * min p.at2.cursors.length p.dcur.length), ?_, ?_⟩⟩
  · rw [h3 (by omega)]
    exact List.mem_singleton_self _
  · dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega)

/-- **`HeadB` (from `cSteps`'s leaf on)**: `HeadA`'s facts, the objects holding `w` with its run's
steps `w`'s plus segment `j`'s (`g`, output `j`'s run's), `run.steps += r.steps`. -/
structure HeadB (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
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
    WordAt d (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt d (c.R + 256#64) 8 hd.ptr.toNat ∧
    ∀ (ob : BitVec 64) (L : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
      WordAt d (c.R + 16#64) 8 L → ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L)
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
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ gs[j]? = some g ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w ∧
    Fits w.1 w.2.1 (gs.drop j) ∧
    ObjsHeld c σ tb d (w.1, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2)
      (c.es0 ++ es') bl ∧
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
    (ob, outBytes * gs.length) ∈ own ∧ OutsHeld c yp own ob obl gs.length d ∧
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
  /-- Output `j`'s streams' block is not the outputs' block (`MergeHead.strOff`). -/
  strOff : StreamsOff c j d

/-- A byte of the `Run`'s steps word is a byte of the `Run`. -/
theorem stepsWord_in {x : BitVec 64} (hx : InRange (c.ra + 264#64) 8 x) :
    InRange c.ra runBytes x := by
  obtain ⟨k, hk, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off0 (by show 264 + k < 288; omega)

/-- **`HeadB` from `HeadA` across `wSteps`'s leaf** (memory `d0` to `d`, the runtime unchanged):
memory kept, changed only at `W`, which is the `Run`'s steps word or the call's stack (`hW`), the
frame's bytes kept but the word at `88` (`hfr`); the steps word now `v`, the sum of the `Run`'s
steps and output `j`'s run's modulo `2 ^ 64` (`hv`), which is the model's sum (`Fits`). The
links' static empty group, if used, is apart from the `Run` (`ObjsHeld`'s `EmptyGroupOk`). -/
theorem HeadA.setSteps (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {σ : RtState}
    {tb : Option GPowHdr} {d0 d : DataMem} (hH : HeadA c s t yp p n j es' bl own xb σ tb d0)
    (hk : Kept d0 d) {W : BitVec 64 → Prop} (hso : SameOutside d0 d W)
    (hW : ∀ q, W q → InRange (c.ra + 264#64) 8 q ∨ scratch c.m0 (c.S + segRunFrame) q)
    (hfr : ∀ t, t < 2448 → (t < 88 ∨ 92 ≤ t) →
      d.get? (c.R + BitVec.ofNat 64 t) = d0.get? (c.R + BitVec.ofNat 64 t))
    {v : Nat} (hn : WordAt d (c.ra + 264#64) 8 v)
    (hv : ∀ (o : BitVec 64) (a b : Nat), WordAt d0 (c.R + 176#64) 8 o.toNat →
      WordAt d0 (c.ra + 264#64) 8 a → WordAt d0 (o + 264#64) 8 b → v = (b + a) % 2 ^ 64) :
    HeadB c s t yp p n j es' bl own xb σ tb d := by
  have hso0 := hH.sofar
  have hnwO := hH.objs.1.1
  have hpwO := hH.objs.1.2
  have hnwR : NoWrap c.ra runBytes := hnwO (c.ra, runBytes) (by simp)
  have hnwM : NoWrap c.ma memBytes := hnwO (c.ma, memBytes) (by simp)
  have hnwL : NoWrap c.la 24 := hnwO (c.la, 24) (by simp)
  have apMR : Apart c.ma memBytes c.ra runBytes :=
    pairwise_apart hpwO (x := (c.ma, memBytes)) (y := (c.ra, runBytes)) (by simp) (by simp)
      fun h ↦ absurd (Prod.mk.inj h).2 (by decide)
  have apLR : Apart c.la 24 c.ra runBytes :=
    pairwise_apart hpwO (x := (c.la, 24)) (y := (c.ra, runBytes)) (by simp) (by simp)
      fun h ↦ absurd (Prod.mk.inj h).2 (by decide)
  -- a byte of a region apart from the `Run` is off its steps word
  have notRun : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k → Apart a k c.ra runBytes →
      ∀ x, InRange a k x → ¬ InRange (c.ra + 264#64) 8 x := fun hnw hap x hx hs ↦
    notInRange_of_apart hap hnw hnwR hx (stepsWord_in hs)
  have memL : ∀ r ∈ bl ++ own ++ xb, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes),
      (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl ++ own ++ xb := fun r hr ↦ by
    simp only [List.mem_append] at hr ⊢
    tauto
  have memLv : ∀ r ∈ bl ++ own ++ xb, r ∈ xb ++ (bl ++ own) := fun r hr ↦
    List.mem_append.mpr (List.mem_append.mp hr).symm
  -- the function's blocks, `xb` among them, are apart from the `Run` (`objsLive`)
  have lvOff : ∀ r ∈ bl ++ own ++ xb, ∀ x, InRange r.1 r.2 x → ¬ InRange (c.ra + 264#64) 8 x :=
    fun r hr ↦ notRun (hnwO r (memL r hr)) (apart_swap (hso0.objsLive (c.ra, runBytes)
      (by simp [objRegions]) r (hso0.live_of_lv (memLv r hr))))
  have hwS : ∀ x, InRange (c.ra + 264#64) 8 x → Wable c (xb ++ (bl ++ own)) x := fun x hx ↦
    .inr ⟨(c.ra, runBytes), List.mem_append_left _ (by simp [objRegions]), stepsWord_in hx⟩
  -- memory agrees off the steps word and the call's stack
  have ag : ∀ x, ¬ InRange (c.ra + 264#64) 8 x → ¬ scratchRet c.m0 (c.S + segRunFrame) x →
      d.get? x = d0.get? x := fun x h1 h2 ↦ hso x fun hw ↦
    (hW x hw).elim h1 fun h ↦ h2 (scratchRet_of_scratch h)
  have fw : ∀ {o k v : Nat}, WordAt d0 (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 92 ≤ o) → WordAt d (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (by omega) (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → (o + k ≤ 88 ∨ 92 ≤ o) →
      SegWalk.AgreeAt d0 d (c.R + BitVec.ofNat 64 o) k := fun hon hav i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega)
  have agLive : ∀ r ∈ bl ++ own, ∀ x, InRange r.1 r.2 x → d.get? x = d0.get? x := fun r hr x hx ↦
    ag x (lvOff r (List.mem_append_left _ hr) x hx)
      (hso0.live_safe (hso0.live_of_lv (List.mem_append_right _ hr)) hx).2
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d.get? x = d0.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ agLive r (List.mem_append_right _ (hL hr)) x hin
  -- the environments' and the kit's bytes: off the steps word (`RunOff`, `TABLE`, the `Mem`)
  have agR : ∀ x, RunFoot c tb x → d.get? x = d0.get? x := fun x hx ↦ by
    refine ag x (fun hs ↦ ?_) (RunFoot.safe hL hso0 hH.env.1 hx).2
    obtain ⟨o1, o2, o3, o4, o5, o6, -, -, -, -⟩ := hL.stepsWord_off hs
    rcases hx with h | h | h | ⟨q, hq, h⟩ | h | h | h | ⟨q, hq, h⟩
    · exact o1 h
    · exact (hso0.wOk x (hwS x hs)).2.1 h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
      refine notRun hnwM apMR _ ?_ hs
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by show 728 + i < 768; omega)
    · exact o2 q hq h
    · exact o3 h
    · exact o4 h
    · exact o5 h
    · exact o6 q hq h
  have agA : ∀ x, ArgsFoot x → d.get? x = d0.get? x := fun x hx ↦ by
    refine ag x (fun hs ↦ ?_) (ArgsFoot.safe hH.env.2 hx).2
    obtain ⟨-, -, -, -, -, -, o7, o8, -, -⟩ := hL.stepsWord_off hs
    rcases hx with h | ⟨q, hq, h⟩
    · exact o7 h
    · exact o8 q hq h
  have agK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → d.get? x = d0.get? x := fun x hx ↦ by
    refine ag x (fun hs ↦ ?_) (hH.env.1.kit_safe hx).2
    obtain ⟨-, -, -, -, -, -, -, -, o9, o10⟩ := hL.stepsWord_off hs
    exact hx.elim o9 o10
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
    hso0.live_of_lv (List.mem_append_right _ (List.mem_append_left _ hr))
  refine ⟨hso0.write (W := W) (fun x hx ↦ (hW x hx).elim (hwS x) fun h ↦ .inl h) hso hk, ?_, hH.pass,
    hH.passE, ?_, ⟨hH.env.1.agree hk agR, hH.env.2.agree hk agA⟩, hH.fit, ?_, ?_, ?_, ?_,
    hH.ownLive, hH.disj, ?_, ?_⟩
  · -- the saved words
    exact saved_of_frame (fun hw hon hav ↦ fw hw hon (hav.1.imp_right (Nat.le_trans (by decide))))
      hH.saved
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frame
      (fun hw hon hav ↦ fw hw hon (hav.1.imp_right (Nat.le_trans (by decide)))) h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hH.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_)
      (fun i hi k hk ↦ ?_), hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs,
      hds, has, fw h480 (by omega) (by omega), fw h256 (by omega) (by omega),
      fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frame
      (fun hw hon hav ↦ fw hw hon (hav.1.imp_right (Nat.le_trans (by decide)))) hH.setup
  · -- the bounds
    exact bounds_of_frame
      (fun hw hon hav ↦ fw hw hon (hav.1.imp_right (Nat.le_trans (by decide))))
      (fun _ hbo x hx ↦ agLive _ (List.mem_append_right _ hbo) x hx) hH.bounds
  · -- the model: the `Run`'s steps the sum
    obtain ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hH.model
    have hg : gs[j]? = some gs[j] := List.getElem?_eq_getElem hj
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d.get? x = d0.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact agLive _ (List.mem_append_right _ hob) x hx
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact agK x (.inl hx)
      · exact agK x (.inr hx)
    -- the sum: the `Run`'s steps and output `j`'s run's (`hv`), below `2 ^ 64` (`Fits`)
    have hsum : v = w.2.1.steps + gs[j].1.steps := by
      have ho := hoth j gs[j] hg
      dsimp only at ho
      rw [ite_eq_right (Nat.lt_irrefl j)] at ho
      obtain ⟨⟨x, hO, -⟩, -⟩ := ho
      -- `_`, not `-`, for the witnesses: clearing one clears the `RunAt` that depends on it
      obtain ⟨_, _, _, _, _, _, _, -, hR, -⟩ := hobj
      have hfit : w.2.1.steps + gs[j].1.steps < 2 ^ 64 :=
        (hfits gs[j] (List.mem_of_getElem? (show (gs.drop j)[0]? = some gs[j] by
          rw [List.getElem?_drop, Nat.add_zero]; exact hg))).2.2.1
      rw [hv _ _ _ h176 hR.steps hO.run.steps, Nat.add_comm]
      exact Nat.mod_eq_of_lt hfit
    -- what the objects read but the `Run`: off its steps word
    have hex : ∀ x, InRange (c.ra + 264#64) 8 x → ¬ ObjsFootOff c tb d0 bl x := by
      intro x hs hx
      rcases hx with h | h | ⟨r, hr, h⟩ | h | h | ⟨ctrl, h1, h2, h⟩
      · exact notRun hnwM apMR x h hs
      · exact notRun hnwL apLR x h hs
      · exact lvOff r (List.mem_append_left _ (List.mem_append_left _ hr)) x h hs
      · exact (hL.stepsWord_off hs).1 h
      · exact (hso0.wOk x (hwS x hs)).2.1 h
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEG⟩ := hobj
        obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
        exact notRun a1 (a5 (c.ra, runBytes) (List.mem_append_right _ (by simp [objRegions])))
          x h hs
    have hobj' := ObjsHeld.setSteps hobj hk
      (fun x hx hs ↦ ag x hs (ObjsFoot.safe hL hso0 hH.env.1 hobj hbl hx).2) hex hnwR hn
    rw [hsum] at hobj'
    refine ⟨s', gs, w, gs[j], ob, obl, hrs, hlen, hg, hmg, hfits, hobj', fun i g hg ↦ ?_, hob,
      OutsHeld.agree hobl (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ fa (heldW_le r hr) ((by decide : ∀ r ∈ heldW, r.1 + r.2 ≤ 88 ∨ 92 ≤ r.1) r hr))
        (fun i hi ↦ ag _ (countsLen_off hi) (hso0.obj_safe hL (r := (c.ra, runBytes))
          (by simp [objRegions]) (countsLen_in hi)).2) inOwn,
      fw h24 (by omega) (by omega), fw h104 (by omega) (by omega),
      fw h16 (by omega) (by omega), fw h240 (by omega) (by omega), fw h176 (by omega) (by omega)⟩
    have hi : i < gs.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    have ho := hoth i g hg
    dsimp only at ho ⊢
    obtain ⟨⟨x, hO, hx⟩, hHp, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
    exact ⟨⟨x, outAt_keep hi hHp hO (hagO i hi), hx⟩, heap_keep hi hHp (hagO i hi), fx, fp,
      ctrl, tt, cp, nch, addr,
      fixups_keep hi hF hin fun x hx ↦ hagO i hi x
        (hx.elim .inl fun h ↦ .inr (h.elim .inl fun h ↦ .inr (.inl h))), hin⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hH.objs
    exact ⟨hdj, fun i hi ↦ hk _ (hm1 i hi), fun i hi ↦ hk _ (hm2 i hi), fun i hi ↦ hk _ (hm3 i hi)⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, -, -, hj, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hH.model
    exact StreamsOff.agree hH.strOff (fa (o := 24) (k := 8) (by omega) (by omega))
      (fa (o := 16) (k := 8) (by omega) (by omega)) h24 hj
      fun x hx ↦ agLive _ (List.mem_append_right _ hob) x hx

/-- **`HeadB` across a step** (memory `d` to `d'`, runtime `σ` to `σ'`) that keeps the frame but its
bytes `1024` to `1055`, where `Prediction::args` returns its map (`hfr`), with `Sofar` at `d'` for the
new blocks `nb` too (`hsoX`), live, disjoint and new (their bytes were the runtime's or unmapped,
`hnbA`): `__rust_alloc`'s and `Prediction::args`'. As `HeadA.of_step`. -/
theorem HeadB.of_step (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {σ : RtState}
    {tb : Option GPowHdr} {d : DataMem} (hB : HeadB c s t yp p n j es' bl own xb σ tb d)
    {σ' : RtState} {d' : DataMem} (hS : Step c σ d σ' d')
    (hfr : ∀ u, u < 2448 → (u < 1024 ∨ 1056 ≤ u) →
      d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u)) {nb : List Region}
    (hsoX : Sofar c σ' (nb ++ (xb ++ (bl ++ own))) tb d')
    (hnb : ∀ b ∈ nb, b ∈ σ'.live ∧ 0 < b.2) (hnbD : Disjoint nb)
    (hnbA : ∀ b ∈ nb, 0 < b.2 ∧ ∀ x, InRange b.1 b.2 x → σ.own x ∨ (d.get? x).isNone) :
    HeadB c s t yp p n j es' bl own (xb ++ nb) σ' tb d' := by
  have hso := hB.sofar
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 1024 ∨ 1056 ≤ o) → WordAt d' (c.R + BitVec.ofNat 64 o) k v :=
    fun hw hon hav ↦ WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (by omega) (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → (o + k ≤ 1024 ∨ 1056 ≤ o) →
      SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) k := fun hon hav i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega)
  have hlive : ∀ x ∈ own, x ∈ σ.live := fun x hx ↦ (hB.ownLive x (List.mem_append_left _ hx)).1
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d'.get? x = d.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ hS.safe x (hso.live_safe (hlive r (hL hr)) hin)
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
    hso.live_of_lv (List.mem_append_right _ (List.mem_append_left _ hr))
  -- the frame's, the objects' and the function's blocks' bytes: good, none empty
  have goodL : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own ++ xb,
      0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x := by
    have hobj : ∀ r ∈ objRegions c, ∀ x, InRange r.1 r.2 x → Good σ d x := fun r hr x hx ↦ by
      have hw := hso.wOk x (.inr ⟨r, List.mem_append_left _ hr, hx⟩)
      exact ⟨hw.1, hw.2.2.2.2⟩
    have hlv : ∀ r ∈ xb ++ (bl ++ own), 0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x :=
      fun r hr ↦ ⟨(hso.apart.2.2 r (hso.live_of_lv hr)).2.2.2.2.1,
        fun x hx ↦ live_good hso.apart (hso.live_of_lv hr) hx⟩
    intro r hr
    simp only [List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Nat.succ_pos _, fun x hx ↦ hso.stack_good (hso.frame_stack hx)⟩
      · exact ⟨Nat.succ_pos _, hobj (c.res, walkResBytes) (by simp [objRegions])⟩
      · exact ⟨Nat.succ_pos _, hobj (c.ma, memBytes) (by simp [objRegions])⟩
      · exact ⟨Nat.succ_pos _, hobj (c.ra, runBytes) (by simp [objRegions])⟩
      · exact ⟨Nat.succ_pos _, hobj (c.la, 24) (by simp [objRegions])⟩
    · exact hlv r (List.mem_append_right _ (List.mem_append_left _ hr))
    · exact hlv r (List.mem_append_right _ (List.mem_append_right _ hr))
    · exact hlv r (List.mem_append_left _ hr)
  have apN : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own ++ xb, ∀ b ∈ nb, Apart r.1 r.2 b.1 b.2 :=
    fun r hr b hb ↦ apart_of_inRange (goodL r hr).1 (hnbA b hb).1 fun x h1 h2 ↦ by
      have hg := (goodL r hr).2 x h1
      rcases (hnbA b hb).2 x h2 with ho | hn
      · exact hg.1 ho
      · exact isSome_isNone hg.2 hn
  have hsubL : ∀ r ∈ bl ++ own ++ xb, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes),
      (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl ++ own ++ xb := fun r hr ↦ by
    simp only [List.mem_append] at hr ⊢
    tauto
  refine ⟨Sofar.congr hsoX fun b ↦ by simp only [List.mem_append]; tauto, ?_, hB.pass, hB.passE,
    ?_,
    ⟨hB.env.1.step hL hso hS, hB.env.2.step hS⟩, hB.fit, ?_, ?_, ?_, ?_, fun b hb ↦ ?_, ?_, ?_,
    ?_⟩
  · -- the saved words
    exact saved_of_frame (fun hw hon hav ↦ fw hw hon hav.2.2.2.2) hB.saved
  · -- the slots
    obtain ⟨it, h⟩ := hB.slots
    exact ⟨it, slots_of_frame (fun hw hon hav ↦ fw hw hon hav.2.2.2.2) h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hB.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_) (fun i hi k hk ↦ ?_),
      hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs, hds, has, fw h480 (by omega) (by omega),
      fw h256 (by omega) (by omega), fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frame (fun hw hon hav ↦ fw hw hon hav.2.2.2.2) hB.setup
  · -- the bounds
    exact bounds_of_frame (fun hw hon hav ↦ fw hw hon hav.2.2.2.2)
      (fun _ hbo x hx ↦ hS.safe x (hso.live_safe (hlive _ hbo) hx)) hB.bounds
  · -- the model
    obtain ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hB.model
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d'.get? x = d.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact hS.safe x (hso.live_safe (hlive _ hob) hx)
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact hS.safe x (hB.env.1.kit_safe (.inl hx))
      · exact hS.safe x (hB.env.1.kit_safe (.inr hx))
    refine ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj.step hL hso hB.env.1 hbl hS,
      fun i g hg ↦ ?_, hob,
      OutsHeld.agree hobl (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ fa (heldW_le r hr) ((by decide : ∀ r ∈ heldW, r.1 + r.2 ≤ 1024 ∨ 1056 ≤ r.1) r hr))
        (fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ra, runBytes)) (by simp [objRegions]) (countsLen_in hi))) inOwn,
      fw h24 (by omega) (by omega), fw h104 (by omega) (by omega), fw h16 (by omega) (by omega),
      fw h240 (by omega) (by omega), fw h176 (by omega) (by omega)⟩
    have hi : i < gs.length := by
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
  · -- the function's blocks, `xb` and the new ones
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact ⟨hS.live b (hlive b hb), (hB.ownLive b (List.mem_append_left _ hb)).2⟩
    · obtain ⟨h1, h2⟩ := hB.ownLive b (List.mem_append_right _ hb)
      exact ⟨hS.live b h1, h2⟩
    · exact hnb b hb
  · rw [← List.append_assoc]
    exact LoopEntry.disjoint_append_iff.mpr ⟨hB.disj, hnbD, fun r hr ↦ apN r (hsubL r hr)⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hB.objs
    refine ⟨?_, fun i hi ↦ hS.kept _ (hm1 i hi), fun i hi ↦ hS.kept _ (hm2 i hi),
      fun i hi ↦ hS.kept _ (hm3 i hi)⟩
    rw [← List.append_assoc]
    exact LoopEntry.disjoint_append_iff.mpr ⟨hdj, hnbD, apN⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, _, -, -, hg, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hB.model
    exact StreamsOff.agree hB.strOff (fa (o := 24) (k := 8) (by omega) (by omega))
      (fa (o := 16) (k := 8) (by omega) (by omega)) h24 (List.getElem?_eq_some_iff.mp hg).1
      fun x hx ↦ hS.safe x (hso.live_safe (hlive _ hob) hx)

/-- **The merge of `j` fails past `MAX_STEPS`**: with `HeadB` and the `Run`'s steps word `v`
past `maxSteps` (`2 ^ 27`), the model's run steps `w`'s plus segment `j`'s are `v`, so
`segMerge` fails its first check (`segMerge_eq_none`). -/
theorem HeadB.merge_none {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {σ : RtState}
    {tb : Option GPowHdr} {d : DataMem} (hB : HeadB c s t yp p n j es' bl own xb σ tb d)
    {v : Nat} (hv : WordAt d (c.ra + 264#64) 8 v) (hlt : maxSteps < v) :
    ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
      RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      gs[j]? = some g ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0
        s' (gs.take j) = some w ∧
      segMerge w g p (bnd n c.threads j) (lastOf j gs.length) = none := by
  obtain ⟨s', gs, w, g, -, -, hrs, -, hg, hmg, -, hobj, -⟩ := hB.model
  -- `_`, not `-`, for the witnesses: clearing one clears the `RunAt` that depends on it
  obtain ⟨_, _, _, _, _, _, _, -, hR, -⟩ := hobj
  have e : w.2.1.steps + g.1.steps = v := hR.steps.2.symm.trans hv.2
  exact ⟨s', gs, w, g, hrs, hg, hmg, segMerge_eq_none fun hc ↦ hc.1 (Or.inl (by rw [e]; exact hlt))⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
