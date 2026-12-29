module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.WalkMem.CellStore

/-!
# The merge's events in `segments::run` (x86-64): their state's steps

- `EvMid`: the state inside an event, the objects' memory apart from the model's; `EvAt` is its case of one memory
  (`evMid_iff`);
- `EvMid.move`, `EvMid.frame`: at new memory; `EvMid.leaf`, `EvAt.leaf`: from a walk's leaf (`leaf_frame`, `leaf_off`:
  its memory);
- `MemBack.ofCell`: a cell's store as what a call on the `Mem` leaves (`MemBack`), its blocks and the runtime the same;
- `EvMid.split`, `EvAt.split`: the objects as the `Mem` and the rest, and the state after whatever leaves the `Mem`
  at the model's next memory (`MemBack`: a cell's store, `Mem::grow`, `Mem::link`);
- `evAligned_ok`: the 16-byte spills of the events and the counts are aligned;
- `linkPoolsOk`: `Mem::link`'s constant pools at its call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event segMerge mergeAll)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

@[expose] public section

/-- **The state inside an event**: `EvAt` with the objects at memory `mo`, the model's equation still at `m` (a cell
stored, its word's `spread` still to come; an error's memory), and with an error's blocks `xb` live beside. -/
structure EvMid [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab xb : List Region) (σ : RtState)
    (tb : Option GPowHdr) (l : List Event) (m mo : Mem GPow) (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own (ab ++ xb) σ tb st
  passE : PassE c p n yp es'
  kitOff : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  /-- Room for what the events left append to a cell's links. -/
  room : ∀ k, (m.links k).length + 2 * ProverAsm.Model.Segments.linkEvents l < 2 ^ 31
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, taken (midSeg w.1 g (lastOf j gs.length)), g.2.2) st.data.dmem ∧
    l <:+ g.2.1.events.toList ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeEvs l m { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      (mo, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

end

public section

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl bl' own ab xb : List Region} {σ σ' : RtState}
  {tb tb' : Option GPowHdr} {l l' : List Event} {m m' mo mo' : Mem GPow} {st st' : MachineState} {d d' : DataMem}

/-- **`EvAt` is the state inside an event** with the objects at the model's memory and no error's block. -/
theorem evMid_iff [ObPin] : EvMid c i s t yp p n j es' bl own ab [] σ tb l m m st ↔
    EvAt c i s t yp p n j es' bl own ab σ tb l m st := by
  constructor
  · intro h
    exact ⟨by simpa only [List.append_nil] using h.env, h.passE, h.kitOff, h.aEnd, h.held, h.next, h.room, h.model⟩
  · intro h
    exact ⟨by simpa only [List.append_nil] using h.env, h.passE, h.kitOff, h.aEnd, h.held, h.next, h.room, h.model⟩

/-- **The state inside an event at another directive**, memory the same. -/
theorem EvMid.atPc [ObPin] (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st)
    (hd : st'.data.dmem = st.data.dmem) (hb : Base c i' σ (bl ++ own ++ (ab ++ xb)) tb st') :
    EvMid c i' s t yp p n j es' bl own ab xb σ tb l m mo st' where
  env := h.env.atPc hd hb
  passE := h.passE
  kitOff := h.kitOff
  aEnd := by rw [hd]; exact h.aEnd
  held := by rw [hd]; exact h.held
  next := by rw [hd]; exact h.next
  room := h.room
  model := by rw [hd]; exact h.model

/-- **The state inside an event at new memory**, the events `l'` left on the model's memory `m'`, the objects at
`mo'`: the model's step (`hstep`) and the objects there (`hO`) given. -/
theorem EvMid.move [ObPin] (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st)
    (hE : MergeEnv c i' s t yp p n bl' own (ab ++ xb) σ' tb' st') (hf : FrameE c st.data.dmem st'.data.dmem)
    (hr : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own ++ (ab ++ xb) → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hlk : WalkMem.LinksKept c.ma st.data.dmem st'.data.dmem)
    (hs : l' <:+ l ∧ ∀ k, (m'.links k).length + 2 * ProverAsm.Model.Segments.linkEvents l' < 2 ^ 31)
    (hstep : ∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
      ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads) 0 yp
        (some (s', gs)) → gs[j]? = some g →
      mergeAll (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' (gs.take j) = some w →
      ∀ run ks, mergeEvs l m run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) =
        mergeEvs l' m' run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length))
    (hO : ∀ r, ObjsHeld c σ tb st.data.dmem (mo, r) (c.es0 ++ es') bl →
      ObjsHeld c σ' tb' st'.data.dmem (mo', r) (c.es0 ++ es') bl') :
    EvMid c i' s t yp p n j es' bl' own ab xb σ' tb' l' m' mo' st' := by
  obtain ⟨s', gs, w, g, ob, obl, hO1, hl, hmg, hobj⟩ := h.model
  refine ⟨hE, h.passE, h.kitOff, h.aEnd.agree (fun i hi ↦ hf 128 8 (by decide) i hi)
      (ho ab fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)),
    h.held.agree fun u hu ↦ ?_, fun ob2 h24 ↦ ?_, hs.2, s', gs, w, g, ob, obl,
    hO1.move hf hr (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hk hlk, hs.1.trans hl,
    hmg.trans (hstep s' gs w g hO1.segs hO1.gj' hO1.merged _ _), hO _ hobj⟩
  · have h0 := hf u 1 (by unfold OffE; omega) 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  · -- the outputs' base is the one the frame's word held
    have e : ob2 = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans (hf.word hO1.words.1 (by decide)).2)
    subst e
    exact hf.word (h.next ob2 hO1.words.1) (by decide)

/-- **The state inside an event after writes of the frame's scratch words**: memory kept mapped, the same off the
call's stack (`hag`: its return address too), the frame the same off the scratch words. -/
theorem EvMid.frame [ObPin] (hL : Layout c) (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hag : ∀ q, ¬ scratch c.m0 (c.S + segRunFrame) q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hf : FrameE c st.data.dmem st'.data.dmem) (hb : Base c i' σ (bl ++ own ++ (ab ++ xb)) tb st') :
    EvMid c i' s t yp p n j es' bl own ab xb σ tb l m mo st' := by
  have hE := h.env
  have hso := hE.base.sofar
  obtain ⟨hR, hA⟩ := hE.env
  have hag' : ∀ q, ¬ scratchRet c.m0 (c.S + segRunFrame) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ hag q fun h ↦ hq (scratchRet_of_scratch h)
  have hlv : ∀ b ∈ own ++ (ab ++ xb), b ∈ σ.live := fun b hb' ↦ (hE.ownLive b hb').1
  have hbl : ∀ b ∈ bl, b ∈ σ.live := fun b hb' ↦
    hso.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hb'))
  have ho : ∀ l : List Region, l ⊆ own ++ (ab ++ xb) → ∀ q, InRegions l q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun l hl q ⟨r, hr, hin⟩ ↦
    hag' q (hso.live_safe (hlv r (hl hr)) hin).2
  have hE' : MergeEnv c i' s t yp p n bl own (ab ++ xb) σ tb st' :=
    hE.move hb (hE.site.write hL hso (W := scratch c.m0 (c.S + segRunFrame)) (fun _ h ↦ .inl h) hag hk
        (hf 64 8 (by decide)))
      ⟨hR.agree (fun q hq ↦ hk q (hR.mapped hq)) fun q hq ↦ hag' q (RunFoot.safe hL hso hR hq).2,
        hA.agree fun q hq ↦ hag' q (ArgsFoot.safe hA hq).2⟩ hf
      (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hE.ownLive hE.disj hE.objs.1
  refine h.move hE' hf (fun k hk' ↦ ?_) ho (fun q hq ↦ hag' q (hR.kit_safe hq).2)
    (linksKept_of fun i hi ↦ hag' _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)).2) ⟨List.suffix_refl _, h.room⟩
    (fun _ _ _ _ _ _ _ _ _ ↦ rfl) fun r hr ↦ hr.agree fun q hq ↦ hag' q (ObjsFoot.safe hL hso hR hr hbl hq).2
  refine hag' _ (hso.obj_safe hL (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) ?_).2
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_off0 (show 40 + k < 288 by omega)

/-- **The frame off the scratch words** across a leaf that writes scratch words only. -/
theorem leaf_frame {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) (hnw : NoWrap (c.R - 8#64) 2456) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    FrameE c st.data.dmem st'.data.dmem := fun o k ho x hx ↦ by
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have hq0 : q.1 = 0 := (by decide : ∀ q ∈ scrLim, q.1 = 0) q hq
  rw [hq0, show (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) from h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  unfold OffE at ho
  have e : (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 x).toNat = (c.R - 8#64).toNat + (8 + o + x) := by
    rw [show c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 x = c.R - 8#64 + BitVec.ofNat 64 (8 + o + x) by
      rw [BitVec.ofNat_add, BitVec.ofNat_add, show BitVec.ofNat 64 8 = 8#64 from rfl]
      abel]
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 + o + x) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [e] at h1 h2
  simp only [scrLim, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

/-- **Memory off the frame** across a leaf that writes scratch words only. -/
theorem leaf_off {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) (hnw : NoWrap (c.R - 8#64) 2456) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    ∀ q, ¬ InRange (c.R - 8#64) 2456 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun x hx ↦ by
  refine hm.sameOutside_within hA.wf hw x fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hx ?_
  obtain ⟨hq0, hq2⟩ := (by decide : ∀ q ∈ scrLim, q.1 = 0 ∧ q.2.2 ≤ 2456) q hq
  rw [hq0, show (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) from h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **The state inside an event after a leaf that writes scratch words only** (`scrLim`: the frame's, and the slot of
a call's return address), at the leaf's memory and the cut's directive: a cut after the leaf takes it by `EvAt.atPc`,
a call by `EvAt.split`, whose memory at the call it is. -/
theorem EvMid.leaf [ObPin] (hL : Layout c) (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo
      { st with data := { st.data with dmem := st'.data.dmem } } := by
  have hso := h.env.base.sofar
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hsoL := hm.sameOutside_within hA.wf hw
  have hW : ∀ q, InLim (A.envAt c.k g st.data) scrLim q → scratch c.m0 (c.S + segRunFrame) q := fun q hq ↦
    frameLim_scratch hso (show (A.envAt c.k g st.data).regions[0]? = _ from h0) (by decide) hq
  have hnw : NoWrap (c.R - 8#64) 2456 := h.env.objs.1.1 (c.R - 8#64, 2456) (by simp)
  have hf := leaf_frame hA h0 hnw hm hw
  have hsaved : Saved c st'.data.dmem := by
    obtain ⟨hs, hret⟩ := h.env.base.saved
    refine ⟨fun x hx ↦ hf.word (hs x hx) ?_, hf.word hret (by decide)⟩
    exact (by decide : ∀ x < savedRegs.length, OffE (2392 + 8 * x) 8) x hx
  exact h.frame hL (st' := { st with data := { st.data with dmem := st'.data.dmem } }) hk
    (fun q hq ↦ hsoL q fun hw' ↦ hq (hW q hw')) hf
    ⟨h.env.base.at', h.env.base.df, hsaved, hso.write (fun q hq ↦ .inl (hW q hq)) hsoL hk⟩

/-- **The events' state after a leaf that writes scratch words only** (`scrLim`: the frame's, and the slot of a call's
return address), at the leaf's memory and the cut's directive: a cut after the leaf takes it by `EvAt.atPc`, a call by
`EvAt.split`, whose memory at the call it is. -/
theorem EvAt.leaf [ObPin] (hL : Layout c) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel)
    (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456)) {S : SState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hw : writesWithin S scrLim = true) :
    EvAt c i s t yp p n j es' bl own ab σ tb l m
      { st with data := { st.data with dmem := st'.data.dmem } } :=
  evMid_iff.mp ((evMid_iff.mpr h).leaf hL hA h0 hm hw)

/-- **A block of the call's holds no byte of the frame.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Sofar.frame_off {lv : List Region} (hso : Sofar c σ lv tb d)
    {b : Region} (hb : b ∈ lv) {q : BitVec 64} (hq : InRange c.R 2448 q) : ¬ InRange b.1 b.2 q := fun h ↦
  have hbl := hso.live_of_lv hb
  not_inRange_both (hso.stackLive b hbl) (hso.apart.2.2 b hbl).2.1 hso.stack_noWrap h
    (hso.frame_stack (hso.frame_hi hq))

/-- **A cell's store, as what a call on the `Mem` leaves**: memory kept mapped, changed only in cell `a`'s 32 bytes,
which hold `y`; the `Mem`'s blocks and the runtime are the same. -/
theorem MemBack.ofCell (hL : Layout c) {hm : MemHdrs} {x : Mem GPow} {rest : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hM : MemHeld σ d c.ma hm x tb) {a : Nat}
    (ha : a < pageCells * x.pages) (hk : Kept d d')
    (hag : ∀ q, ¬ InRange (cellAddr hm.pg a) 32 q → d'.get? q = d.get? q) {y : Cell}
    (hy : CellAt d' (cellAddr hm.pg a) y) :
    MemBack c σ σ hm hm x (x.setCell a y) tb tb rest d d' := by
  have hq : (hm.pg (a / pageCells), pageBytes) ∈ hm.blocks x :=
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem ha))
  have hnwq : NoWrap (hm.pg (a / pageCells)) pageBytes := hM.disj.1 _ (List.mem_cons_of_mem _ hq)
  have hin : ∀ {q}, InRange (cellAddr hm.pg a) 32 q → InRange (hm.pg (a / pageCells)) pageBytes q :=
    fun h ↦ cell_in_page hnwq h
  have hnwM : NoWrap c.ma memBytes := hM.disj.1 _ List.mem_cons_self
  have hapM : Apart c.ma memBytes (hm.pg (a / pageCells)) pageBytes := (List.pairwise_cons.mp hM.disj.2).1 _ hq
  have hW : ∀ q, InRange (cellAddr hm.pg a) 32 q → Wable c (hm.blocks x ++ rest) q := fun q h ↦
    .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ hq), hin h⟩
  have hso' : Sofar c σ (hm.blocks x ++ rest) tb d' :=
    hso.write hW hag hk
  refine ⟨Sofar.congr hso' fun b ↦ ?_, hM.setCell ha hk hag hy, fun _ hs ↦ (hs.write hL hso hW hag hk fun i hi ↦
      hag _ fun h ↦ hso.frame_off (List.mem_append_left _ hq) (inRange_off (show 64 + i < 2448 by omega)) (hin h)).sub
        fun b hb ↦ List.mem_append.mpr (List.mem_append.mp hb).symm, fun q _ ↦ hk q, fun q h ↦ ?_, fun i h1 h2 ↦ ?_,
    fun h ↦ ⟨h, rfl⟩, fun _ h _ ↦ h, fun b hb q h hin' ↦ ?_⟩
  · show b ∈ rest ++ hm.blocks x ↔ _
    rw [List.mem_append, List.mem_append, or_comm]
  · obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := h
    refine ⟨hag q fun h ↦ h4 ⟨_, List.mem_cons_of_mem _ hq, hin h⟩, ⟨h1, hk q h2⟩, h5, fun b hb hin' ↦
      ⟨hb, fun hbx ↦ h4 ⟨b, List.mem_cons_of_mem _ hbx, hin'⟩⟩⟩
  · exact hag _ fun h ↦ not_inRange_of_apart' hnwM hnwq hapM
      (inRange_off0 (show i < memBytes from Nat.lt_of_lt_of_le h2 (by decide))) (hin h)
  · exact h.2.2.1 ⟨b, List.mem_cons_of_mem _ hb, hin'⟩

/-- **The state inside an event as the `Mem` and the rest**: the `Mem`'s headers `hm`, the other objects' blocks `rs`;
after whatever leaves the `Mem` at `m'` (`MemBack`), the state with the events `l'` left, the model's step (`hstep`)
and `Base` given. -/
theorem EvMid.split [ObPin] (hL : Layout c) (hK : KitImage c) (h : EvMid c i s t yp p n j es' bl own ab xb σ tb l m mo st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless mo) ++ rs ∧ (∀ b ∈ rs, b ∉ hm.blocks (gless mo)) ∧
      MemHeld σ st.data.dmem c.ma hm (gless mo) tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
        (c.S + segRunFrame + 8)) ∧
      Sofar c σ (hm.blocks (gless mo) ++ (rs ++ (own ++ (ab ++ xb)))) tb st.data.dmem ∧
      (∀ b ∈ rs ++ (own ++ (ab ++ xb)), b ∉ hm.blocks (gless mo)) ∧
      ∀ {i' : Nat} {σ' : RtState} {hm' : MemHdrs} {tb' : Option GPowHdr} {m' mo' : Mem GPow} {l' : List Event}
        {st' : MachineState},
        MemBack c σ σ' hm hm' (gless mo) (gless mo') tb tb' (rs ++ (own ++ (ab ++ xb))) st.data.dmem st'.data.dmem →
        (l' <:+ l ∧ ∀ k, (m'.links k).length + 2 * ProverAsm.Model.Segments.linkEvents l' < 2 ^ 31) →
        (∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
          ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads) 0 yp
            (some (s', gs)) → gs[j]? = some g →
          mergeAll (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads)
            ((Pass.bs n c.threads).length - 1) 0 s' (gs.take j) = some w →
          ∀ run ks,
            mergeEvs l m run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) =
              mergeEvs l' m' run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j)
                (lastOf j gs.length)) →
        Base c i' σ' (hm'.blocks (gless mo') ++ rs ++ own ++ (ab ++ xb)) tb' st' →
        EvMid c i' s t yp p n j es' (hm'.blocks (gless mo') ++ rs) own ab xb σ' tb' l' m' mo' st' := by
  have hE := h.env
  obtain ⟨s', gs, w, g, ob, obl, hO, hl, hmg, hobj⟩ := h.model
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hH5 := (List.pairwise_append.mp hap.2).1
  simp only [List.pairwise_cons] at hH5
  have hra : Apart c.ma memBytes c.ra SegRun.runBytes := hH5.2.2.1 (c.ra, SegRun.runBytes) (by simp)
  have hla : Apart c.ma memBytes c.la 24 := hH5.2.2.1 (c.la, 24) (by simp)
  have hdA := (List.append_assoc bl own (ab ++ xb)) ▸ hE.disj
  have hdb : Disjoint bl := ⟨fun r hr ↦ hdA.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp hdA.2).1⟩
  obtain ⟨hm, rs, hbl, hrs, hM, hes, hback⟩ := hobj.split hL hra hla hdb
  have hso : Sofar c σ (hm.blocks (gless mo) ++ (rs ++ (own ++ (ab ++ xb)))) tb st.data.dmem := by
    have h' := hE.base.sofar
    rw [hbl] at h'
    simpa only [List.append_assoc] using h'
  have hne : ∀ b ∈ rs ++ (own ++ (ab ++ xb)), b ∉ hm.blocks (gless mo) := fun b hb hbx ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact hrs b hb hbx
    have h1 := (List.pairwise_append.mp hdA.2).2.2 b (hbl ▸ List.mem_append_left _ hbx) b hb
    have h2 := (hE.ownLive b hb).2
    unfold Apart at h1
    omega
  refine ⟨hm, rs, hbl, hrs, hM, hes, hso, hne, ?_⟩
  intro i' σ' hm' tb' m' mo' l' st' hB hs hstep hb
  obtain ⟨hE', hf, hr, ho, hk⟩ := hE.memBack hL hK hbl (fun _ _ ↦ rfl) (fun _ h ↦ h) hso hE.env.1 hE.env.2 hrs hB hb
  refine ⟨hE', h.passE, h.kitOff, h.aEnd.agree (fun i hi ↦ hf 128 8 (by decide) i hi)
      (ho ab fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ hx)),
    h.held.agree fun u hu ↦ ?_, fun ob2 h24 ↦ ?_, hs.2, s', gs, w, g, ob, obl,
    hO.agree hf hr (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hk (hB.linksKept hM), hs.1.trans hl,
    hmg.trans (hstep s' gs w g hO.segs hO.gj' hO.merged _ _), hback hso hB⟩
  · have h0 := hf u 1 (by omega) 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  · exact WordAt.of_agree (h.next ob2 (WordAt.of_agree h24 fun i hi ↦ (hf 24 8 (by decide) i hi).symm))
      (hf 936 8 (by decide))

/-- **The events' state as the `Mem` and the rest**: the `Mem`'s headers `hm`, the other objects' blocks `rs`; after
whatever leaves the `Mem` at `m'` (`MemBack`), the state with the events `l'` left, the model's step (`hstep`) and
`Base` given. -/
theorem EvAt.split [ObPin] (hL : Layout c) (hK : KitImage c) (h : EvAt c i s t yp p n j es' bl own ab σ tb l m st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless m) ++ rs ∧ (∀ b ∈ rs, b ∉ hm.blocks (gless m)) ∧
      MemHeld σ st.data.dmem c.ma hm (gless m) tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
        (c.S + segRunFrame + 8)) ∧
      Sofar c σ (hm.blocks (gless m) ++ (rs ++ (own ++ ab))) tb st.data.dmem ∧
      (∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks (gless m)) ∧
      ∀ {i' : Nat} {σ' : RtState} {hm' : MemHdrs} {tb' : Option GPowHdr} {m' : Mem GPow} {l' : List Event}
        {st' : MachineState},
        MemBack c σ σ' hm hm' (gless m) (gless m') tb tb' (rs ++ (own ++ ab)) st.data.dmem st'.data.dmem →
        (l' <:+ l ∧ ∀ k, (m'.links k).length + 2 * ProverAsm.Model.Segments.linkEvents l' < 2 ^ 31) →
        (∀ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut),
          ProverAsm.Model.Segments.RunSegs (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads) 0 yp
            (some (s', gs)) → gs[j]? = some g →
          mergeAll (ProverAsm.Model.Segments.segMachine c.plan) p (Pass.bs n c.threads)
            ((Pass.bs n c.threads).length - 1) 0 s' (gs.take j) = some w →
          ∀ run ks,
            mergeEvs l m run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) =
              mergeEvs l' m' run ks (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j)
                (lastOf j gs.length)) →
        Base c i' σ' (hm'.blocks (gless m') ++ rs ++ own ++ ab) tb' st' →
        EvAt c i' s t yp p n j es' (hm'.blocks (gless m') ++ rs) own ab σ' tb' l' m' st' := by
  obtain ⟨hm, rs, hbl, hrs, hM, hes, hso, hne, hback⟩ := (evMid_iff.mpr h).split hL hK
  simp only [List.append_nil] at hso hne hback
  exact ⟨hm, rs, hbl, hrs, hM, hes, hso, hne, fun hB hs hstep hb ↦ evMid_iff.mp (hback hB hs hstep hb)⟩

/-- **The events' 16-byte spills are aligned** (`evAligned`). -/
theorem evAligned_ok (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2456)) : ∀ q ∈ evAligned, (q.1.eval env).toNat < q.2 := by
  have hb : (c.R - 8#64).toNat % 16 = 8 := by
    rw [← hg.g17, hg.fixed.base_eq]
    exact toNat_sub2448_mod16 hL.align
  have hq : ∀ o : Nat, o < 2 ^ 64 → (o + 8) % 16 = 0 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
    intro o ho h16
    show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h0 o]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_add_mod16 hb ho, Nat.add_comm, h16]
    decide
  intro q hq'
  simp only [evAligned, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl
  · exact hq 712 (by decide) (by decide)
  · exact hq 456 (by decide) (by decide)
  · exact hq 808 (by decide) (by decide)
  · exact hq 536 (by decide) (by decide)

/-- **`Mem::link`'s constant pools** at a call from the merge (RSP `R - 8`): the environment has them in place
(`WalkConsts`, `roData`), and no byte of theirs is one the call writes. -/
theorem linkPoolsOk {md : MachineData} {hm : MemHdrs} {x : Mem GPow} {rest : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb md.dmem) (henv : RunEnv c σ tb md.dmem)
    (hM : MemHeld σ md.dmem c.ma hm x tb) (hrsp : rspOf md = c.R - 8#64) :
    LinkPoolsOk σ md (c.S + walkFrame) (memRegions c.ma hm x) tb := by
  have hn : Serial.Nums c := Serial.Nums.of_stackOk hso.rtPre.1
  refine ⟨henv.wconsts.2.2.2.2.2, fun r hr ↦ henv.roTable r (memLinkPools_mem r hr), fun r hr ↦ ?_⟩
  have hq := memLinkPools_mem r hr
  have hA := henv.ro r hq
  have hro : ∀ q, InRange r.1 r.2 q → RoByte c q := fun q hin ↦
    .inl ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))), hin⟩
  refine ⟨⟨hA.2.1, hn.apart_callee hrsp ?_, hA.2.2.2⟩, fun b hb ↦ ?_⟩
  · exact apart_of_inRange (roData_pos r hq) (Nat.succ_pos _) fun q h1 h2 ↦ (hso.ro_quiet (hro q h1)).2.2.1 h2
  · refine apart_of_inRange (roData_pos r hq) ?_ fun q h1 h2 ↦ (hso.ro_quiet (hro q h1)).2.2.2 (.inr ⟨b, ?_, h2⟩)
    · rcases List.mem_cons.mp hb with rfl | hb
      · show 0 < memBytes
        decide
      · exact hM.pos b hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_append_left _ (by simp [objRegions])
      · exact List.mem_append_right _ (List.mem_append_left _ hb)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
