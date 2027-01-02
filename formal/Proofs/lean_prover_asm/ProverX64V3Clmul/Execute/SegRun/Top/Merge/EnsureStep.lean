module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaMem
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.WalkMem.CallHole

/-!
# `merge`'s `ensure` in `segments::run` (x86-64): from the deltas to `Mid`

Every delta written (`2758`), the merge covers the last cell the segment used: `Mem::grow(used - 1)` if the
segment used more than memory (`2766`), then the links' move (`2767`, `Merge.Mid`).

- `DeltaAt.ends`: at the scan's end output `j` holds the segment at the cut (`midSeg`) and the model's merge
  is `mergeRest` from there;
- `ensure_step`: from `cEnsure` to `cLinks0` with `Mid`, or the call stops the run.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Over RunSegs segMachine segMerge)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)

open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)

open ProverX64V3Clmul.Trace (ofNat_toNat')

public section

/-- Every full bucket's key is passed at the scan's end. -/
theorem mem_passed {T : ProverAsm.Model.Segments.RawTable Over} {i : Nat} (hi : i ≤ T.mask)
    (hf : (T.ctrl i).toNat < 0x80) : T.key i ∈ passed T (oview T).fullList.length := by
  unfold passed
  rw [List.mem_reverse, List.take_length]
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hi),
    decide_eq_true hf⟩, rfl⟩

/-- The swapped blocks first or last. -/
theorem mem_rotate {A B C D : List Region} {b : Region} :
    b ∈ A ++ B ++ C ++ D ↔ b ∈ (B ++ (C ++ D)) ++ A := by
  simp only [List.mem_append]
  tauto

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {m1 : MachineData} {ctrl : BitVec 64}
  {T : ProverAsm.Model.Segments.RawTable Over} {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat}
  {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **`Mid` but the ensured memory**, at directive `i`: the scan's end. The objects hold the merged memory
`w.1`, `end`'s block `ab` holds none of what the environments and the kit read. -/
structure Ends [ObPin] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState)
    (tb : Option GPowHdr) (mm : Mem GPow) (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own ab σ tb st
  passE : PassE c p n yp es'
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, midSeg w.1 g (lastOf j gs.length), g.2.2) st.data.dmem ∧ w.1 = mm ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem (w.1, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2)
      (c.es0 ++ es') bl

/-- **The scan's end** at a cut `C` of the serial part's shape. -/
theorem DeltaAt.ends [ObPin] (hL : Layout c) {C : Cut2} {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat}
    {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)}
    {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    (hs : SeedsOk c p n j yp) (hh : HeldOk c p n j yp)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH C
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
        (passed T (oview T).fullList.length) (DEndQ T mm held)) g st c.rel) :
    ∃ (σ : RtState) (ab : List Region), Ends c i s t yp p n j es' bl own ab σ tb mm st ∧
      LinesOffLv c.threads lines (ab ++ (bl ++ own)) ∧
      ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → XbOff c tb q := by
  have hD := hA.p
  obtain ⟨-, -, hok, h176, σ, ab, hH, hAE, hlo, hEW, hoff⟩ := id hD.start
  have hso := hH.sofar_changed hD.facts hD.wr
  obtain ⟨h1, h2, s', gs, w, gj, ob, obl, hO, hobj⟩ := hH.changed hL h176 hD.facts hD.wr hAE
    (base_of_at2 hA hC hL hD.df hso)
  obtain ⟨e1, -, e3⟩ := hD.facts.seg s' gs gj hO.segs hO.gj'
  have hmm := hD.facts.mem s' w gs hO.segs hO.merged
  have hmid : remapOver gj.2.1 (deltaD mm held (passed T (oview T).fullList.length)) =
      midSeg w.1 gj (lastOf j gs.length) := by
    rw [hmm, ← e1]
    exact remap_mid fun k hk ↦ by
      obtain ⟨i, hi, hf, rfl⟩ := e3 k hk
      exact mem_passed hi hf
  rw [hmid] at hO
  have hsl : ∀ ob' : BitVec 64, WordAt st.data.dmem (c.R + 24#64) 8 ob'.toNat → ob' = ob := fun ob' h ↦
    BitVec.eq_of_toNat_eq (h.2.symm.trans hO.words.1.2)
  have h45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq
    ((hD.frame (o := 176) h176 (by decide)).2.symm.trans hO.words.2.2.2.2.2)
  refine ⟨σ, ab, ⟨h1, hH.passE, h2, ⟨⟨hD.frame (o := 684) hEW.1 (by decide),
      hD.frame (o := 944) hEW.2 (by decide)⟩, fun s2 gs2 g2 k1 k2 ↦ ?_⟩, fun ob' h ↦ ?_, s', gs, w, gj, ob,
    obl, hO, hmm, segMerge_eq_rest (mergeChecks_of hok hs hh (hD.facts.good hD.cut) hO.segs hO.gj' hO.merged), hobj⟩, hlo, hoff⟩
  · rw [(hD.facts.seg s2 gs2 g2 k1 k2).1]
    exact ⟨hD.frame (o := 160) hD.facts.lo (by decide), hD.frame (o := 36) hD.facts.hi (by decide)⟩
  · rw [hsl ob' h, ← slot_succ, ← h45]
    exact hD.frame (o := 936) hD.word (by decide)

/-- `Mid` when memory already covers the segment's cells. -/
theorem Ends.mid [ObPin] {ab : List Region} {σ : RtState}
    (h : Ends c 2767 s t yp p n j es' bl own ab σ tb mm st)
    (hu : ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
      RunSegs (segMachine c.plan) p
        (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g → ¬ mm.used < g.2.1.used) :
    Mid c s t yp p n j es' bl own ab σ tb st := by
  obtain ⟨s', gs, w, g, ob, obl, hO, hmm, hmg, hobj⟩ := h.model
  have he : ensured w.1 g = w.1 := by
    unfold ensured
    rw [hmm]
    exact ite_eq_right (hu s' gs g hO.segs hO.gj')
  exact ⟨h.env, h.passE, h.aEnd, s', gs, w, g, ob, obl, hO, hmg, by rw [he]; exact hobj⟩

/-- **The return of `Mem::grow`** from `Ends`, its model given (`hO`, `hmg`): the memory at the call `d1` is
the cut's off the callee's stack; the caller gives the objects (`hobj`) and `Base` at `2767`. -/
theorem Ends.grown [ObPin] (hL : Layout c) (hK : KitImage c) {i : Nat} {ab rs : List Region}
    {σ σ' : RtState} {hm hm' : MemHdrs} {tb' : Option GPowHdr} {d1 : DataMem} {st' : MachineState}
    (h : Ends c i s t yp p n j es' bl own ab σ tb mm st)
    {s' w : WalkState GPow} {gs : List SegOut} {g : SegOut} {ob : BitVec 64}
    {obl : Nat → List Region} (hO : MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, midSeg w.1 g (lastOf j gs.length), g.2.2) st.data.dmem) (hmm : w.1 = mm)
    (hmg : segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length))
    (hlt : mm.used < g.2.1.used)
    (hbl : bl = hm.blocks (gless mm) ++ rs) (hrs : ∀ b ∈ rs, b ∉ hm.blocks (gless mm))
    (hs1 : ∀ q, ¬ c.callStk q → d1.get? q = st.data.dmem.get? q) (hk1 : Kept st.data.dmem d1)
    (hso1 : Sofar c σ (hm.blocks (gless mm) ++ (rs ++ (own ++ ab))) tb d1) (henv1 : RunEnv c σ tb d1)
    (hargs1 : ArgsEnv c σ d1) (hM : MemHeld σ d1 c.ma hm (gless mm) tb)
    (hB : MemBack c σ σ' hm hm' (gless mm) (gless (mm.grow (g.2.1.used - 1))) tb tb'
      (rs ++ (own ++ ab)) d1 st'.data.dmem)
    (hobj : ObjsHeld c σ' tb' st'.data.dmem (mm.grow (g.2.1.used - 1),
      { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es')
      (hm'.blocks (gless (mm.grow (g.2.1.used - 1))) ++ rs))
    (hb : Base c 2767 σ' (hm'.blocks (gless (mm.grow (g.2.1.used - 1))) ++ rs ++ own ++ ab) tb' st') :
    Mid c s t yp p n j es' (hm'.blocks (gless (mm.grow (g.2.1.used - 1))) ++ rs) own ab σ' tb' st' ∧
      HeldW c p n j yp st'.data.dmem ∧ NextOut c j st'.data.dmem := by
  obtain ⟨hE, hf, hr, ho, hk⟩ := h.env.memBack hL hK hbl hs1 hk1 hso1 henv1 hargs1 hrs hB hb
  have he : ensured w.1 g = mm.grow (g.2.1.used - 1) := by
    unfold ensured Mem.ensure
    rw [hmm, ite_eq_left hlt, ite_eq_left (by omega)]
  refine ⟨⟨hE, h.passE, h.aEnd.agree (fun i hi ↦ hf 128 8 (by decide) i hi)
      (ho ab (List.subset_append_right _ _)), s', gs, w, g, ob, obl,
    hO.agree hf hr (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hk
      ((linksKept_of fun i hi ↦ hs1 _ fun h' ↦ (h.env.base.sofar.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)).2
        (scratchRet_of_scratch (c.call_scratch h'))).trans (hB.linksKept hM)), hmg,
    by rw [he]; exact hobj⟩, h.held.agree fun u hu ↦ ?_, fun ob' h' ↦ ?_⟩
  · have h1 := hf u 1 (by omega) 0 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  · exact WordAt.of_agree (h.next ob' (WordAt.of_agree h' fun i hi ↦ (hf 24 8 (by decide) i hi).symm))
      (hf 936 8 (by decide))

end

public section

/-! ## A call from the merge -/

/-- **A leaf at a call** that writes the return address only. -/
theorem ret_leaf [Host] {c : Ctx} {E : Env} {S : SState} {m : MachineData} (hwf : E.WFRo)
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) (hnw : NoWrap (c.R - 8#64) 2456)
    (hm : Match E S m) (hw : writesWithin S [(0, 0, 8)] = true) :
    ∀ q, ¬ InRange (c.R - 8#64) 8 q → m.dmem.get? q = E.mem0.get? q := fun q hq ↦ by
  refine hm.sameOutside_within hwf hw q ?_
  rintro ⟨l, hl, b, sz, hb, h1, h2⟩
  rw [List.mem_singleton] at hl
  subst hl
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
  unfold NoWrap at hnw
  dsimp only at h1 h2
  refine hq ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨?_, ?_⟩) <;> omega

/-- **`MergeEnv` at a call**, memory `d1` the cut's but the return address: the state the callee starts from,
the objects split into the `Mem` and the rest (`ObjsHeld.split`). -/
theorem MergeEnv.atCall [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hL : Layout c) (hE : MergeEnv c i s t yp p n bl own ab σ tb st) {d1 : DataMem}
    (hs1 : ∀ q, ¬ InRange (c.R - 8#64) 8 q → d1.get? q = st.data.dmem.get? q)
    (hk1 : Kept st.data.dmem d1) :
    (∀ q, ¬ c.callStk q → d1.get? q = st.data.dmem.get? q) ∧
      Sofar c σ (bl ++ own ++ ab) tb d1 ∧ RunEnv c σ tb d1 ∧ ArgsEnv c σ d1 ∧
      ∀ {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
        ObjsHeld c σ tb st.data.dmem w es bl →
        ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless w.1) ++ rs ∧
          (∀ b ∈ rs, b ∉ hm.blocks (gless w.1)) ∧ MemHeld σ d1 c.ma hm (gless w.1) tb ∧
          (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
            (c.S + segRunFrame + 8)) ∧
          ∀ {ex ex' : List Region} {σ' : RtState} {hm' : MemHdrs} {m' : Mem GPow} {tb' : Option GPowHdr}
            {d' : DataMem}, Sofar c σ (hm.blocks (gless w.1) ++ (rs ++ ex)) tb d1 →
            MemBack c σ σ' hm hm' (gless w.1) (gless m') tb tb' (rs ++ ex') d1 d' →
            ObjsHeld c σ' tb' d' (m', w.2) es (hm'.blocks (gless m') ++ rs) := by
  have hso := hE.base.sofar
  have henv := hE.env.1
  have hs1' : ∀ q, ¬ c.callStk q → d1.get? q = st.data.dmem.get? q := fun q hq ↦
    hs1 q fun h ↦ hq (hso.ret_callStk h)
  have safe : ∀ {q}, Safe c σ st.data.dmem q → d1.get? q = st.data.dmem.get? q := fun h ↦
    hs1' _ fun h' ↦ h.2 (scratchRet_of_scratch (c.call_scratch h'))
  refine ⟨hs1', hso.write (W := InRange (c.R - 8#64) 8)
    (fun q hq ↦ .inl (c.call_scratch (hso.ret_callStk hq))) hs1 hk1,
    henv.agree (fun q hq ↦ hk1 q (henv.mapped hq)) fun q hq ↦ safe (RunFoot.safe hL hso henv hq),
    hE.env.2.agree fun q hq ↦ safe (ArgsFoot.safe hE.env.2 hq), fun hobj ↦ ?_⟩
  have hbL : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
    hso.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hr))
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hH5 := (List.pairwise_append.mp hap.2).1
  simp only [List.pairwise_cons] at hH5
  have hdbl : Disjoint bl := by
    have h := hE.disj
    rw [List.append_assoc] at h
    exact ⟨fun r hr ↦ h.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp h.2).1⟩
  exact (hobj.agree fun q hq ↦ safe (ObjsFoot.safe hL hso henv hobj hbL hq)).split hL
    (hH5.2.2.1 (c.ra, SegRun.runBytes) (by simp)) (hH5.2.2.1 (c.la, 24) (by simp)) hdbl

/-- **The function's blocks with the `Mem`'s first**, none of the others the `Mem`'s. -/
theorem MergeEnv.splitBlocks [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg}
    {n : Nat} {bl own ab A rs : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hbl : bl = A ++ rs) (hrs : ∀ b ∈ rs, b ∉ A)
    {d1 : DataMem} (hso1 : Sofar c σ (bl ++ own ++ ab) tb d1) :
    Sofar c σ (A ++ (rs ++ (own ++ ab))) tb d1 ∧ ∀ b ∈ rs ++ (own ++ ab), b ∉ A := by
  subst hbl
  refine ⟨by simpa only [List.append_assoc] using hso1, fun b hb hbx ↦ ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · exact hrs b hb hbx
  · have h := hE.disj.2
    rw [List.append_assoc] at h
    have h1 := (List.pairwise_append.mp h).2.2 b (List.mem_append_left _ hbx) b hb
    have h2 := (hE.ownLive b hb).2
    unfold Apart at h1
    omega

/-- **A template with output `j`'s region only** (`outR`, `outAl`, the spills' alignment) after a call: its
alias, from the frame's word `176`, and its bounds. -/
theorem out_tpl [Host] {c : Ctx} (hL : Layout c) {it : BitVec 64} {g' : Nat → BitVec 64} {B : Cut2}
    (hrs : B.rs = Serial.baseRs ++ [outR]) (hal : B.aliases = [outAl])
    (hbd : B.bounds = Serial.spillAligned ++ []) (hg' : BaseG c it g') {m : MachineData}
    (h176 : WordAt m.dmem (c.R + 176#64) 8 (g' 45).toNat) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt c.k g' m) =
      (B.envAt c.k g' m).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt c.k g' m)).toNat < q.2 := by
  have hR : B.regions g' = Top.baseRegions c ++ [(g' 45, 584)] :=
    regions_of hg' (C := B) (rest := [outR]) hrs
  have hb0 : (B.envAt c.k g' m).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (B.regions g')[0]? = _ by rw [hR]; rfl)
  have hb13 : (B.envAt c.k g' m).base 13 = g' 45 :=
    Env.base_eq (n := 584) (show (B.regions g')[13]? = _ by rw [hR]; rfl)
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hal] at hq
    obtain rfl : q = outAl := List.mem_singleton.mp hq
    show (B.envAt c.k g' m).load 0 (176 + 8) 8 = (B.envAt c.k g' m).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0 h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl,
      BitVec.add_zero]
  · rw [hbd, List.append_nil] at hq
    exact spill_ok hg' hL (show (B.regions g')[0]? = _ by rw [hR]; rfl)
      (show (B.regions g')[10]? = _ by rw [hR]; rfl) (show (B.regions g')[11]? = _ by rw [hR]; rfl) q hq

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat} {m1 : MachineData} {ctrl : BitVec 64}
  {T : ProverAsm.Model.Segments.RawTable Over} {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat}
  {it : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}

/-- **`ensure`** (`2758` to `2767`): `Mid`, or a stop of `Mem::grow` stops the run (`hR`). -/
theorem ensure_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) (hK : KitImage c)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hgrow : MemGrowHoleSpec c.rt (c.S + walkFrame)) (hg : BaseG c it g)
    (hs : SeedsOk c p n j yp) (hh : HeldOk c p n j yp)
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cEnsure
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held
        (passed T (oview T).fullList.length) (DEndQ T mm held)) g st c.rel) {R : MachineState → Prop}
    (hR : ∀ st', AllocAbort st' → R st')
    (kM : ∀ (bl' ab : List Region) (σ' : RtState) (tb' : Option GPowHdr) (g' : Nat → BitVec 64)
      (st' : MachineState), BaseG c it g' → Mid c s t yp p n j es' bl' own ab σ' tb' st' →
      HeldW c p n j yp st'.data.dmem → NextOut c j st'.data.dmem →
      LinesOffLv c.threads lines (ab ++ own) →
      (∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q) →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cLinks0 (fun _ _ ↦ True) g' st' c.rel →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hD := hA.p
  have F := hD.facts
  obtain ⟨σ, ab, hE, hlo, hoff⟩ := DeltaAt.ends hL (C := cEnsure) rfl hs hh hA
  have hlo' : LinesOffLv c.threads lines (ab ++ own) := fun b hb ↦ hlo b (by
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_append_right _ hb))
  have hkit : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q :=
    fun b hb q hq ↦ (hoff b hb q hq).2.2
  obtain ⟨s', gs, w, gj, ob, obl, hO, hmm, hmg, hobj⟩ := id hE.model
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  -- the two words compared
  have hrs : cEnsure.rs = Serial.baseRs ++ [outR] := rfl
  have hRg : cEnsure.regions g = Top.baseRegions c ++ [(g 45, 584)] := regions_of hg hrs
  set E := cEnsure.envAt c.k g st.data with hEd
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456)
    (show (cEnsure.regions g)[0]? = _ by rw [hRg]; rfl)
  have hb3 : E.base 3 = c.ma := Env.base_eq (n := 768)
    (show (cEnsure.regions g)[3]? = _ by rw [hRg]; rfl)
  have hb13 : E.base 13 = g 45 := Env.base_eq (n := 584)
    (show (cEnsure.regions g)[13]? = _ by rw [hRg]; rfl)
  obtain ⟨-, -, -, h176, -⟩ := id hD.start
  have h45 : g 45 = slot ob j := BitVec.eq_of_toNat_eq
    ((hD.frame (o := 176) h176 (by decide)).2.symm.trans hO.words.2.2.2.2.2)
  have hma : (c.ma, memBytes) ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, SegRun.runBytes), (c.la, 24)] ++ bl := by simp
  have w64 := mem_word hg hA hrs (o := 736) (v := 64) (by decide)
  have e64 : (Sym.var 64).eval E = BitVec.ofNat 64 mm.used := by
    show g 64 = _
    rw [← ofNat_toNat' (g 64), ← w64.2,
      (hD.objW hma (o := 736) F.used (show 736 + 8 ≤ 768 by decide)).2]
  have hu := wordAt8_lt F.used
  obtain ⟨⟨y, hOut, -⟩, -⟩ := hO.out
  have hgu : WordAt st.data.dmem (slot ob j + 536#64) 8 gj.2.1.used := by
    have h := hOut.seg.used
    rw [BitVec.add_assoc] at h
    exact h
  have eu : (Sym.load 13 536 8).eval E = BitVec.ofNat 64 gj.2.1.used :=
    load_of hb13 (by rw [h45]; exact hgu)
  have hg32 : gj.2.1.used ≤ 2 ^ 32 := (hO.fits gj (List.mem_of_getElem? (i := 0) (by
    rw [List.getElem?_drop, Nat.add_zero]
    exact hO.gj'))).1
  have hg64 := wordAt8_lt hgu
  have huq : ∀ (s2 : WalkState GPow) (gs2 : List SegOut) (g2 : SegOut),
      RunSegs (segMachine c.plan) p
        (Pass.bs n c.threads) 0 yp (some (s2, gs2)) → gs2[j]? = some g2 →
      g2.2.1.used = gj.2.1.used := fun s2 gs2 g2 h1 h2 ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hO.segs.det h1))
    rw [Option.some.inj (h2.symm.trans hO.gj')]
  have hcd : ∀ {b : Bool}, (SBool.or (.cmp .ult .W64 (.load 13 536 8) (.var 64))
      (.cmp .eq .W64 (.load 13 536 8) (.var 64))).eval E = b → (gj.2.1.used ≤ mm.used ↔ b = true) :=
    fun h ↦ cond_used eu e64 hg64 hu h
  refine At2.walkB hp hA wEnsure ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- memory covers the segment's cells
    have hle := (hcd hc.1).mpr rfl
    have hA' := delta_next (B := cLinks0) (Q' := DEndQ T mm held) hL hg hA hm wEnsure_mem
      (rest := []) (al := []) (bd := []) rfl rfl rfl hpc (σ := [])
      (fun q hq ↦ absurd hq List.not_mem_nil) wEnsure_edges.1 wEnsure_cov.1 rfl rfl
      (fresh_none rfl) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) hD.cut
    obtain ⟨σ2, ab2, hE2, hlo2, hoff2⟩ := DeltaAt.ends hL rfl hs hh hA'
    refine kM bl ab2 σ2 tb _ st' (hg.of_gOf (σ := []) (env := E)
        (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl)
      (hE2.mid fun s2 gs2 g2 h1 h2 ↦ by rw [huq s2 gs2 g2 h1 h2]; omega) hE2.held hE2.next
      (fun b hb ↦ hlo2 b ?_)
      (fun b hb q hq ↦ (hoff2 b hb q hq).2.2) { hA' with p := trivial }
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_append_right _ hb)
  -- `Mem::grow(used - 1)`
  have hlt : mm.used < gj.2.1.used := Nat.lt_of_not_le fun h ↦
    absurd ((hcd hc.1).mp h) (by decide)
  obtain ⟨r1, r2, r3⟩ := wEnsure_callRegs
  have hreg0 : E.regions[0]? = some (c.R - 8#64, 2456) := by
    show (cEnsure.regions g)[0]? = _
    rw [hRg]
    rfl
  have hEr : ∀ r < 13, E.regions[r]? = (Top.baseRegions c)[r]? := fun r hr ↦ by
    show (cEnsure.regions g)[r]? = _
    rw [hRg, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]
  have hrsp1 : rspOf st1.data = c.R - 8#64 := leaf_rsp hreg0 hm r1
  have hrdi1 : reg st1.data .rdi = c.ma := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ r2]
    show E.base 3 + BitVec.ofInt 64 0 = _
    rw [hb3, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrsi1 : (reg st1.data .rsi).toNat = gj.2.1.used - 1 := by
    have e : reg st1.data .rsi = BitVec.ofNat 64 gj.2.1.used - BitVec.ofNat 64 1 := by
      show st1.data.regs.get64 .rsi = _
      rw [hm.regs .rsi _ r3]
      show BinOp.apply .sub .W64 ((Sym.load 13 536 8).eval E) (BitVec.ofNat 64 1) = _
      rw [eu, sub_apply64]
    have h1 : (BitVec.ofNat 64 gj.2.1.used).toNat = gj.2.1.used := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64]
    rw [e, toNat_sub_ofNat_le (by rw [h1]; omega), h1]
  -- the leaf writes the return address only
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := ret_leaf hA.wf hreg0 (hE.env.objs.1.1 (c.R - 8#64, 2456) (by simp)) hm wEnsure_withinC
  obtain ⟨hs1', hso1, henv1, hargs1, hsplit⟩ := hE.env.atCall hL hs1 hk1
  obtain ⟨hm0, rs, hbl, hrs0, hM, hes, hcont⟩ := hsplit hobj
  dsimp only at hbl hrs0 hM hes hcont
  rw [hmm] at hbl hrs0 hM hcont
  obtain ⟨hsoB, hrest⟩ := hE.env.splitBlocks hbl hrs0 hso1
  have hpre : MemCallPre c.rt (c.S + walkFrame) σ (reg st1.data .rdi) hm0 (gless mm) tb st1.data ∧
      (reg st1.data .rsi).toNat < 2 ^ 32 ∧ (gless mm).used ≤ (reg st1.data .rsi).toNat := by
    rw [hrdi1, hrsi1]
    refine ⟨memCallPre hL hsoB henv1 hM hes hrsp1 (hm.df.trans hD.df), by omega, ?_⟩
    show mm.used ≤ _
    omega
  -- output `j`'s window is a block of the function's
  have hwin : ∀ (r : Nat) (b : BitVec 64) (k : Nat), 13 ≤ r → E.regions[r]? = some (b, k) → ∀ i < k,
      MemQuiet c σ tb hm0 (gless mm) st1.data.dmem (b + BitVec.ofNat 64 i) := fun r b k hr h i hi ↦ by
    have h' : (Top.baseRegions c ++ [(g 45, 584)])[r]? = some (b, k) := hRg ▸ h
    have hr' : r = 13 := by
      have := (List.getElem?_eq_some_iff.mp h').1
      rw [List.length_append, baseRegions_length, List.length_singleton] at this
      omega
    subst hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h'.symm.trans rfl)).symm
    have hin := List.mem_append_left ab hO.blocks.1
    exact quiet_live hL hsoB (b := (ob, outBytes * gs.length)) (List.mem_append_right _ hin)
      (hrest _ (List.mem_append_right _ hin)) (by rw [h45]; exact slot_in hj hi)
  refine (At2.callS (Stp := AllocAbort) (B := cLinks0) (H' := NoH)
    (Pc := fun m ↦ MemCallPre c.rt (c.S + walkFrame) σ (reg m .rdi) hm0 (gless mm) tb m ∧
      (reg m .rsi).toNat < 2 ^ 32 ∧ (gless mm).used ≤ (reg m .rsi).toNat)
    (Qc := fun m m' ↦ MemCallPost c.rt (c.S + walkFrame) σ (reg m .rdi) hm0 (gless mm) tb
      ((gless mm).grow (reg m .rsi).toNat) (fun _ ↦ False) [] (fun _ _ ↦ True) m m' ∧ HoleKept m m')
    (P' := fun g' m ↦ BaseG c it g' ∧ m.df = false ∧ ∃ σ' hm' tb',
      MemBack c σ σ' hm0 hm' (gless mm) (gless (mm.grow (gj.2.1.used - 1))) tb tb'
        (rs ++ (own ++ ab)) st1.data.dmem m.dmem) hA hm hpc
    (hgrow σ hm0 (gless mm) tb) hpre rfl (σ := []) (res := []) (resM := []) (p := 14)
    (lim := Serial.writable) (clim := [(3, 0, 768)]) (cp := [])
    (Rc := MemRc c σ tb hm0 (gless mm) st1.data) wEnsure_edges.2 fun st2 hpost ↦ ?_).bind
    fun st2 h ↦ h.elim (fun hA2 ↦ ?_) fun h ↦ .done _ (hR st2 h)
  · obtain ⟨hP, hhole⟩ := hpost
    rw [hrdi1, hrsi1] at hP
    obtain ⟨hdf2, σ', hm', tb', hB, hrt⟩ := memBack hL hsoB hrsp1 htb0 hrest hP hhole
    set g' := gC [] [] [] E st2.data
    have hgl : ∀ i, g' i = g i := fun _ ↦ rfl
    have hg' : BaseG c it g' := baseG_of_low hg fun i _ ↦ hgl i
    have h176b : WordAt st2.data.dmem (c.R + 176#64) 8 (g 45).toNat :=
      WordAt.of_agree (hD.frame (o := 176) h176 (by decide)) fun i hi ↦ by
        have hq := quiet_frame hL hsoB henv1 (p := c.R + 176#64 + BitVec.ofNat 64 i)
          (inRange_off (show 176 + i < 2448 by omega))
        exact (hB.quiet _ hq).1.trans (hs1' _ hq.2.1)
    obtain ⟨hal, hbd⟩ := out_tpl hL (B := cLinks0) rfl rfl rfl hg' h176b
    refine ⟨memCall_eff hL hK hEr hwin (fun r b k hr i hi ↦ hk1 _ (hA.wf.mapped r b k hr i hi)) hsoB
        henv1 hrsp1 hB hrt, (fun q hq ↦ by cases hq), fresh2_none (by decide), hal, hbd,
      fun a h ↦ ?_, hg', hdf2, σ', hm', tb', hB⟩
    · -- the frame
      exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) wEnsure_cov.2
        (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  · -- past the call: `Mid`
    obtain ⟨hg', hdf2, σ', hm', tb', hB⟩ := hA2.p
    have hsoF : Sofar c σ' (hm'.blocks (gless (mm.grow (gj.2.1.used - 1))) ++ rs ++ own ++ ab) tb'
        st2.data.dmem := Sofar.congr hB.after fun _ ↦ mem_rotate
    obtain ⟨hMid, hHW, hNx⟩ := (hE.grown hL hK hO hmm hmg hlt hbl hrs0 hs1' hk1 hsoB henv1
      hargs1 hM hB (hcont hsoB hB) (base_of_at2 hA2 rfl hL hdf2 hsoF))
    exact kM _ ab σ' tb' _ st2 hg' hMid hHW hNx hlo' hkit { hA2 with p := trivial }

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
