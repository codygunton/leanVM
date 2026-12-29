module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksTaken

/-!
# `merge`'s links in `segments::run` (x86-64): the state across the take

- `takeW`, `TakeWr`: the bytes the take's leaves (`2767`) write: frame words, the return address of the call of
  `free`, output `j`'s links' header;
- `MergeEnv.takeWr`: the merge's shared facts there;
- `MergeEnv.repart`: blocks moved from the function's `own` to the extra ones;
- `Mid.take`: `Mid` once the links are taken (`TakenAt`): output `j` without links, the table taken and its
  `Vec`s among the extra blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut segMerge segmentCount)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints (GPowHdr gpowBytes inRange_off)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel emptyGroupLabel)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt vecHdr_unique)

open ProverX64V3Clmul.Execute.WalkMem (memBytes)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- The frame's words the take writes: the items left (`88`), the segment's own cells (`520`, `912`, `688`,
`680`), the mask (`640`), the table's block (`728`, `736`), the iterator (`1024` to `1088`); and an item's: its `Vec`
(`168`, `288`, `296`) and its key's `h2` (`648`). -/
def takeW : List (Nat × Nat) :=
  [(88, 8), (520, 4), (640, 8), (680, 4), (688, 4), (728, 16), (912, 4), (1024, 64),
    (168, 8), (288, 16), (648, 8)]

/-- **The bytes a leaf of the take writes**, output `j` at `o`. -/
def TakeWr [Kraken.Labels] (c : Ctx) (o q : BitVec 64) : Prop :=
  InWords c takeW q ∨ InRange (c.R - 8#64) 8 q ∨ InRange (o + 440#64) 32 q

/-- **The links taken** at directive `i`, `d0` the memory at `Mid`: output `j` holds its segment without
links; the table taken, `t` at `ctrl`, and its `Vec`s `lvh` are among the extra blocks and hold what they held in
`d0`, the segment's links. -/
structure TakenAt [ObPin] [Host] (c : Ctx) (i : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d0 : DataMem) (ctrl : BitVec 64)
    (T : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr) (st : MachineState) : Prop where
  env : MergeEnv c i s t yp p n bl own (ab ++ (HashTable.block 32 ctrl T.mask ++ linkBlocks T lvh)) σ tb st
  passE : PassE c p n yp es'
  aEnd : AEnd c p (bnd n c.threads j) ab st.data.dmem
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  same : ∀ q, InRegions (HashTable.block 32 ctrl T.mask ++ linkBlocks T lvh) q ∨
    (T.mask = 0 ∧ InRange ctrl 16 q) → st.data.dmem.get? q = d0.get? q
  group : T.mask = 0 → ∀ q, InRange ctrl 16 q → InRegions c.KS.ro q
  vecs : ∀ i ≤ T.mask, (T.ctrl i).toNat < 0x80 →
    VecHdrAt d0 (linkBucket ctrl i + 8#64) (lvh i) (T.val i).length
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
      (ob : BitVec 64) (obl : Nat → List Region),
    MergeOuts c yp p n j own s' gs w g ob obl
      (g.1, taken (midSeg w.1 g (lastOf j gs.length)), g.2.2) st.data.dmem ∧
    (WordAt d0 (c.R + 176#64) 8 (slot ob j).toNat ∧
      WordAt d0 (slot ob j + 512#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.1.1 ∧
      WordAt d0 (slot ob j + 516#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.1.2 ∧
      WordAt d0 (slot ob j + 520#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.2.1 ∧
      WordAt d0 (slot ob j + 524#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.2.2) ∧
    LinksAt d0 (slot ob j + 440#64) ctrl T g.2.1.links ∧
    SegWalk.GenTableAt 32 HashTable.enc32 HashTable.foldHash32 UInt32.toNat d0 (slot ob j + 440#64) ctrl T ∧
    segMerge w g p (bnd n c.threads j) (lastOf j gs.length) =
      mergeRest (ensured w.1 g) { w.2.1 with steps := w.2.1.steps + g.1.steps } w.2.2
        (midSeg w.1 g (lastOf j gs.length)) p (bnd n c.threads j) (lastOf j gs.length) ∧
    ObjsHeld c σ tb st.data.dmem
      (ensured w.1 g, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2) (c.es0 ++ es') bl

end

public section

/-- Regions pairwise apart stay so in another order. -/
theorem disj_perm {l l' : List Region} (hp : l.Perm l') (h : Disjoint l) : Disjoint l' :=
  ⟨fun r hr ↦ h.1 r (hp.symm.subset hr), (hp.pairwise_iff fun h ↦ apart_swap h).mp h.2⟩

/-- The segment at the cut has well-formed fixups if the segment ran. -/
theorem midSeg_fixOk {m : ProverAsm.Model.Execute.Mem GPow} {g : SegOut} {last : Bool} (h : SegFixOk g.2.1) :
    SegFixOk (midSeg m g last) := fun i hi ↦ by
  obtain ⟨a1, a2, a3, a4⟩ := h i hi
  exact ⟨a1, a2, a3, by
    show ((g.2.1.overlay _).map _).isSome = true
    rw [Option.isSome_map]
    exact a4⟩

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own own' ab ys : List Region} {tb : Option GPowHdr}
  {σ : RtState} {st st' : MachineState}

omit [Host] in
theorem takeW_below : Below takeW := by decide

/-- **Memory across a leaf of the take**: the caller's own words, objects and blocks are as before but output
`j`'s links' header, and with them the merge's shared facts. -/
theorem MergeEnv.takeWr [ObPin] (hL : Layout c)
    (hE : MergeEnv c i s t yp p n bl own ab σ tb st) {s' w : WalkState GPow} {gs : List SegOut}
    {g gj : SegOut} {ob : BitVec 64} {obl : Nat → List Region}
    (hO : MergeOuts c yp p n j own s' gs w g ob obl gj st.data.dmem) (hat : c.At i' st')
    (hdf : st'.data.df = false) (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (TakeWr c (slot ob j))) :
    MergeEnv c i' s t yp p n bl own ab σ tb st' ∧
      (∀ o k, o + k ≤ 2448 → OffW takeW o k →
        AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k) ∧
      AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 ∧
      (∀ q, InRegions (own ++ ab) q → ¬ InRange (slot ob j + 440#64) 32 q →
        st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, InRegions ab q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ q, RoByte c q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
        ObjsHeld c σ tb st.data.dmem x es bl → ObjsHeld c σ tb st'.data.dmem x es bl) ∧
      WalkMem.LinksKept c.ma st.data.dmem st'.data.dmem := by
  have hso := hE.base.sofar
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨hob, hR⟩ := hO.blocks
  have p1 := List.pairwise_append.mp hE.objs.1.2
  have p2 := List.pairwise_append.mp p1.1
  have nwO : ∀ r ∈ own, NoWrap r.1 r.2 := fun r hr ↦
    hE.disj.1 r (List.mem_append_left _ (List.mem_append_right _ hr))
  -- the header is in the outputs' block
  have hhd : ∀ q, InRange (slot ob j + 440#64) 32 q → InRange ob (outBytes * gs.length) q := fun q hq ↦ by
    obtain ⟨k, hk', rfl⟩ := InRange.exists hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_in hj (show 440 + k < 584 by omega)
  have offH : ∀ r : Region, NoWrap r.1 r.2 → Apart r.1 r.2 ob (outBytes * gs.length) → ∀ q, InRange r.1 r.2 q →
      ¬ InRange (slot ob j + 440#64) 32 q := fun r hn ha q hq hh ↦
    not_inRange_of_apart' hn (nwO _ hob) ha hq (hhd q hh)
  have objA : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)] ++ bl, Apart r.1 r.2 ob (outBytes * gs.length) := fun r hr ↦ p2.2.2 r hr _ hob
  have hWa : ∀ q, TakeWr c (slot ob j) q → Wable c (bl ++ own ++ ab) q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (inWords_scratch hso takeW_below hq)
    · exact .inl (c.call_scratch (hso.ret_callStk hq))
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hob)), hhd q hq⟩
  -- off the stack and the header
  have sm : ∀ {q}, ¬ scratchRet c.m0 (c.S + segRunFrame) q → ¬ InRange (slot ob j + 440#64) 32 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun h1 h2 ↦ hs _ fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact h1 (scratchRet_of_scratch (inWords_scratch hso takeW_below hq))
    · exact h1 (scratchRet_of_scratch (c.call_scratch (hso.ret_callStk hq)))
    · exact h2 hq
  have ro : ∀ q, RoByte c q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hs q fun h ↦ (hso.ro_quiet hq).2.2.2 (hWa q h)
  -- the frame
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → OffW takeW o k →
      AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k := fun {o k} hon hav u hu ↦ by
    refine hs _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact frameW_off hso takeW_below hon hav hu hq
    · unfold InRange at hq
      bv_omega
    · refine offH (c.R - 8#64, 2456) (hE.objs.1.1 _ (by simp)) (objA _ (by simp)) _ ?_ hq
      rw [← frame_add c o, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Hints.inRange_off0 (show o + 8 + u < 2456 by omega)
  have fw : ∀ {o k v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      OffW takeW o k → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v := fun hw h1 h2 ↦
    WordAt.of_agree hw (fa h1 h2)
  -- the function's blocks
  have lvl : ∀ r ∈ own ++ ab, ∀ q, InRange r.1 r.2 q → ¬ InRange (slot ob j + 440#64) 32 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr q hq h2 ↦
    sm (hso.live_safe (hE.ownLive r hr).1 hq).2 h2
  have agAb : ∀ q, InRegions ab q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q ⟨r, hr, hq⟩ ↦
    lvl r (List.mem_append_right _ hr) q hq (offH r (hE.disj.1 r (List.mem_append_right _ hr))
      (apart_swap (p1.2.2 _ (List.mem_append_right _ hob) r hr)) q hq)
  have agOwn : ∀ r ∈ own, r ≠ (ob, outBytes * gs.length) → ∀ q, InRange r.1 r.2 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr hne q hq ↦
    lvl r (List.mem_append_left _ hr) q hq (offH r (nwO r hr) (pairwise_apart p2.2.1 hr hob hne) q hq)
  have obj : ∀ r ∈ objRegions c, Apart r.1 r.2 ob (outBytes * gs.length) → ∀ q, InRange r.1 r.2 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr ha q hq ↦
    sm (hso.obj_safe hL hr hq).2 (offH r (hL.objs_noWrap r hr) ha q hq)
  have agRa : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 := fun u hu ↦ by
    refine obj (c.ra, SegRun.runBytes) (by simp [objRegions]) (objA _ (by simp)) _ ?_
    exact inRange_off (show 40 + u < 288 by omega)
  -- the callees' environments
  have agR : ∀ q, RunFoot c tb q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    sm (RunFoot.safe hL hso hE.env.1 hq).2 fun h ↦ runFoot_off hL hso hE.env.1
      (bs := [(ob, outBytes * gs.length)]) (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact List.mem_append_left _ (List.mem_append_right _ hob)) hq ⟨_, List.mem_singleton_self _, hhd q h⟩
  have agRo : ∀ q, InRegions segRunRoRegions q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q ⟨r, hr, hin⟩ ↦ ro q (.inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩)
  have agA : ∀ q, ArgsFoot q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    rcases hq with hq | ⟨a, ha, hq⟩
    · exact agRo q ⟨(addrOf emptyTableLabel, 32),
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
    · rw [argsConsts_len a ha] at hq
      exact agRo q ⟨(addrOf a.1, 16), List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨a, ha, rfl⟩)), hq⟩
  -- the named blocks are not the outputs'
  obtain ⟨hh, buf, hN, eob, ecap⟩ := hR.held
  have nd : (ob, outBytes * gs.length) ∉ hh.hp.block 8 ++ ([(hh.bp, 8 * hh.nb)] ++ (hh.hc.block 8 ++
      (hh.hd.block 8 ++ (hh.ha.block 48 ++ (hh.hg.blocks yp.1.g ++ buf))))) := by
    have h := hN.nodup
    simp only [Hdrs.all, Hdrs.vecs, List.append_assoc] at h
    rw [eob, ecap] at h
    exact (List.nodup_cons.mp h).1
  have hsv := hE.base.saved
  refine ⟨⟨⟨hat, hdf, ⟨fun u hu ↦ ?_, ?_⟩, hso.write hWa hs hk⟩, hE.pass,
    hE.site.write hL hso hWa hs hk fun u hu ↦ fa (o := 64) (k := 8) (by decide) (by decide) u hu, ?_,
    ⟨hE.env.1.agree (fun p hp ↦ hk p (hE.env.1.mapped hp)) agR, hE.env.2.agree agA⟩, hE.fit, ?_, ?_, ?_, hE.ownLive,
        hE.disj, hE.objs.1,
    fun u hu ↦ hk _ (hE.objs.2.1 u hu), fun u hu ↦ hk _ (hE.objs.2.2.1 u hu),
    fun u hu ↦ hk _ (hE.objs.2.2.2 u hu)⟩, fun o k h1 h2 ↦ fa h1 h2, agRa,
    fun q ⟨r, hr, hq⟩ h2 ↦ lvl r hr q hq h2, agAb, ro, fun hobj ↦ ?_,
    linksKept_of fun u hu ↦ obj (c.ma, memBytes) (by simp [objRegions]) (objA _ (by simp)) _ (linksW_in hu)⟩
  · -- the saved registers
    have hlen : savedRegs.length = 6 := rfl
    refine WordAt.of_agree (hsv.1 u hu) (fa (by omega) fun x hx ↦ .inr ?_)
    have := (takeW_below x hx).2
    omega
  · refine WordAt.of_agree hsv.2 (fa (o := 2440) (k := 8) (by decide) fun x hx ↦ .inr ?_)
    have := (takeW_below x hx).2
    omega
  · -- the slots
    obtain ⟨it, h⟩ := hE.slots
    exact ⟨it, slots_of_words (fun hw ho hon ↦ fw hw hon
      ((by decide : ∀ o ∈ slotOffs, OffW takeW o 8) _ ho)) h⟩
  · -- the prediction
    obtain ⟨hc, hd', ha, hP, hA, hcs, hds, has, h480, h256⟩ := hE.pred
    have e1 : hc = hh.hc := by
      obtain ⟨_, h⟩ := hN.cursors
      exact vecHdr_unique hP.cursors h
    have e2 : hd' = hh.hd := by
      obtain ⟨_, h⟩ := hN.steps
      have h' := hP.dcurs
      rw [BitVec.add_assoc] at h'
      exact vecHdr_unique h' h
    have e3 : ha = hh.ha := by
      obtain ⟨_, h⟩ := hN.args
      exact vecHdr_unique hA.hdr h
    have s1 : ∀ q, InRegions (hc.block 8) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
      fun q ⟨r, hr, hin⟩ ↦ agOwn r (hcs hr) (fun e ↦ nd (by
        rw [e, e1] at hr
        simp only [List.mem_append]
        tauto)) q hin
    have s2 : ∀ q, InRegions (hd'.block 8) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
      fun q ⟨r, hr, hin⟩ ↦ agOwn r (hds hr) (fun e ↦ nd (by
        rw [e, e2] at hr
        simp only [List.mem_append]
        tauto)) q hin
    have s3 : ∀ q, InRegions (ha.block 48) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
      fun q ⟨r, hr, hin⟩ ↦ agOwn r (has hr) (fun e ↦ nd (by
        rw [e, e3] at hr
        simp only [List.mem_append]
        tauto)) q hin
    exact ⟨hc, hd', ha, hP.agree (fa (by decide) (by decide)) (fun i hi k hk ↦ s1 _
        (vec_elem_in hP.cursors hi hk)) (fun i hi k hk ↦ s2 _ (vec_elem_in hP.dcurs hi hk)),
      hA.agree (fa (by decide) (by decide)) (fun i hi k hk ↦ s3 _ (vec_elem_in hA.hdr hi hk)),
      hcs, hds, has, fw h480 (by decide) (by decide), fw h256 (by decide) (by decide)⟩
  · -- the setup's words
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE.setup
    exact ⟨h0, fw h1 (by decide) (by decide), fw h2 (by decide) (by decide), fw h3 (by decide) (by decide),
      fw h4 (by decide) (by decide), fw h5 (by decide) (by decide), fw h6 (by decide) (by decide),
      fw h7 (by decide) (by decide), fw h8 (by decide) (by decide)⟩
  · -- the bounds
    obtain ⟨bp, w1, w2, w3, hbp, w4, w5⟩ := hE.bounds
    have ebp : bp = hh.bp := BitVec.eq_of_toNat_eq (w1.2.symm.trans hN.bounds.2)
    have hbO : (hh.bp, 8 * hh.nb) ∈ own := (hN.mem _).mpr (.inl (by simp [Hdrs.all, Hdrs.vecs]))
    have hne : (bp, 8 * (segmentCount n c.threads + 1)) ≠ (ob, outBytes * gs.length) := fun e ↦ by
      have hne' : (hh.bp, 8 * hh.nb) ≠ (ob, outBytes * gs.length) := fun e' ↦ nd (by
        rw [← e']
        simp)
      have h1 := pairwise_apart p2.2.1 hbO hob hne'
      have h2 : 0 < 8 * hh.nb := (hE.ownLive _ (List.mem_append_left _ hbO)).2
      rw [← e, ebp] at h1
      unfold Apart at h1
      dsimp only at h1
      omega
    exact ⟨bp, fw w1 (by decide) (by decide), fw w2 (by decide) (by decide), fun i hi ↦
      WordAt.of_agree (w3 i hi) fun k hk ↦ agOwn _ hbp hne _ (inRange_off (by omega)), hbp,
      fw w4 (by decide) (by decide), fw w5 (by decide) (by decide)⟩
  · -- the caller's objects
    refine hobj.agree fun q hq ↦ ?_
    have hbL : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
      hso.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hr))
    refine sm (ObjsFoot.safe hL hso hE.env.1 hobj hbL hq).2 ?_
    rcases hq with hq | hq | hq | ⟨r, hr, hin⟩ | hq | hq | ⟨cg, g1, g2, hin⟩
    · exact offH (c.ma, memBytes) (hE.objs.1.1 _ (by simp)) (objA _ (by simp)) q hq
    · exact offH (c.ra, SegRun.runBytes) (hE.objs.1.1 _ (by simp)) (objA _ (by simp)) q hq
    · exact offH (c.la, 24) (hE.objs.1.1 _ (by simp)) (objA _ (by simp)) q hq
    · exact offH r (hE.disj.1 r (List.mem_append_left _ (List.mem_append_left _ hr)))
        (objA r (List.mem_append_right _ hr)) q hin
    · exact fun h ↦ runFoot_off hL hso hE.env.1 (bs := [(ob, outBytes * gs.length)]) (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact List.mem_append_left _ (List.mem_append_right _ hob)) (.inl hq)
        ⟨_, List.mem_singleton_self _, hhd q h⟩
    · exact fun h ↦ runFoot_off hL hso hE.env.1 (bs := [(ob, outBytes * gs.length)]) (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact List.mem_append_left _ (List.mem_append_right _ hob)) (.inr (.inl hq))
        ⟨_, List.mem_singleton_self _, hhd q h⟩
    · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hEG, -⟩ := hobj
      obtain ⟨a1, -, -, -, a5⟩ := hEG cg g1 g2
      exact offH (cg, 16) a1 (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (hE.ownLive _ (List.mem_append_left _ hob)).1))) q hin

/-- **Blocks `ys` moved from the function's `own` to the extra ones**: the merge's named blocks stay in `own'`
(its outputs' facts `hO`). -/
theorem MergeEnv.repart [ObPin] (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hp : own.Perm (own' ++ ys))
    {s' w : WalkState GPow} {gs : List SegOut} {g gj : SegOut} {ob : BitVec 64}
    {obl : Nat → List Region} (hO : MergeOuts c yp p n j own' s' gs w g ob obl gj st.data.dmem) :
    MergeEnv c i s t yp p n bl own' (ab ++ ys) σ tb st := by
  have hq : (bl ++ own ++ ab).Perm (bl ++ own' ++ (ab ++ ys)) :=
    ((hp.append_left bl).append_right ab).trans (by
      simp only [List.append_assoc]
      exact (List.perm_append_comm.append_left own').append_left bl)
  obtain ⟨hh, buf, hN, -, -⟩ := hO.blocks.2.held
  have hdO := disj_perm hp ⟨fun r hr ↦ hE.disj.1 r (List.mem_append_left _ (List.mem_append_right _ hr)),
    (List.pairwise_append.mp (List.pairwise_append.mp hE.disj.2).1).2.1⟩
  refine { hE with
    base := ⟨hE.base.at', hE.base.df, hE.base.saved, Sofar.congr hE.base.sofar fun b ↦ hq.symm.mem_iff⟩
    pred := ?_
    bounds := ?_
    site := hE.site.sub fun b hb ↦ hq.mem_iff.mpr hb
    ownLive := fun b hb ↦ hE.ownLive b ?_
    disj := disj_perm hq hE.disj
    objs := ⟨disj_perm ?_ hE.objs.1, hE.objs.2⟩ }
  · obtain ⟨hc, hd, ha, hP, hA, -, -, -, h480, h256⟩ := hE.pred
    have e1 : hc = hh.hc := by
      obtain ⟨_, h⟩ := hN.cursors
      exact vecHdr_unique hP.cursors h
    have e2 : hd = hh.hd := by
      obtain ⟨_, h⟩ := hN.steps
      have h' := hP.dcurs
      rw [BitVec.add_assoc] at h'
      exact vecHdr_unique h' h
    have e3 : ha = hh.ha := by
      obtain ⟨_, h⟩ := hN.args
      exact vecHdr_unique hA.hdr h
    refine ⟨hc, hd, ha, hP, hA, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, h480, h256⟩
    · rw [e1] at hr
      exact (hN.mem r).mpr (.inl (by simp [Hdrs.all, Hdrs.vecs, hr]))
    · rw [e2] at hr
      exact (hN.mem r).mpr (.inl (by simp [Hdrs.all, Hdrs.vecs, hr]))
    · rw [e3] at hr
      exact (hN.mem r).mpr (.inl (by simp [Hdrs.all, Hdrs.vecs, hr]))
  · obtain ⟨bp, w1, w2, w3, hbp, w4, w5⟩ := hE.bounds
    refine ⟨bp, w1, w2, w3, ?_, w4, w5⟩
    have ebp : bp = hh.bp := BitVec.eq_of_toNat_eq (w1.2.symm.trans hN.bounds.2)
    have hbO : (hh.bp, 8 * hh.nb) ∈ own' := (hN.mem _).mpr (.inl (by simp [Hdrs.all, Hdrs.vecs]))
    refine (List.mem_append.mp (hp.subset hbp)).resolve_right fun hy ↦ ?_
    have h1 := (List.pairwise_append.mp hdO.2).2.2 _ hbO _ hy
    have h2 : 0 < 8 * hh.nb := (hE.ownLive _ (List.mem_append_left _
      (hp.symm.subset (List.mem_append_left _ hbO)))).2
    rw [ebp] at h1
    unfold Apart at h1
    dsimp only at h1
    omega
  · have h : b ∈ own' ++ ys ∨ b ∈ ab := by
      simp only [List.mem_append] at hb ⊢
      tauto
    exact h.elim (fun h ↦ List.mem_append_left _ (hp.symm.subset h)) (List.mem_append_right _)
  · simpa only [List.append_assoc] using hq.append_left [(c.R - 8#64, 2456), (c.res, walkResBytes),
      (c.ma, memBytes), (c.ra, SegRun.runBytes), (c.la, 24)]

/-- **The take**: a leaf from `Mid` that writes frame words and hashbrown's empty table over output `j`'s
links' header (`hw0`, `hwz`). -/
theorem Mid.take [ObPin] (hL : Layout c) (hK : KitImage c) (h : Mid c s t yp p n j es' bl own ab σ tb st)
    (hW : HeldW c p n j yp st.data.dmem) (hN : NextOut c j st.data.dmem) {o : BitVec 64}
    (h176 : WordAt st.data.dmem (c.R + 176#64) 8 o.toNat) (hat : c.At i' st')
    (hdf : st'.data.df = false) (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (TakeWr c o))
    (hw0 : WordAt st'.data.dmem (o + 440#64) 8 (addrOf emptyGroupLabel).toNat)
    (hwz : ∀ q < 3, WordAt st'.data.dmem (o + 440#64 + BitVec.ofNat 64 (8 * (q + 1))) 8 0) :
    ∃ (ctrl : BitVec 64) (T : ProverAsm.Model.Segments.RawTable (List Nat)) (lvh : Nat → VecHdr)
      (own' : List Region), own' ⊆ own ∧ ctrl.toNat % 16 = 0 ∧ TableHdrAt st.data.dmem (o + 440#64) ctrl T ∧
        TakenAt c i' s t yp p n j es' bl own' ab σ tb st.data.dmem ctrl T lvh st' := by
  obtain ⟨s', gs, w, g, ob, obl, hO, hmg, hobj⟩ := h.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have hE := h.env
  have hso := hE.base.sofar
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨hE1, fa, hra, hown, hab, ro, hobj', hlk⟩ := hE.takeWr hL hO hat hdf hk hs
  have fw : ∀ {u k v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 u) k v → u + k ≤ 2448 →
      OffW takeW u k → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 u) k v := fun hw h1 h2 ↦
    WordAt.of_agree hw (fa _ _ h1 h2)
  -- the empty table
  have hgr : ∀ q, InRange (addrOf emptyGroupLabel) 16 q → InRegions c.KS.ro q := fun q hq ↦
    ⟨(addrOf emptyGroupLabel, 16), List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self), hq⟩
  obtain ⟨-, hgb, hga⟩ := hE.env.2.consts (emptyGroupLabel, List.replicate 16 HashTable.ctrlEmpty)
    List.mem_cons_self
  have hfix : SegFixOk (midSeg w.1 g (lastOf j gs.length)) := by
    obtain ⟨-, -, hrun⟩ := ProverAsm.Model.Segments.runSegs_get hO.segs
    obtain ⟨_, _, hwk, -⟩ := hrun j g hO.gj'
    exact midSeg_fixOk (ProverAsm.Model.Segments.segWalk_fixOk hwk)
  have hdO : Disjoint own := ⟨fun r hr ↦ hE.disj.1 r (List.mem_append_left _ (List.mem_append_right _ hr)),
    (List.pairwise_append.mp (List.pairwise_append.mp hE.disj.2).1).2.1⟩
  have hf : ∀ r ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8), (1744, gpowBytes)] ++ heldW,
      r.1 + r.2 ≤ 2448 ∧ OffW takeW r.1 r.2 := by decide
  obtain ⟨ctrl, T, lvh, own', obl', hperm, hsub, -, -, hO', hLk, hG, hv, h0⟩ :=
    hO.take hdO (fun b hb ↦ (hE.ownLive b (List.mem_append_left _ hb)).2)
      (fun b hb ↦ (hso.apart.2.2 b (hE.ownLive b (List.mem_append_left _ hb)).1).2.2.2.2.2) hfix
      (fun r hr ↦ fa _ _ (hf r hr).1 (hf r hr).2) hra
      (fun q ⟨r, hr, hq⟩ ↦ hown q ⟨r, List.mem_append_left _ hr, hq⟩) (fun q hq ↦ ro q (hK q hq)) hlk
      (e := addrOf emptyGroupLabel) hw0
      (by have := hwz 0 (by decide); rwa [BitVec.add_assoc] at this)
      (by have := hwz 1 (by decide); rwa [BitVec.add_assoc] at this)
      (by have := hwz 2 (by decide); rwa [BitVec.add_assoc] at this) hga
      (ProverX64V3Clmul.Hints.BytesAt.of_agree hgb fun u hu ↦ ro _ (hK _ (.inl (hgr _
        (ProverX64V3Clmul.Hints.inRange_off0 (by simpa using hu)))))) hgr
  obtain ⟨_, hT, -⟩ := id hG
  have hown4 : WordAt st.data.dmem (c.R + 176#64) 8 (slot ob j).toNat ∧
      WordAt st.data.dmem (slot ob j + 512#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.1.1 ∧
      WordAt st.data.dmem (slot ob j + 516#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.1.2 ∧
      WordAt st.data.dmem (slot ob j + 520#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.2.1 ∧
      WordAt st.data.dmem (slot ob j + 524#64) 4 (midSeg w.1 g (lastOf j gs.length)).own.2.2 := by
    obtain ⟨⟨y, hOut, -⟩, -⟩ := hO.out
    obtain ⟨o1, o2, o3, o4⟩ := hOut.seg.own
    rw [BitVec.add_assoc] at o1 o2 o3 o4
    exact ⟨h176, o1, o2, o3, o4⟩
  refine ⟨ctrl, T, lvh, own', fun b hb ↦ hperm.symm.subset (List.mem_append_left _ hb), hT.align, hLk.hdr,
      hE1.repart hperm hO', h.passE,
    h.aEnd.agree (fun u hu ↦ fa 128 8 (by decide) (by decide) u hu) hab, hW.agree fun u hu ↦ ?_,
    fun ob' h' ↦ ?_, fun q hq ↦ ?_, h0, hv, s', gs, w, g, ob, obl', hO', hown4, hLk, hG, hmg, hobj' hobj⟩
  · have hu' : u + 1 ≤ 2448 ∧ OffW takeW u 1 := by
      refine ⟨by omega, fun x hx ↦ ?_⟩
      simp only [takeW, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    have h1 := fa u 1 hu'.1 hu'.2 0 (by omega)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  · exact fw (hN ob' (WordAt.of_agree h' fun u hu ↦ (fa 24 8 (by decide) (by decide) u hu).symm))
      (by decide) (by decide)
  · rcases hq with ⟨r, hr, hq⟩ | ⟨hm, hq⟩
    · -- a block of output `j`: not the outputs'
      have hr' := hsub r hr
      refine hown q ⟨r, List.mem_append_left _ (hO.blocks.2.sub j hj hr'), hq⟩ fun hh ↦ ?_
      obtain ⟨k, hk', rfl⟩ := InRange.exists hh
      refine not_inRange_of_apart' (hdO.1 r (hO.blocks.2.sub j hj hr')) (hdO.1 _ hO.blocks.1)
        (pairwise_apart hdO.2 (hO.blocks.2.sub j hj hr') hO.blocks.1 (hO.blocks.2.fresh j hj r hr')) hq ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact slot_in hj (show 440 + k < 584 by omega)
    · exact ro q (hK q (.inl (h0 hm q hq)))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
