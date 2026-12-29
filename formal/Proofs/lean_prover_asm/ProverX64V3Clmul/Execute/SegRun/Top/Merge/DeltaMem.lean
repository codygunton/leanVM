module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.RowsPart
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Worker.KitFixups

/-!
# `merge`'s deltas in `segments::run` (x86-64): the merge's facts at the changed memory

The deltas written so far lie in the block of output `j`'s overlay's table, one of that output's blocks.
None of the function's blocks by name (`OwnHeld.off`), no other output's (`OutsHeld.apart`) and nothing
the callees or the kit read (`runFoot_off`, `OutsHeld.kitOff`) lies in it.

- `HeadB.changed`: so the merge's shared facts (`MergeEnv`, `AEnd`, `MergeOuts`, `ObjsHeld`) hold at the
  changed memory, output `j` holding its segment with the written deltas (`remapOver`);
- `delta_failA`: a failed count is `FailA`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem Cell)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut Over memCell inRange segmentCount)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off gpowBytes)

open ProverX64V3Clmul.Execute.ExecOnce (segRunImageRegions segRunRoRegions)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt vecHdr_unique)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs memBytes)

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

/-- **Two outputs' blocks are apart.** -/
theorem outs_apart {obl : Nat → List Region} {L : Nat} (h : Disjoint (outsBlocks obl L)) {i j : Nat}
    (hi : i < L) (hj : j < L) (hne : i ≠ j) {x y : Region} (hx : x ∈ obl i) (hy : y ∈ obl j) :
    Apart x.1 x.2 y.1 y.2 := by
  have h2 := List.pairwise_iff_getElem.mp (List.pairwise_flatMap.mp h.2).2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h2 i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_range] at this
    exact this x hx y hy
  · have := h2 j i (by simpa using hj) (by simpa using hi) hlt
    simp only [List.getElem_range] at this
    exact apart_swap (this y hy x hx)

/-- **The merge's checks hold the fifth one.** -/
theorem deltaOk_of_checks {w : WalkState GPow} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : MergeChecks w g p b last) :
    ∀ k ∈ g.2.1.overlayKeys, inRange (heldOf g last) k = false →
      ∀ o, g.2.1.overlay k = some o → o.init ≤ (memCell w.1 k).count := fun k hk hin o ho ↦ by
  have h1 := List.all_eq_true.mp h.2.2 k hk
  have hin' : inRange (if last then (0, 0) else g.2.1.next) k = false := hin
  rw [hin', Bool.false_or, ho] at h1
  exact Nat.ble_eq.mp h1

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {tb : Option GPowHdr}
  {σ : RtState}

section

variable {d d' : DataMem} {o ctrl : BitVec 64} {T : ProverAsm.Model.Segments.RawTable Over}
  {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat} {D : Nat → Over → Over}

/-- Outside the table's block memory is as before. -/
theorem DeltaF.same (F : DeltaF c p n j yp bl own d o ctrl T mm hd held)
    (hW : DeltaWr d d' ctrl T D)
    (hnw : T.mask ≠ 0 → NoWrap (ovBase ctrl T.mask) (ovLen T.mask)) {q : BitVec 64}
    (hq : T.mask ≠ 0 → ¬ InRange (ovBase ctrl T.mask) (ovLen T.mask) q) : d'.get? q = d.get? q := by
  by_cases h0 : T.mask = 0
  · refine hW.same q fun i hi hf ↦ ?_
    have e : i = 0 := by omega
    subst e
    exact absurd hf (F.empty0 h0)
  · exact hW.off_block (hnw h0) (hq h0)

/-- What the deltas write is output `j`'s table, a block of the function's. -/
theorem deltaW_wable (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) {q : BitVec 64}
    (hq : T.mask ≠ 0 ∧ InRange (ovBase ctrl T.mask) (ovLen T.mask) q) : Wable c (ab ++ (bl ++ own)) q :=
  .inr ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (F.blk hq.1))), hq.2⟩

/-- **`Sofar` at the changed memory**: the block is one the call writes itself. -/
theorem HeadB.sofar_changed [ObPin] (hH : HeadB c s t yp p n j es' bl own ab σ tb d)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held) (hW : DeltaWr d d' ctrl T D) :
    Sofar c σ (bl ++ own ++ ab) tb d' :=
  Sofar.congr (hH.sofar.write (fun _ ↦ deltaW_wable F)
    (fun _ hq ↦ F.same hW (hH.tab_noWrap F) fun h0 h ↦ hq ⟨h0, h⟩) hW.kept)
    fun b ↦ by simp only [List.mem_append]; tauto

/-- **The merge's shared facts at the changed memory** (`st'`'s), at directive `i0`. -/
theorem HeadB.changed [ObPin] (hL : Layout c) {i0 b : Nat} {st' : MachineState}
    (hH : HeadB c s t yp p n j es' bl own ab σ tb d) (h176 : WordAt d (c.R + 176#64) 8 o.toNat)
    (F : DeltaF c p n j yp bl own d o ctrl T mm hd held)
    (hW : DeltaWr d st'.data.dmem ctrl T D) (hAE : AEnd c p b ab d)
    (hb : Base c i0 σ (bl ++ own ++ ab) tb st') :
    MergeEnv c i0 s t yp p n bl own ab σ tb st' ∧ AEnd c p b ab st'.data.dmem ∧
      ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut)
        (ob : BitVec 64) (obl : Nat → List Region),
        MergeOuts c yp p n j own s' gs w g ob obl (g.1, remapOver g.2.1 D, g.2.2) st'.data.dmem ∧
        ObjsHeld c σ tb st'.data.dmem (w.1, { w.2.1 with steps := w.2.1.steps + g.1.steps }, w.2.2)
          (c.es0 ++ es') bl := by
  have hso := hH.sofar
  have hnwT := hH.tab_noWrap F
  obtain ⟨s', gs, w, g, ob, obl, hrs, hlen, hgj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104, h16,
    h240, h176'⟩ := hH.model
  obtain rfl : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hgj).1
  have hoj := hoth j g hgj
  dsimp only at hoj
  rw [ite_eq_right (Nat.lt_irrefl j)] at hoj
  obtain ⟨⟨x, hO, hx1, hx2, hx3⟩, hHp, -⟩ := hoj
  obtain ⟨hh, buf, hN, eob, ecap⟩ := hobl.held
  -- the table's block is output `j`'s
  have htb : T.mask ≠ 0 → (ovBase ctrl T.mask, ovLen T.mask) ∈ obl j := fun h0 ↦
    (heap_tabBlk hHp).2 ctrl T.mask F.tab.ctrlW (by
      have h := F.tab.maskW
      rw [BitVec.add_assoc] at h
      exact h) h0
  have p1 := List.pairwise_append.mp hH.disj.2
  have p2 := List.pairwise_append.mp p1.1
  have nwOwn : ∀ r ∈ own, NoWrap r.1 r.2 := fun r hr ↦
    hH.disj.1 r (List.mem_append_left _ (List.mem_append_right _ hr))
  -- what is apart from the block is as before
  have ap : ∀ r : Region, NoWrap r.1 r.2 →
      (T.mask ≠ 0 → Apart r.1 r.2 (ovBase ctrl T.mask) (ovLen T.mask)) →
      ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = d.get? q := fun r hn ha q hq ↦
    F.same hW hnwT fun h0 h' ↦ not_inRange_of_apart' hn (hnwT h0) (ha h0) hq h'
  have agBl : ∀ r ∈ bl, ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = d.get? q := fun r hr ↦
    ap r (hH.disj.1 r (List.mem_append_left _ (List.mem_append_left _ hr)))
      fun h0 ↦ p2.2.2 r hr _ (F.blk h0)
  have agAb : ∀ q, InRegions ab q → st'.data.dmem.get? q = d.get? q := fun q ⟨r, hr, hin⟩ ↦
    ap r (hH.disj.1 r (List.mem_append_right _ hr))
      (fun h0 ↦ apart_swap (p1.2.2 _ (List.mem_append_right _ (F.blk h0)) r hr)) q hin
  have agOwn : ∀ r ∈ own, (T.mask ≠ 0 → r ≠ (ovBase ctrl T.mask, ovLen T.mask)) →
      ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = d.get? q := fun r hr hne ↦
    ap r (nwOwn r hr) fun h0 ↦ pairwise_apart p2.2.1 hr (F.blk h0) (hne h0)
  have neNam : ∀ r ∈ hh.all yp.1.g buf, T.mask ≠ 0 → r ≠ (ovBase ctrl T.mask, ovLen T.mask) :=
    fun r hr h0 e ↦ hN.off _ ⟨j, hj, htb h0⟩ (e ▸ hr)
  have agNam : ∀ l : List Region, l ⊆ hh.all yp.1.g buf → ∀ q, InRegions l q →
      st'.data.dmem.get? q = d.get? q := fun l hl q ⟨r, hr, hin⟩ ↦
    agOwn r ((hN.mem r).mpr (.inl (hl hr))) (neNam r (hl hr)) q hin
  -- the frame, the caller's objects
  have fa : ∀ {u k : Nat}, u + k ≤ 2448 →
      AgreeAt d st'.data.dmem (c.R + BitVec.ofNat 64 u) k := fun {u k} hu ↦ by
    have h := (hH.delta_objs F hW (y := (c.R - 8#64, 2456)) (by simp)).sub (o := u + 8) (k := k)
      (by show u + 8 + k ≤ 2456; omega)
    rwa [frame_add c u] at h
  have fw : ∀ {u k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 u) k v → u + k ≤ 2448 →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 u) k v := fun hw hu ↦ WordAt.of_agree hw (fa hu)
  have agRa : AgreeAt d st'.data.dmem (c.ra + 40#64) 8 :=
    (hH.delta_objs F hW (y := (c.ra, SegRun.runBytes)) (by simp)).sub (o := 40)
      (show 40 + 8 ≤ 288 by decide)
  -- the callees' environments, the kit
  have agR : ∀ q, RunFoot c tb q → st'.data.dmem.get? q = d.get? q := fun q hq ↦
    F.same hW hnwT fun h0 h' ↦ runFoot_off hL hso hH.env.1
      (bs := [(ovBase ctrl T.mask, ovLen T.mask)]) (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact List.mem_append_right _ (List.mem_append_right _ (F.blk h0))) hq
      ⟨_, List.mem_singleton_self _, h'⟩
  have agRo : ∀ q, InRegions segRunRoRegions q → st'.data.dmem.get? q = d.get? q :=
    fun q ⟨r, hr, hin⟩ ↦ F.same hW hnwT fun h0 h' ↦
      (hso.ro_quiet (.inl ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩)).2.2.2
        (.inr ⟨_, List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (F.blk h0))), h'⟩)
  have agA : ∀ q, ArgsFoot q → st'.data.dmem.get? q = d.get? q := fun q hq ↦ by
    rcases hq with hq | ⟨a, ha, hq⟩
    · exact agRo q ⟨(addrOf emptyTableLabel, 32),
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
    · rw [argsConsts_len a ha] at hq
      exact agRo q ⟨(addrOf a.1, 16), List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨a, ha, rfl⟩)), hq⟩
  have agK : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = d.get? q := fun q hq ↦
    F.same hW hnwT fun h0 h' ↦ hobl.kitOff j hj q hq ⟨_, htb h0, h'⟩
  -- the outputs' block, named
  have hobN : (ob, outBytes * gs.length) ∈ hh.all yp.1.g buf := by
    rw [← eob, ← ecap]
    simp [Hdrs.all, Hdrs.vecs]
  have agOb : ∀ q, InRange ob (outBytes * gs.length) q → st'.data.dmem.get? q = d.get? q :=
    agOwn _ hob (neNam _ hobN)
  refine ⟨⟨hb, hH.pass, SiteIn.sub (hH.site.write hL hso (fun _ ↦ deltaW_wable F)
      (fun _ hq ↦ F.same hW hnwT fun h0 h ↦ hq ⟨h0, h⟩) hW.kept (fa (u := 64) (k := 8) (by decide)))
      (fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto), ?_,
    ⟨hH.env.1.agree (fun p hp ↦ hW.kept p (hH.env.1.mapped hp)) agR, hH.env.2.agree agA⟩, hH.fit, ?_,
    setup_of_frame (fun hw hon _ ↦ fw hw hon) hH.setup, ?_, hH.ownLive, hH.disj,
    hH.objs.1, fun i hi ↦ hW.kept _ (hH.objs.2.1 i hi), fun i hi ↦ hW.kept _ (hH.objs.2.2.1 i hi),
    fun i hi ↦ hW.kept _ (hH.objs.2.2.2 i hi)⟩,
    hAE.agree (fun i hi ↦ fa (u := 128) (k := 8) (by decide) i hi) agAb, ?_⟩
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frame (fun hw hon _ ↦ fw hw hon) h⟩
  · -- the prediction: its blocks are named
    obtain ⟨hc, hd', ha, hP, hA, hcs, hds, has, h480, h256, -⟩ := hH.pred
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
    have s1 : hc.block 8 ⊆ hh.all yp.1.g buf := fun r hr ↦ by
      rw [e1] at hr
      simp [Hdrs.all, Hdrs.vecs, hr]
    have s2 : hd'.block 8 ⊆ hh.all yp.1.g buf := fun r hr ↦ by
      rw [e2] at hr
      simp [Hdrs.all, Hdrs.vecs, hr]
    have s3 : ha.block 48 ⊆ hh.all yp.1.g buf := fun r hr ↦ by
      rw [e3] at hr
      simp [Hdrs.all, Hdrs.vecs, hr]
    exact ⟨hc, hd', ha, hP.agree (fa (by decide)) (fun i hi k hk ↦ agNam _ s1 _
        (vec_elem_in hP.cursors hi hk)) (fun i hi k hk ↦ agNam _ s2 _ (vec_elem_in hP.dcurs hi hk)),
      hA.agree (fa (by decide)) (fun i hi k hk ↦ agNam _ s3 _ (vec_elem_in hA.hdr hi hk)),
      hcs, hds, has, fw h480 (by decide), fw h256 (by decide)⟩
  · -- the bounds: their block is named
    obtain ⟨bp, w1, w2, w3, hbp, w4, w5⟩ := hH.bounds
    have ebp : bp = hh.bp := BitVec.eq_of_toNat_eq (w1.2.symm.trans hN.bounds.2)
    have hbN : (hh.bp, 8 * hh.nb) ∈ hh.all yp.1.g buf := by simp [Hdrs.all, Hdrs.vecs]
    have hbO : (hh.bp, 8 * hh.nb) ∈ own := (hN.mem _).mpr (.inl hbN)
    have hne : T.mask ≠ 0 →
        (bp, 8 * (segmentCount n c.threads + 1)) ≠ (ovBase ctrl T.mask, ovLen T.mask) := fun h0 e ↦ by
      have h1 := pairwise_apart p2.2.1 hbO (F.blk h0) (neNam _ hbN h0)
      have h2 : 0 < 8 * hh.nb := (hH.ownLive _ (List.mem_append_left _ hbO)).2
      rw [← e, ebp] at h1
      unfold Apart at h1
      dsimp only at h1
      omega
    exact ⟨bp, fw w1 (by decide), fw w2 (by decide), fun i hi ↦ WordAt.of_agree (w3 i hi) fun k hk ↦
      agOwn _ hbp hne _ (inRange_off (by omega)), hbp, fw w4 (by decide), fw w5 (by decide)⟩
  -- the outputs
  have hF := F.seg s' gs g hrs hgj
  have hdjJ : Disjoint (obl j) :=
    ⟨fun r hr ↦ nwOwn r (hobl.sub j hj hr),
      (List.pairwise_flatMap.mp hobl.apart.2).1 j (List.mem_range.2 hj)⟩
  have obOff : ∀ q, InRange ob (outBytes * gs.length) q → ¬ InRegions (obl j) q :=
    fun q hq ⟨r, hr, hin⟩ ↦ not_inRange_of_apart' (nwOwn _ hob) (nwOwn r (hobl.sub j hj hr))
      (pairwise_apart p2.2.1 hob (hobl.sub j hj hr) fun e ↦ hobl.fresh j hj r hr e.symm) hq hin
  have hHp' : SegWalk.Kit.HeapAt SegRun.walkConsts d (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) g.1 g.2.1 g.2.2 (obl j) := hHp
  have hHn : SegWalk.Kit.HeapAt SegRun.walkConsts st'.data.dmem (slot ob j) (slot ob j + 288#64)
      (slot ob j + 560#64) g.1 (remapOver g.2.1 D) g.2.2 (obl j) := by
    refine heapAt_delta hHp' (ctrl := ctrl) (t := T) (by
      rw [BitVec.add_assoc]
      exact hF.2.1) hW hdjJ fun q hq ↦ ?_
    rcases hq with hq | hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact obOff _ (slot_in hj (by unfold runBytes outBytes at *; omega))
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact obOff _ (slot_in hj (by unfold segBytes outBytes at *; omega))
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact obOff _ (slot_in hj (by unfold outBytes; omega))
    · exact hobl.kitOff j hj q (.inl hq)
  obtain ⟨x', hO', c1, c2, c3⟩ := outAt_delta hO hHn (hH.delta_out hL h176 F hW)
  have hfix : SegFixOk (remapOver g.2.1 D) := by
    obtain ⟨-, -, hrun⟩ := ProverAsm.Model.Segments.runSegs_get hrs
    obtain ⟨_, _, hwk, -⟩ := hrun j g hgj
    have h : SegFixOk g.2.1 := ProverAsm.Model.Segments.segWalk_fixOk hwk
    intro i hi
    obtain ⟨a1, a2, a3, a4⟩ := h i hi
    exact ⟨a1, a2, a3, by
      show ((g.2.1.overlay _).map _).isSome = true
      rw [Option.isSome_map]
      exact a4⟩
  refine ⟨s', gs, w, g, ob, obl, ⟨hrs, hlen, hgj, hmg,
    mergeMems_getD j gs 0 s' w s'.1 (Nat.le_of_lt hj) hmg, hfits, fun i g' hne hg' ↦ ?_,
    ⟨⟨x', hO', by rw [c1]; exact hx1, by rw [c2]; exact hx2,
      by rw [c3]; exact hx3 (Nat.le_refl j)⟩, hHn, heapAt_fixups hHn (fun r hr ↦
        (hso.apart.2.2 r (hH.ownLive r (List.mem_append_left _ (hobl.sub j hj hr))).1).2.2.2.2.2)
        hfix⟩, ⟨hob, ?_⟩,
    ⟨fw h24 (by decide), fw h104 (by decide), fw h16 (by decide), fw h240 (by decide),
      fw h176' (by decide)⟩⟩, ?_⟩
  · -- the other outputs
    have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg').1
    have hag : ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
        InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = d.get? q := fun q hq ↦ by
      rcases hq with hq | ⟨r, hr, hin⟩ | hq
      · exact agOb q hq
      · exact ap r (nwOwn r (hobl.sub i hi hr))
          (fun h0 ↦ outs_apart hobl.apart hi hj hne hr (htb h0)) q hin
      · exact agK q hq
    have ho := hoth i g' hg'
    dsimp only at ho ⊢
    obtain ⟨⟨y, hOi, hy⟩, hHi, fx, fp, cl, tt, cp, nch, addr, hFi, hin⟩ := ho
    exact ⟨⟨y, outAt_keep hi hHi hOi hag, hy⟩, heap_keep hi hHi hag, fx, fp, cl, tt, cp, nch, addr,
      fixups_keep hi hFi hin (fun q hq ↦ hag q
        (hq.elim .inl fun h ↦ .inr (.inl h))), hin⟩
  · -- the outputs held
    obtain ⟨hg, hgA, hgs, hgo⟩ := hobl.table
    obtain ⟨m, hm1, hm2⟩ := hobl.counts
    refine { hobl with
      table := ⟨hg, hgA.of_agree fun q hq ↦ ?_, hgs, hgo⟩
      cap := fw hobl.cap (by decide)
      held := ⟨hh, buf, hN.agree (fun r hr ↦ fa (heldW_le r hr)) agRa (agNam _ fun r hr ↦ by
        simp [Hdrs.all, hr]), eob, ecap⟩
      counts := ⟨m, hm1.of_agree agRa, fun i hi ↦ (hm2 i hi).of_agree fun k hk ↦ ?_⟩
      rows := fun i hi ↦ ?_
      links := fun h ↦ (hobl.links h).kept (linksKept_of
        ((hH.delta_objs F hW (y := (c.ma, memBytes)) (by simp)).sub (o := 696) (show 696 + 16 ≤ 768 by decide))) }
    · rcases hq with hq | ⟨r, hr, hin⟩
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
        exact fa (u := 1744) (k := gpowBytes) (by decide) i hi
      · exact agOwn r (hgs hr) (fun h0 e ↦ hgo j hj _ (htb h0) (e ▸ hr)) q hin
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agOb _ (slot_in hi (show 40 + k < 584 by omega))
    · by_cases hij : i = j
      · -- output `j`: its rows' blocks are apart from the table's
        rw [hij]
        obtain ⟨rs, h1, h2, h3⟩ := heap_rows hHp' hdjJ (ctrl := ctrl) (t := T) (by
          rw [BitVec.add_assoc]
          exact hF.2.1)
        exact (hobl.rows j hj).part h1 (fun k hk ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact agOb _ (slot_in hj (show 48 + k < 584 by omega)))
          (fun q ⟨r, hr, hin⟩ ↦ ap r (nwOwn r (hobl.sub j hj (h2.subset hr))) (h3 r hr) q hin) h2
      · exact (hobl.rows i hi).keep fun q hq ↦ hq.elim (fun hq ↦ agOb q (slot_sub hi hq))
          fun ⟨r, hr, hin⟩ ↦ ap r (nwOwn r (hobl.sub i hi hr))
            (fun h0 ↦ outs_apart hobl.apart hi hj hij hr (htb h0)) q hin
  · -- the caller's objects
    refine hobj.agree fun q hq ↦ ?_
    have obj : ∀ {y : Region}, y ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
        (c.ra, SegRun.runBytes), (c.la, 24)] ++ bl → InRange y.1 y.2 q →
        st'.data.dmem.get? q = d.get? q := fun hy hin ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact hH.delta_objs F hW hy i hi
    rcases hq with hq | hq | hq | ⟨r, hr, hin⟩ | hq | hq | ⟨cg, g1, g2, hin⟩
    · exact obj (y := (c.ma, memBytes)) (by simp) hq
    · exact obj (y := (c.ra, SegRun.runBytes)) (by simp) hq
    · exact obj (y := (c.la, 24)) (by simp) hq
    · exact agBl r hr q hin
    · exact agR q (.inl hq)
    · exact agR q (.inr (.inl hq))
    · -- the links' static empty group is off the live blocks
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, ⟨hEG, -⟩⟩ := hobj
      obtain ⟨a1, -, -, -, a5⟩ := hEG cg g1 g2
      exact ap (cg, 16) a1 (fun h0 ↦ a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (hH.ownLive _ (List.mem_append_left _ (F.blk h0))).1))) q hin

end

/-- **A count below the one the segment found is `FailA`**: the merge's fifth check fails, some deltas
written. -/
theorem delta_failA [ObPin] (hL : Layout c) {lines : Nat → BitVec 64 × Nat} {g : Nat → BitVec 64}
    {st : MachineState} {m1 : MachineData} {ctrl : BitVec 64}
    {T : ProverAsm.Model.Segments.RawTable Over} {mm : Mem GPow} {hd : MemHdrs} {held : Nat × Nat}
    {K : List Nat}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cFailA
      (DeltaAt c s t yp p n j es' bl own tb lines m1 ctrl T mm hd held K
        fun _ _ ↦ ¬ DeltaOk c p n j yp) g st c.rel) :
    ∃ (σ : RtState) (ab : List Region), FailA c s t yp p n j es' bl own ab σ tb st := by
  have hD := hA.p
  obtain ⟨-, -, -, h176, σ, ab, hH, hAE, -, -, hoff⟩ := id hD.start
  have hso := hH.sofar_changed hD.facts hD.wr
  obtain ⟨h1, h2, s', gs, w, gj, ob, obl, hO, hobj⟩ := hH.changed hL h176 hD.facts hD.wr hAE
    (base_of_at2 hA rfl hL hD.df hso)
  exact ⟨σ, ab, h1, hH.passE, fun b hb q hq ↦ (hoff b hb q hq).2.2, h2, s', gs, w, gj, _, ob, obl, hO,
    segMerge_eq_none fun hc ↦ hD.cut
      (deltaOk_of_model hO.segs hO.gj' hO.merged (deltaOk_of_checks hc)), (w.1, _), hobj⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
