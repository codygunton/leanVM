module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStepDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBDef

/-!
# A call on the `Mem` from `segments::run`'s merge (x86-64): the cut's facts across it

- `MergeOuts.agree`: the merge's outputs where memory agrees on the frame, the counts' length, the
  function's blocks and the kit's data;
- `MergeEnv.memBack`: `MergeEnv` after the call, the `Mem`'s blocks swapped;
- `memCall_eff`: the call's effect for the templates (`CallEff`), the `Mem`'s region and outer memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut segmentCount)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame runRoData)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (inLim_win)

@[expose] public section

/-- What a call on the `Mem` changes beside the `Mem`'s bytes: the runtime's memory, the callee's stack, the
`Mem`'s blocks, `TABLE`'s outer memory and unmapped bytes. -/
def MemRc [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (hm : MemHdrs) (x : Mem GPow)
    (m : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ scratch m (c.S + walkFrame) a ∨
    (InRegions (hm.blocks x) a ∨
      ∃ tb', TableMem tb' a ∧ Out c a ∧ ¬ MemQuiet c σ tb hm x m.dmem a) ∨ (m.dmem.get? a).isNone

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {σ σ' : RtState} {hm hm' : MemHdrs} {x x' : Mem GPow} {tb tb' : Option GPowHdr}
  {bl own ab rs rest : List Region} {d d1 d' : DataMem}

/-- **The merge's outputs where memory agrees** on the frame (`hf`), the counts' length (`hr`), the
function's own blocks (`ho`) and the kit's data (`hk`). -/
theorem MergeOuts.agree [ObPin] {s' w : WalkState GPow} {gs : List SegOut} {g gj : SegOut} {ob : BitVec 64}
    {obl : Nat → List Region} (h : MergeOuts c yp p n j own s' gs w g ob obl gj d)
    (hf : ∀ o k, o + k ≤ 2448 → AgreeAt d d' (c.R + BitVec.ofNat 64 o) k)
    (hr : AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q → d'.get? q = d.get? q)
    (hk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q)
    (hl : WalkMem.LinksKept c.ma d d') :
    MergeOuts c yp p n j own s' gs w g ob obl gj d' := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp h.gj').1
  have hag : ∀ i < gs.length, ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
      InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q := fun i hi q hq ↦ by
    rcases hq with hq | hq | hq
    · exact ho [(ob, outBytes * gs.length)] (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact h.blocks.1) q ⟨_, List.mem_singleton_self _, hq⟩
    · exact ho (obl i) (h.blocks.2.sub i hi) q hq
    · exact hk q hq
  have w8 : ∀ {o v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) 8 v → o + 8 ≤ 2448 →
      WordAt d' (c.R + BitVec.ofNat 64 o) 8 v := fun hw hon ↦ WordAt.of_agree hw (hf _ _ hon)
  refine { h with
    others := fun i g' hne hg' ↦ ?_
    out := ?_
    blocks := ⟨h.blocks.1, OutsPin.agree h.blocks.2 (hf 1744 gpowBytes (by decide)) (hf 192 8 (by decide))
      (fun r hr' ↦ hf r.1 r.2 (heldW_le r hr')) hr ho hl⟩
    words := ⟨w8 h.words.1 (by decide), w8 h.words.2.1 (by decide), w8 h.words.2.2.1 (by decide),
      w8 h.words.2.2.2.1 (by decide), w8 h.words.2.2.2.2 (by decide)⟩ }
  · have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg').1
    have h' := h.others i g' hne hg'
    dsimp only at h' ⊢
    obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h'
    exact ⟨⟨y, outAt_keep hi hH hO (hag i hi), hy⟩, heap_keep hi hH (hag i hi), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hi hF hin (fun q hq ↦ hag i hi q
        (hq.elim .inl fun h ↦ .inr (.inl h))), hin⟩
  · obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h.out
    exact ⟨⟨y, outAt_keep hj hH hO (hag j hj), hy⟩, heap_keep hj hH (hag j hj), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hj hF hin (fun q hq ↦ hag j hj q
        (hq.elim .inl fun h ↦ .inr (.inl h))), hin⟩

/-- **`MergeEnv` after a call on the `Mem`** (`MemBack`), its blocks swapped: the cut's memory `st`'s, the
call's `d1` the same off the callee's stack (`hs1`), its return's `st'`'s. The caller gives `Base` there. -/
theorem MergeEnv.memBack (hL : Layout c) (hK : KitImage c) {i i' : Nat} {st st' : MachineState}
    (hE : MergeEnv c i s t yp p n bl own ab σ tb st) (hbl : bl = hm.blocks x ++ rs)
    (hs1 : ∀ q, ¬ c.callStk q → d1.get? q = st.data.dmem.get? q)
    (hk1 : Kept st.data.dmem d1)
    (hso1 : Sofar c σ (hm.blocks x ++ (rs ++ (own ++ ab))) tb d1) (henv1 : RunEnv c σ tb d1)
    (hargs1 : ArgsEnv c σ d1) (hrs : ∀ b ∈ rs, b ∉ hm.blocks x)
    (hB : MemBack c σ σ' hm hm' x x' tb tb' (rs ++ (own ++ ab)) d1 st'.data.dmem)
    (hb : Base c i' σ' (hm'.blocks x' ++ rs ++ own ++ ab) tb' st') :
    MergeEnv c i' s t yp p n (hm'.blocks x' ++ rs) own ab σ' tb' st' ∧
      (∀ o k, o + k ≤ 2448 → AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k) ∧
      AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 ∧
      (∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q →
        st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  subst hbl
  have hq : ∀ q, MemQuiet c σ tb hm x d1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h ↦
    (hB.quiet q h).1.trans (hs1 q h.2.1)
  have hdA := (List.append_assoc (hm.blocks x ++ rs) own ab) ▸ hE.disj
  have hne : ∀ b ∈ own ++ ab, b ∉ hm.blocks x := fun b hb' hbx ↦ by
    have h1 := (List.pairwise_append.mp hdA.2).2.2 b (List.mem_append_left _ hbx) b hb'
    have h2 := (hE.ownLive b hb').2
    unfold Apart at h1
    omega
  have hneR : ∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks x := fun b hb' ↦
    (List.mem_append.mp hb').elim (hrs b) (hne b)
  -- the bytes the caller asks for
  have hf : ∀ o k, o + k ≤ 2448 →
      AgreeAt st.data.dmem st'.data.dmem (c.R + BitVec.ofNat 64 o) k := fun o k hok i hi ↦
    hq _ (quiet_frame hL hso1 henv1 (inRange_off (by omega)))
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hH5 := (List.pairwise_append.mp hap.2).1
  have hra : Apart c.ma memBytes c.ra SegRun.runBytes := by
    simp only [List.pairwise_cons] at hH5
    exact hH5.2.2.1 (c.ra, SegRun.runBytes) (by simp)
  have hr : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 := fun i hi ↦
    hq _ (quiet_obj hL hso1 (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) hra
      (inRange_off (show 40 + i < 288 by omega)))
  have ho : ∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun l hl q ⟨r, hr', hin⟩ ↦
    hq q (quiet_live hL hso1 (List.mem_append_right _ (hl hr')) (hne r (hl hr')) hin)
  refine ⟨?_, hf, hr, ho, fun q h ↦ hq q (quiet_ro hso1 (hK q h))⟩
  have fw : ∀ {u k v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 u) k v → u + k ≤ 2448 →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 u) k v := fun hw hu ↦ WordAt.of_agree hw (hf _ _ hu)
  have hoO : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun l hl ↦
    ho l fun _ h ↦ List.mem_append_left _ (hl h)
  have hso' := hb.sofar
  have hlv : ∀ b ∈ hm'.blocks x' ++ (rs ++ (own ++ ab)), b ∈ σ'.live := fun b hb' ↦
    hso'.live_of_lv (by simpa only [List.append_assoc] using hb')
  have hnw : ∀ b ∈ hm'.blocks x' ++ (rs ++ (own ++ ab)), NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb' ↦
    ⟨(hso'.apart.2.2 b (hlv b hb')).2.1, (hso'.apart.2.2 b (hlv b hb')).2.2.2.2.1⟩
  -- the blocks, apart
  have hd1 : Disjoint (hm'.blocks x' ++ (rs ++ (own ++ ab))) := by
    refine ⟨fun b hb' ↦ (hnw b hb').1, List.pairwise_append.mpr
      ⟨(List.pairwise_cons.mp hB.held.disj.2).2, ?_, fun a ha b hb' ↦ ?_⟩⟩
    · have h := hE.disj.2
      simp only [List.append_assoc] at h
      exact (List.pairwise_append.mp h).2.1
    · exact apart_of_inRange (hnw a (List.mem_append_left _ ha)).2
        (hnw b (List.mem_append_right _ hb')).2 fun q h1 h2 ↦
          hB.new a ha q (quiet_live hL hso1 hb' (hneR b hb') h2) h1
  have hobj : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, SegRun.runBytes), (c.la, 24)], ∀ b ∈ hm'.blocks x' ++ (rs ++ (own ++ ab)),
      Apart r.1 r.2 b.1 b.2 := fun r hr' b hb' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | hr'
    · exact apart_of_inRange (show 0 < 2456 by decide) (hnw b hb').2 fun q h1 h2 ↦
        (hso'.live_safe (hlv b hb') h2).2 (hso'.frame_stack h1)
    · exact hso'.objsLive r (by simpa [objRegions] using hr') b (hlv b hb')
  have hsite : SiteIn c σ' tb' (hm'.blocks x' ++ rs ++ own ++ ab) st'.data.dmem := by
    have hso := hE.base.sofar
    have h1 : SiteIn c σ tb (hm.blocks x ++ rs ++ own ++ ab) d1 :=
      hE.site.write hL hso (W := c.callStk) (fun _ h ↦ .inl (c.call_scratch h)) hs1 hk1 fun i hi ↦
        hs1 _ (hso.not_callStk (inRange_off (show 64 + i < 2448 by omega)))
    exact (hB.site henv1 (h1.sub fun b hb ↦ by simpa only [List.append_assoc] using hb)).sub fun b hb ↦ by
      simp only [List.mem_append] at hb ⊢
      tauto
  refine ⟨hb, hE.pass, hsite, ?_, ⟨RunEnv.memBack hso1 hK henv1 hB, ArgsEnv.memBack hso1 hargs1 hB⟩, hE.fit, ?_,
    setup_of_frame (fun hw hon _ ↦ fw hw hon) hE.setup,
    bounds_of_frame (fun hw hon _ ↦ fw hw hon) (fun bp hbp q hin ↦
      hoO [_] (fun r hr' ↦ by rw [List.mem_singleton.mp hr']; exact hbp) q
        ⟨_, List.mem_singleton_self _, hin⟩) hE.bounds,
    fun b hb' ↦ ⟨hB.live b (hE.ownLive b hb').1 (hne b hb'), (hE.ownLive b hb').2⟩,
    by simpa only [List.append_assoc] using hd1, ?_, fun i hi ↦ hso'.wrs_mapped ⟨(c.R - 8#64, 2456), by simp [wrs], inRange_off0 hi⟩,
    fun i hi ↦ hso'.wrs_mapped ⟨(c.ma, memBytes), by simp [wrs, memBytes], inRange_off0 hi⟩,
    fun i hi ↦ hso'.wrs_mapped ⟨(c.ra, SegRun.runBytes), by simp [wrs, SegRun.runBytes], inRange_off0 hi⟩⟩
  · obtain ⟨it, h⟩ := hE.slots
    exact ⟨it, slots_of_frame (fun hw hon _ ↦ fw hw hon) h⟩
  · obtain ⟨hc, hd', ha, hP, hA, hcs, hds, has, h480, h256⟩ := hE.pred
    exact ⟨hc, hd', ha, hP.agree (hf 328 _ (by decide))
        (fun i hi k hk ↦ hoO _ hcs _ (vec_elem_in hP.cursors hi hk))
        (fun i hi k hk ↦ hoO _ hds _ (vec_elem_in hP.dcurs hi hk)),
      hA.agree (hf 384 _ (by decide)) (fun i hi k hk ↦ hoO _ has _ (vec_elem_in hA.hdr hi hk)),
      hcs, hds, has, fw h480 (by decide), fw h256 (by decide)⟩
  · simp only [List.append_assoc]
    exact ⟨fun r hr' ↦ (List.mem_append.mp hr').elim (fun h ↦ hap.1 r (List.mem_append_left _ h))
        fun h ↦ (hnw r h).1,
      List.pairwise_append.mpr ⟨hH5, hd1.2, hobj⟩⟩

/-! ## The call's effect on the templates -/

/-- The base regions but the writable ones are quiet. -/
theorem quiet_base (hso : Sofar c σ (hm.blocks x ++ rest) tb d)
    (henv : RunEnv c σ tb d) {r : Nat} {b : BitVec 64} {k : Nat}
    (hr : (Top.baseRegions c)[r]? = some (b, k)) (hw : r ∉ wIdx) {i : Nat} (hi : i < k) :
    MemQuiet c σ tb hm x d (b + BitVec.ofNat 64 i) := by
  have hlt : r < 13 := (List.getElem?_eq_some_iff.mp hr).1
  have key : ∀ r < 13, r ∉ wIdx → r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨
      r = 12 := by decide
  -- a byte the call does not write itself is none of the `Mem`'s
  have offM : ∀ {q}, ¬ Wable c (hm.blocks x ++ rest) q → ¬ InRegions (memRegions c.ma hm x) q :=
    fun hn ⟨y, hy, hin⟩ ↦ hn (.inr ⟨y, by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_left _ (by simp [objRegions])
      · exact List.mem_append_right _ (List.mem_append_left _ hy), hin⟩)
  have stk : ∀ {q}, ¬ scratchRet c.m0 (c.S + segRunFrame) q → ¬ c.callStk q := fun hn h ↦
    hn (scratchRet_of_scratch (c.call_scratch h))
  have run : ∀ {a : BitVec 64}, (a, 16) ∈ ProverAsm.Statement.tableRegions runRoData → ∀ i < 16,
      MemQuiet c σ tb hm x d (a + BitVec.ofNat 64 i) := fun ha i hi ↦
    quiet_ro hso (.inl ⟨_, List.mem_append_left _ (List.mem_append_right _ ha), inRange_off0 hi⟩)
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ i < 8,
      MemQuiet c σ tb hm x d (gotAddr l + BitVec.ofNat 64 i) := fun {l} hl i hi ↦ by
    refine ⟨⟨(hso.got.1 l hl).2.2 i hi, (hso.got.1 l hl).1.1 i hi⟩,
      stk (hso.rtPre.2.2.2.2.2 l hl i hi), offM fun h ↦ (hso.wOk _ h).2.2.2.1 l hl i hi rfl, ?_⟩
    rintro (hq | ⟨g, e, y, hy, hq⟩)
    · exact henv.table.1.2.2.2.1 l hl i hi hq
    · exact hso.got.2.1 y (table_live henv.table.1 e hy) l hl i hi hq
  rcases key r hlt hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  · -- the plan's header
    by_cases h8 : i < 8
    · exact quiet_ro hso (.inr (.inr (inRange_off0 h8)))
    · obtain ⟨ph, hsh, -⟩ := henv.shared
      have hrd := (c.K.shared_hdr _ _ _ _ _ hsh).2 (i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at hrd
      exact quiet_ro hso (.inr (.inl hrd))
  · exact got (l := "malloc") (by decide) i hi
  · exact got (l := "free") (by decide) i hi
  · exact got (l := "calloc") (by decide) i hi
  · exact got (l := "bcmp") (by decide) i hi
  · exact run List.mem_cons_self i hi
  · exact run (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · -- `TOPOLOGY`
    have ht := c.E.topoReads σ (c.virt d) c.threads hso.pool i hi
    obtain ⟨h1, h2, h3⟩ := hso.reads _ ht
    exact ⟨⟨h1, h3⟩, stk h2, offM fun h ↦ (hso.wOk _ h).2.2.1 ht, hso.tabReads _ ht⟩

/-- **The call's effect for the templates**: from the machine `m` of a leaf of a walk whose regions are the
base's and quiet windows (`hwin`), the callee writes the `Mem`'s region and outer memory (`MemRc`). -/
theorem memCall_eff (hL : Layout c) (hK : KitImage c) {m m' : MachineData} {E : Env}
    (hEr : ∀ r < 13, E.regions[r]? = (Top.baseRegions c)[r]?)
    (hwin : ∀ (r : Nat) (b : BitVec 64) (k : Nat), 13 ≤ r → E.regions[r]? = some (b, k) → ∀ i < k,
      MemQuiet c σ tb hm x m.dmem (b + BitVec.ofNat 64 i))
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ i < k,
      (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) (hB : MemBack c σ σ' hm hm' x x' tb tb' rest m.dmem m'.dmem)
    (hrt : RtPostRel c.rt (c.S + walkFrame) σ σ' (fun q ↦ MemW c.ma hm x q ∨ False ∨ TableMem tb' q)
      (InRegions (hm.blocks x)) m m')
    {B : Cut2} {g' : Nat → BitVec 64} {pn : Nat} :
    CallEff E (Out c) c.m0 B g' pn [(3, 0, 768)] (MemRc c σ tb hm x m) m m' c.rel := by
  have henv' := RunEnv.memBack hso hK henv hB
  have hOut : ∀ a, InRegions (hm.blocks x) a ∨ TableMem tb' a → Out c a := fun a ha ⟨y, hy, hin⟩ ↦ by
    have hy' : y = (c.R - 8#64, 2456) ∨ y ∈ objRegions c := by
      simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      exact hy
    rcases ha with ⟨b, hb, hq⟩ | hq
    · have hbl := hso.live_of_lv (List.mem_append_left _ hb)
      rcases hy' with rfl | hy'
      · exact (hso.live_safe hbl hq).2 (hso.frame_stack hin)
      · exact not_inRange_both (hso.objsLive y hy' b hbl) (hL.objs_noWrap y hy')
          (hso.apart.2.2 b hbl).2.1 hin hq
    · rcases hy' with rfl | hy'
      · exact henv'.table_off hB.after hq (hso.frame_stack hin)
      · exact (hB.after.wOk a (.inr ⟨y, List.mem_append_left _ hy', hin⟩)).2.1 hq
  have hro : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → r ∉ wIdx →
      ∀ i < k, MemQuiet c σ tb hm x m.dmem (b + BitVec.ofNat 64 i) := fun r b k hr hw i hi ↦ by
    by_cases h13 : r < 13
    · exact quiet_base hso henv ((hEr r h13).symm.trans hr) hw hi
    · exact hwin r b k (by omega) hr i hi
  refine CallEff.of_rt_give hrt hso.keptRel (fun _ ↦ hso.own_rel) (fun _ ha ↦ .inl ha.2)
    (fun a ha ↦ .inl (hso.out_of_calleeScratch hL hrsp ha)) (fun a ha ↦ ?_)
    (fun a ha ↦ .inl (ha.elim (fun ha ↦ hOut a (.inl ha)) fun ⟨_, _, ha, _⟩ ↦ ha))
    (fun _ ha ↦ ⟨.inl ha, have ⟨b, hb, hin⟩ := ha; hso.lv_rel hL (List.mem_append_left _ hb) hin⟩) hmapped
    fun r b k hr i hi ha ↦ ?_
  · rcases ha with ⟨y, hy, hin⟩ | hf | ha
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine .inl (inLim_win (k := 3) (o := 0) (n := 768) ((hEr 3 (by decide)).trans rfl)
          (hL.noWrap (c.ma, 768) (by simp [Top.baseRegions])) (show 0 + 768 ≤ 768 by decide) ?_
          (by decide))
        rw [BitVec.add_zero]
        exact hin
      · exact .inr (.inl ⟨y, hy, hin⟩)
    · exact hf.elim
    · exact .inr (.inr ⟨tb', ha, hOut a (.inr ha), fun hq ↦ (hB.quiet a hq).2.2.1 ha⟩)
  · by_cases hw : r ∈ wIdx
    · refine not_out_of_wIdx hw ((hEr r (wIdx_lt r hw)).symm.trans hr) hi ?_
      rcases ha with ha | ha | ha | ⟨_, -, ha, -⟩
      · exact hso.out_of_own ha
      · exact hso.out_of_calleeScratch hL hrsp ha
      · exact hOut _ (.inl ha)
      · exact ha
    · have hs := hro r b k hr hw i hi
      rcases ha with ha | ha | ⟨y, hy, hq⟩ | ⟨_, -, -, ha⟩
      · exact hs.1.1 ha
      · exact hs.2.1 (c.callStk_of_scratch hrsp ha)
      · exact hs.2.2.1 ⟨y, List.mem_cons_of_mem _ hy, hq⟩
      · exact ha hs

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
