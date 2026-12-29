module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.WalkMem.Callees

/-!
# A call on the `Mem` from `segments::run`'s merge (x86-64)

The merge calls `Mem::grow` (`ensure`, an event on a cell not covered) and `Mem::link` on the objects'
`Mem`. Such a call swaps the `Mem`'s blocks for others and may build `TABLE`; the rest stays:

- `memCallPre`: the call's precondition (`MemCallPre`) from the cut's facts;
- `MemBack`: what a returned call leaves, `memBack` from its postcondition (`MemCallPost`): `Sofar` with the
  new blocks, the `Mem` held, and every byte that is neither the callee's stack, the `Mem`'s nor `TABLE`'s
  (`MemQuiet`) as before, in no new block;
- `RunEnv.memBack`, `ArgsEnv.memBack`: the callees' environment after it;
- `ObjsHeld.split`: the objects as the `Mem` and the rest, which the call keeps.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunImageRegions segRunRoRegions runRoData)

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Nums offTable_byte)

@[expose] public section

/-- **The workers' kit reads read-only bytes**: its data (`KS.ro`) and its shared reads (`KS.reads`) are
among the call's (`RoByte`), so no `TABLE` built since the entry holds one. Producer: the composition that
fixes `c.KS`, at the entry (`KS.ro` is `walkConsts`' regions, of the image; `KS.reads` the call's). -/
def KitImage [Host] (c : Ctx) : Prop := ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → RoByte c q

/-- **A byte a call on the `Mem` keeps**: data memory the runtime does not own, off the callee's stack, none
of the `Mem`'s or its blocks', none `TABLE`'s. -/
def MemQuiet [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (hm : MemHdrs) (x : Mem GPow)
    (d : DataMem) (p : BitVec 64) : Prop :=
  Good σ d p ∧ ¬ c.callStk p ∧ ¬ InRegions (memRegions c.ma hm x) p ∧ ¬ TableMem tb p

/-- **What a call on the `Mem` leaves**: the `Mem`'s blocks swapped for `hm'`'s, the function's others
(`rest`) kept, `TABLE` from `tb` to `tb'`, memory from `d` to `d'`. -/
structure MemBack [Host] (c : Ctx) (σ σ' : RtState) (hm hm' : MemHdrs) (x x' : Mem GPow)
    (tb tb' : Option GPowHdr) (rest : List Region) (d d' : DataMem) : Prop where
  after : Sofar c σ' (rest ++ hm'.blocks x') tb' d'
  held : MemHeld σ' d' c.ma hm' x' tb'
  site : RunEnv c σ tb d → SiteIn c σ tb (hm.blocks x ++ rest) d →
    SiteIn c σ' tb' (rest ++ hm'.blocks x') d'
  kept : KeptOff (fun p ↦ σ.own p ∨ InRegions (hm.blocks x) p) d d'
  quiet : ∀ p, MemQuiet c σ tb hm x d p → d'.get? p = d.get? p ∧ Good σ' d' p ∧ ¬ TableMem tb' p ∧
    ∀ b ∈ σ'.live, InRange b.1 b.2 p → b ∈ σ.live ∧ b ∉ hm.blocks x
  plan : ∀ i, 728 ≤ i → i < 736 →
    d'.get? (c.ma + BitVec.ofNat 64 i) = d.get? (c.ma + BitVec.ofNat 64 i)
  links : hm'.t.mask = 0 → hm.t.mask = 0 ∧ hm'.ctrl = hm.ctrl
  live : ∀ b ∈ σ.live, b ∉ hm.blocks x → b ∈ σ'.live
  new : ∀ b ∈ hm'.blocks x', ∀ p, MemQuiet c σ tb hm x d p → ¬ InRange b.1 b.2 p

end

public section

theorem tableNew_disj [Kraken.Labels] {σ : RtState} {d : DataMem} {tb tb' : Option GPowHdr}
    (hT : DlogTableAt σ d tb') : Disjoint (tableNew tb tb') := by
  rcases tb with _ | y <;> rcases tb' with _ | x
  · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
  · have hd := hT.2.2.2.2.2.2.2.2.1
    exact ⟨fun r hr ↦ hd.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hd.2).2⟩
  · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
  · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩

variable [Host] {c : Ctx} {σ σ' : RtState} {hm hm' : MemHdrs} {x x' : Mem GPow}
  {tb tb' : Option GPowHdr} {rest : List Region} {d d' : DataMem} {p : BitVec 64}

/-- **The links' table across a call on the `Mem`**: empty only if it was, at the same group. -/
theorem MemBack.linksKept (hB : MemBack c σ σ' hm hm' x x' tb tb' rest d d') (hM : MemHeld σ d c.ma hm x tb) : LinksKept c.ma d d' :=
    fun ctrl h1 h2 ↦ by
  obtain ⟨w1, w2⟩ := links_words hM.full
  obtain ⟨n1, n2⟩ := links_words hB.held.full
  obtain ⟨z, e⟩ := hB.links (n2.2.symm.trans h2.2)
  obtain rfl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (h1.2.symm.trans n1.2)).trans e
  rw [z] at w2
  exact ⟨w1, w2⟩

/-- The kit's read-only data (`walkConsts`) are of the image; only its shared reads are the composition's. -/
theorem KitImage.of_reads (h : ∀ q, c.KSreads q → RoByte c q) : KitImage c := by
  rintro q (⟨r, hr, hq⟩ | hq)
  · refine .inl ⟨r, ?_, hq⟩
    change r ∈ SegRun.walkConsts at hr
    unfold segRunImageRegions
    simp only [SegRun.walkConsts, List.mem_append, List.mem_cons, List.mem_map] at hr
    simp only [List.mem_append]
    rcases hr with (((hr | hr) | hr) | hr | hr) | hr
    · exact .inl (.inl (.inl (.inr (List.mem_append_left _ (List.mem_map.mpr hr)))))
    · exact .inl (.inl (.inl (.inr (List.mem_append_right _ (by simpa using hr)))))
    · exact .inr (.inr hr)
    · exact .inr (.inl (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_cons_self, hr.symm⟩))))
    · exact .inl (.inl (.inl (.inl (List.mem_append_right _ hr))))
    · exact .inl (.inl (.inr hr))
  · exact h q hq

/-! ## The call -/

/-- **A call on the `Mem` from the merge**: its precondition, at RSP `R - 8`. `hes`: the links' static empty
group is off the stack (`ObjsHeld`'s last conjunct). -/
theorem memCallPre (hL : Layout c) {m : MachineData} (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem)
    (henv : RunEnv c σ tb m.dmem) (hM : MemHeld σ m.dmem c.ma hm x tb)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
      (c.S + segRunFrame + 8)) (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) :
    MemCallPre c.rt (c.S + walkFrame) σ c.ma hm x tb m := by
  have hn : Nums c := Nums.of_stackOk hso.rtPre.1
  obtain ⟨hl, hf, hfa⟩ := henv.consts.1
  exact {
    rt := hso.rtPre_callee hrsp
    df := hdf
    align := by
      obtain ⟨-, hR8, -, h1, -⟩ := hso.toNats
      have h2 := segRunFrame_eq
      have h3 := hL.align
      rw [hrsp, hR8]
      omega
    held := hM
    consts := ⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, hn.constArea_callee hrsp (hl l hlm).2.2⟩,
      ⟨hf.1, ⟨hf.2.1.1, hn.constArea_callee hrsp hf.2.1.2⟩, hf.2.2⟩,
      hn.constArea_callee hrsp hfa⟩
    vtable := ⟨henv.consts.2.1, hn.constArea_callee hrsp henv.consts.2.2.1⟩
    constsOff := henv.consts.2.2.2
    tableOff := ⟨hn.apart_callee hrsp henv.table.2.1, fun g e b hb ↦
      hn.apart_callee hrsp (henv.table.2.2 g e b hb)⟩
    vtableTable := fun r hr ↦ henv.constsTable r (by
      rw [List.mem_singleton.mp hr]
      simp [constRegs])
    stack := fun r hr ↦ hn.apart_callee hrsp (by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hso.objsOff _ (by simp [objRegions])
      · exact hso.stackLive r (hM.live r hr).1)
    emptyStack := fun h ↦ hn.apart_callee hrsp (hes h) }

/-! ## What is quiet -/

/-- A read-only byte. -/
theorem quiet_ro (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hq : RoByte c p) :
    MemQuiet c σ tb hm x d p := by
  obtain ⟨h1, h2, h3, h4⟩ := hso.ro_quiet hq
  refine ⟨⟨h1, h2⟩, fun h ↦ h3 (scratchRet_of_scratch (c.call_scratch h)), fun ⟨r, hr, hin⟩ ↦
    h4 (.inr ⟨r, ?_, hin⟩), (hso.image p hq).2.1⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ (by simp [objRegions])
  · exact List.mem_append_right _ (List.mem_append_left _ hr)

/-- A byte the call writes itself, off the callee's stack and the `Mem`. -/
theorem quiet_wable (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hw : Wable c (hm.blocks x ++ rest) p)
    (hs : ¬ c.callStk p) (hm' : ¬ InRegions (memRegions c.ma hm x) p) : MemQuiet c σ tb hm x d p := by
  obtain ⟨h1, h2, -, -, h3⟩ := hso.wOk p hw
  exact ⟨⟨h1, h3⟩, hs, hm', h2⟩

/-- A byte of one of the other blocks. -/
theorem quiet_live (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) {b : Region}
    (hb : b ∈ rest) (hn : b ∉ hm.blocks x) (hin : InRange b.1 b.2 p) : MemQuiet c σ tb hm x d p := by
  have hbl := hso.live_of_lv (List.mem_append_right _ hb)
  have hnw := (hso.apart.2.2 b hbl).2.1
  refine quiet_wable hso (.inr ⟨b, List.mem_append_right _ (List.mem_append_right _ hb), hin⟩)
    (fun h ↦ (hso.live_safe hbl hin).2 (scratchRet_of_scratch (c.call_scratch h))) fun ⟨r, hr, h⟩ ↦ ?_
  rcases List.mem_cons.mp hr with rfl | hr
  · exact not_inRange_both (hso.objsLive (c.ma, memBytes) (by simp [objRegions]) b hbl)
      (hL.objs_noWrap _ (by simp [objRegions])) hnw h hin
  · have hrl := hso.live_of_lv (List.mem_append_left _ hr)
    exact not_inRange_both (apart_of_ne hso.apart.2.1 hrl hbl fun e ↦ hn (e ▸ hr))
      (hso.apart.2.2 r hrl).2.1 hnw h hin

/-- A byte of an object apart from the `Mem`. -/
theorem quiet_obj (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) {r : Region}
    (hr : r ∈ objRegions c) (hap : Apart c.ma memBytes r.1 r.2) (hin : InRange r.1 r.2 p) :
    MemQuiet c σ tb hm x d p := by
  have hnw := hL.objs_noWrap r hr
  refine quiet_wable hso (.inr ⟨r, List.mem_append_left _ hr, hin⟩)
    (fun h ↦ (hso.obj_safe hL hr hin).2 (scratchRet_of_scratch (c.call_scratch h))) fun ⟨b, hb, h⟩ ↦ ?_
  rcases List.mem_cons.mp hb with rfl | hb
  · exact not_inRange_both hap (hL.objs_noWrap (c.ma, memBytes) (by simp [objRegions])) hnw h hin
  · have hbl := hso.live_of_lv (List.mem_append_left _ hb)
    exact not_inRange_both (hso.objsLive r hr b hbl) hnw (hso.apart.2.2 b hbl).2.1 hin h

/-- A byte of the frame. -/
theorem quiet_frame (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d)
    (henv : RunEnv c σ tb d) (hin : InRange c.R 2448 p) : MemQuiet c σ tb hm x d p := by
  have hs := hso.frame_stack (hso.frame_hi hin)
  refine ⟨⟨hso.rtPre.2.2.2.1 p hs, hso.stack_mapped hs⟩, hso.not_callStk hin, fun ⟨b, hb, h⟩ ↦ ?_,
    fun h ↦ henv.table_off hso h hs⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · exact not_inRange_both (hso.objsOff (c.ma, memBytes) (by simp [objRegions]))
      (hL.objs_noWrap _ (by simp [objRegions])) hso.stack_noWrap h hs
  · have hbl := hso.live_of_lv (List.mem_append_left _ hb)
    exact not_inRange_both (hso.stackLive b hbl) (hso.apart.2.2 b hbl).2.1 hso.stack_noWrap h hs

/-! ## The call's return -/

/-- **What a run on the `Mem` leaves**, from a call's postcondition with `n` bytes of stack, part of the
body's (`hs`, `hs'`), a quiet byte of which the run keeps (`hq`). `htb0`: `TABLE` at the entry
(`SegRunPre.table`). -/
theorem memBack_of (hL : Layout c) {m m' : MachineData} {n : Nat}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem)
    (hs : ∀ p, scratchRet m n p → scratchRet c.m0 (c.S + segRunFrame) p)
    (hs' : ∀ p, scratch m n p → scratch c.m0 (c.S + segRunFrame) p)
    (hqs : ∀ p, MemQuiet c σ tb hm x m.dmem p → scratch m n p → m'.dmem.get? p = m.dmem.get? p)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (hP : MemCallPost c.rt n σ c.ma hm x tb x' (fun _ ↦ False) [] (fun _ _ ↦ True) m m')
    (hh : HoleKept m m') :
    m'.df = false ∧ ∃ σ' hm' tb', MemBack c σ σ' hm hm' x x' tb tb' rest m.dmem m'.dmem ∧
      RtPostRel c.rt n σ σ' (fun p ↦ MemW c.ma hm x p ∨ False ∨ TableMem tb' p) (InRegions (hm.blocks x)) m m' := by
  obtain ⟨hdf, σ', hm', tb', hrt, hkept, hown, hheld, hts, hE, hls, hnew, htn, -⟩ := hP
  simp only [List.append_nil] at hls hnew
  have hnewAll : ∀ b ∈ hm'.blocks x' ++ tableNew tb tb', b ∈ hm.blocks x ∨
      Handed n σ σ' (InRegions (hm.blocks x)) m m' b.1 b.2 := fun b hb ↦
    (List.mem_append.mp hb).elim (hnew b) fun h ↦ .inr (htn b h).1
  have hd2 := tableNew_disj (tb := tb) hheld.table
  have hdisj : Disjoint (hm'.blocks x' ++ tableNew tb tb') :=
    ⟨fun r hr ↦ (List.mem_append.mp hr).elim
        (fun hr ↦ hheld.disj.1 r (List.mem_cons_of_mem _ hr)) (hd2.1 r),
      List.pairwise_append.mpr ⟨(List.pairwise_cons.mp hheld.disj.2).2, hd2.2, fun a ha b hb ↦ by
        obtain ⟨g, hg, hbg⟩ := of_mem_tableNew hb
        exact (hheld.offTable a (List.mem_cons_of_mem _ ha)).2 g hg b hbg⟩⟩
  have hGw : ∀ p, MemW c.ma hm x p ∨ False ∨ TableMem tb' p → Wable c (hm.blocks x ++ rest) p ∨ TableMem tb' p := fun p hp ↦ by
      rcases hp with ⟨r, hr, hin⟩ | hf | ht
      · refine .inl (.inr ⟨r, ?_, hin⟩)
        rcases List.mem_cons.mp hr with rfl | hr
        · exact List.mem_append_left _ (by simp [objRegions])
        · exact List.mem_append_right _ (List.mem_append_left _ hr)
      · exact hf.elim
      · exact .inr ht
  have hsof : Sofar c σ' (rest ++ hm'.blocks x') tb' m'.dmem :=
    hso.swapT hL rfl (S' := n) hs hs' hGw
      htb0 hrest hts hheld.table hso.tabReads hrt hown hh hdisj hnewAll hls
  have hnoAll : ∀ p, MemQuiet c σ tb hm x m.dmem p →
      ∀ b ∈ hm'.blocks x' ++ tableNew tb tb', ¬ InRange b.1 b.2 p := by
    rintro p ⟨⟨h1, h2⟩, -, h4, -⟩ b hb hin
    have hnb : ¬ InRegions (hm.blocks x) p := fun ⟨r, hr, hin⟩ ↦
      h4 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    rcases hnewAll b hb with h | h
    · exact hnb ⟨b, h, hin⟩
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      rcases (h.2.2 i hi).1 with h | h | h
      · exact h1 h
      · exact isSome_isNone h2 h
      · exact hnb h
  have hqq : ∀ p, MemQuiet c σ tb hm x m.dmem p → m'.dmem.get? p = m.dmem.get? p ∧ Good σ' m'.dmem p ∧
      ¬ TableMem tb' p ∧ ∀ b ∈ σ'.live, InRange b.1 b.2 p → b ∈ σ.live ∧ b ∉ hm.blocks x := by
    intro p hq
    have hno := hnoAll p hq
    have hqs := hqs p hq
    obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := hq
    have hnb : ¬ InRegions (hm.blocks x) p := fun ⟨r, hr, hin⟩ ↦ h4 ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    have ht : ¬ TableMem tb' p := by
      rintro (h | ⟨g, e, y, hy, hin⟩)
      · exact h5 (.inl h)
      by_cases hs : tb.isSome
      · exact h5 (.inr ⟨g, (hts hs).symm.trans e, y, hy, hin⟩)
      · exact hno y (List.mem_append_right _ (by
          rw [Option.not_isSome_iff_eq_none.mp hs, e]
          exact hy)) hin
    refine ⟨Classical.byCases hqs fun hsc ↦ hrt.2.2.2.1 p fun hR ↦ ?_, ⟨fun ho ↦ ?_, hrt.1.2 p (fun h ↦ h.elim h1 hnb) h2⟩, ht, fun b hb hin ↦
      ((hls b).1 hb).elim id fun h ↦ absurd hin (hno b h)⟩
    · rcases hR with hR | hR | (hR | hR | hR) | hR
      · exact h1 hR
      · exact hsc hR
      · exact h4 hR
      · exact hR
      · exact ht hR
      · exact isSome_isNone h2 hR
    · rcases hown p ho with h | h | h
      · exact h1 h
      · exact isSome_isNone h2 h
      · exact hnb h
  refine ⟨hdf, σ', hm', tb', ⟨hsof, hheld, ?_, hrt.1.2, hqq, fun i h1 h2 ↦ hkept i (.inl ⟨h1, h2⟩), hE,
    fun b hb hn ↦ (hls b).2 (.inl ⟨hb, hn⟩), fun b hb p hp ↦
      hnoAll p hp b (List.mem_append_left _ hb)⟩, hrt⟩
  -- the pool: `IN_TASK`'s address, in the frame, is quiet
  exact fun henv hs ↦ hs.swapT hL hso hsof hs' hGw hts hrt hown hnewAll hls
    fun i hi ↦ (hqq _ (quiet_frame hL hso henv (inRange_off (show 64 + i < 2448 by omega)))).1

/-- **What the call leaves**, from its postcondition. -/
theorem memBack (hL : Layout c) {m m' : MachineData}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (fun _ ↦ False) [] (fun _ _ ↦ True) m m')
    (hh : HoleKept m m') :
    m'.df = false ∧ ∃ σ' hm' tb', MemBack c σ σ' hm hm' x x' tb tb' rest m.dmem m'.dmem ∧
      RtPostRel c.rt (c.S + walkFrame) σ σ' (fun p ↦ MemW c.ma hm x p ∨ False ∨ TableMem tb' p)
        (InRegions (hm.blocks x)) m m' := by
  have hstk : ∀ p, scratchRet m (c.S + walkFrame) p → c.callStk p := fun _ h ↦
    c.callStk_of_scratchRet hrsp h
  exact memBack_of hL hso (fun p h ↦ scratchRet_of_scratch (c.call_scratch (hstk p h)))
    (fun p h ↦ c.call_scratch (hstk p (scratchRet_of_scratch h)))
    (fun p h hs ↦ absurd (hstk p (scratchRet_of_scratch hs)) h.2.1) htb0 hrest hP hh

/-! ## The callees' environment -/

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.RunEnv.memBack {rest' : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hK : KitImage c) (h : RunEnv c σ tb d)
    (hB : MemBack c σ σ' hm hm' x x' tb tb' rest' d d') : RunEnv c σ' tb' d' := by
  have q : ∀ {q}, RoByte c q → d'.get? q = d.get? q ∧ Good σ' d' q ∧ ¬ TableMem tb' q ∧
      ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live ∧ b ∉ hm.blocks x := fun hq ↦
    hB.quiet _ (quiet_ro hso hq)
  have iRo : ∀ {r}, r ∈ roData → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hr)))
  have iCo : ∀ {r}, r ∈ constRegs → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hr)))
  have iEr : ∀ {r}, r ∈ errConstRegions → r ∈ segRunImageRegions := fun hr ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  have iRu : ∀ {r}, r ∈ ProverAsm.Statement.tableRegions runRoData → r ∈ segRunImageRegions :=
    fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have img : ∀ {r : Region} {q}, r ∈ segRunImageRegions → InRange r.1 r.2 q → RoByte c q :=
    fun hr hin ↦ .inl ⟨_, hr, hin⟩
  have carea : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ segRunImageRegions →
      ConstArea σ (c.virt d) (c.S + segRunFrame) a n →
      ConstArea σ' (c.virt d') (c.S + segRunFrame) a n := fun hr hA ↦
    ⟨hA.1, hA.2.1, fun _ hi ↦ (q (img hr (inRange_off0 hi))).2.1.1⟩
  have off : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ segRunImageRegions) → (∀ r ∈ rs, 0 < r.2) →
      OffTable tb rs → OffTable tb' rs := fun hrs hpos ho r hr ↦
    ⟨(ho r hr).1, fun g e b hb ↦ apart_of_inRange (hpos r hr)
      (hB.after.apart.2.2 b (table_live hB.held.table e hb)).2.2.2.2.1 fun _ h1 h2 ↦
        (q (img (hrs r hr) h1)).2.2.1 (.inr ⟨g, e, b, hb, h2⟩)⟩
  have iE : (ProverX64V3Clmul.Hints.errnoSlot, 8) ∈ segRunImageRegions :=
    iCo (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have cb : ∀ q', ConstByte q' → d'.get? q' = d.get? q' := fun q' hq ↦ by
    rcases hq with ⟨l, hl, hin⟩ | hin | hin
    · exact (q (img (r := (addrOf l, 16))
        (iCo (List.mem_append_left _ (List.mem_map_of_mem hl))) hin)).1
    · exact (q (img (r := (addrOf Field.Inv.frobLabel, 6144))
        (iCo (List.mem_append_right _ List.mem_cons_self)) hin)).1
    · exact (q (img (r := (ProverX64V3Clmul.Hints.errnoSlot, 8)) iE hin)).1
  have iV : (addrOf vtableLabel + 32#64, 8) ∈ segRunImageRegions :=
    iCo (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hl, hf, -⟩ := hintsConsts_agree h.consts.1 cb
  obtain ⟨ph, hsh, hw⟩ := h.shared
  refine ⟨⟨ph, c.K.shared_frame _ _ _ _ _ _ hsh fun q' hq ↦ (q (.inr (.inl hq))).1,
      WordAt.of_agree hw fun i hi ↦ ?_⟩,
    fun q' hq ↦ ⟨(q (.inr (.inl hq))).2.1.2, (q (.inr (.inl hq))).2.1.1, (h.readsOk q' hq).2.2.1,
      (q (.inr (.inl hq))).2.2.1⟩,
    fun k hpl ↦ jtAt_of_agree (h.jt k hpl) fun _ ⟨r, hr, hin⟩ ↦ (q (img (iRo hr) hin)).1,
    walkConsts_of_agree h.wconsts fun _ ⟨r, hr, hin⟩ ↦ (q (img (iRo hr) hin)).1,
    off (fun _ ↦ iRo) roData_pos h.roTable, off (fun _ ↦ iCo) constRegs_pos h.constsTable,
    fun r hr ↦ ⟨fun i hi ↦ (q (img (iRo hr) (inRange_off0 hi))).2.1.2, (h.ro r hr).2.1, (h.ro r hr).2.2.1,
      fun i hi ↦ (q (img (iRo hr) (inRange_off0 hi))).2.1.1⟩,
    ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, carea
        (iCo (List.mem_append_left _ (List.mem_map_of_mem hlm))) (h.consts.1.1 l hlm).2.2⟩, ⟨hf.1, ⟨hf.2.1.1, carea iE hf.2.1.2⟩, hf.2.2⟩,
        carea (iCo (List.mem_append_right _ List.mem_cons_self)) h.consts.1.2.2⟩,
      ⟨WordAt.of_agree h.consts.2.1.1 fun i hi ↦ (q (img iV (inRange_off0 hi))).1, h.consts.2.1.2⟩,
      carea iV h.consts.2.2.1, h.consts.2.2.2⟩,
    ⟨hB.held.table, h.table.2.1, fun g e b hb ↦
      hB.after.stackLive b (table_live hB.held.table e hb)⟩,
    ⟨⟨errBytesAt_of_agree h.errConsts.1.1 fun _ ⟨r, hr, hin⟩ ↦ (q (img (iEr hr) hin)).1,
      fun r hr ↦ carea (iEr hr) (h.errConsts.1.2 r hr)⟩,
      off (fun _ ↦ iEr) errConstRegions_pos h.errConsts.2⟩,
    fun r hr ↦ ?_, fun q' hq ↦ ⟨(q (hK q' hq)).2.1.2, (q (hK q' hq)).2.1.1, (h.kitSafe q' hq).2.2⟩⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hB.plan (728 + i) (by omega) (by omega)
  · obtain ⟨ha, hb, hal⟩ := h.runRo r hr
    have hm : (addrOf r.1, r.2.length) ∈ segRunImageRegions := iRu (List.mem_map.mpr ⟨r, hr, rfl⟩)
    exact ⟨⟨fun i hi ↦
        (q (img hm (inRange_off0 (by rw [runRoData_len r hr]; exact hi)))).2.1.2, ha.2.1, ha.2.2.1, fun i hi ↦
        (q (img hm (inRange_off0 (by rw [runRoData_len r hr]; exact hi)))).2.1.1⟩,
      BytesAt.of_agree hb fun i hi ↦ (q (img hm (inRange_off0 hi))).1, hal⟩

theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.ArgsEnv.memBack {rest' : List Region}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (h : ArgsEnv c σ d)
    (hB : MemBack c σ σ' hm hm' x x' tb tb' rest' d d') : ArgsEnv c σ' d' := by
  have q : ∀ {r : Region} {q}, r ∈ segRunRoRegions → InRange r.1 r.2 q →
      d'.get? q = d.get? q ∧ ¬ σ'.own q ∧ (d'.get? q).isSome := fun hr hin ↦
    have h' := hB.quiet _ (quiet_ro hso (.inl ⟨_, List.mem_append_right _
      (List.mem_append_left _ hr), hin⟩))
    ⟨h'.1, h'.2.1⟩
  have iT : (addrOf emptyTableLabel, 32) ∈ segRunRoRegions :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have iA : ∀ {a}, a ∈ argsConsts → (addrOf a.1, 16) ∈ segRunRoRegions := fun ha ↦
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))
  refine ⟨⟨fun i hi ↦ (q iT (inRange_off0 hi)).2.2, h.table.2.1, h.table.2.2.1, fun i hi ↦
      (q iT (inRange_off0 hi)).2.1⟩,
    ⟨WordAt.of_agree h.tableWords.1 fun i hi ↦ (q iT (inRange_off0 (show i < 32 by omega))).1,
      fun i hi ↦ WordAt.of_agree (h.tableWords.2 i hi) fun k hk ↦
        (q iT (inRange_off (show 8 * (i + 1) + k < 32 by omega))).1⟩,
    fun a ha ↦ ?_, h.groupPool⟩
  obtain ⟨hA, hb, hal⟩ := h.consts a ha
  exact ⟨⟨fun i hi ↦ (q (iA ha) (inRange_off0 hi)).2.2, hA.2.1, hA.2.2.1, fun i hi ↦
      (q (iA ha) (inRange_off0 hi)).2.1⟩,
    BytesAt.of_agree hb fun i hi ↦
      (q (iA ha) (inRange_off0 (by rw [← argsConsts_len a ha]; exact hi))).1, hal⟩

/-! ## The objects -/

/-- **The objects are the `Mem` and the rest**: the `Mem` in the headers `hm`, the other objects' blocks
`rs`; a call that leaves the `Mem` at `m'` (`MemBack`) keeps the rest. `hap`: the `Run`'s and the steps' `Vec`'s
bytes apart from the `Mem`'s. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.ObjsHeld.split (hL : Layout c)
    {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
    (hra : Apart c.ma memBytes c.ra SegRun.runBytes) (hla : Apart c.ma memBytes c.la 24)
    (hdj : Disjoint bl) (ho : ObjsHeld c σ tb d w es bl) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless w.1) ++ rs ∧
      (∀ b ∈ rs, b ∉ hm.blocks (gless w.1)) ∧ MemHeld σ d c.ma hm (gless w.1) tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame))
        (c.S + segRunFrame + 8)) ∧
      ∀ {ex ex' : List Region} {σ' : RtState} {hm' : MemHdrs} {m' : Mem GPow} {tb' : Option GPowHdr}
        {d' : DataMem}, Sofar c σ (hm.blocks (gless w.1) ++ (rs ++ ex)) tb d →
        MemBack c σ σ' hm hm' (gless w.1) (gless m') tb tb' (rs ++ ex') d d' →
        ObjsHeld c σ' tb' d' (m', w.2) es (hm'.blocks (gless m') ++ rs) := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbl, ⟨hEG, hAl⟩⟩ := ho
  have hbl' : bl = hm.blocks (gless w.1) ++ (hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
      hk.block lanesBytes) := by rw [hbl]; simp only [List.append_assoc]
  have hdj' := hbl' ▸ hdj
  have hne : ∀ b ∈ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes,
      b ∉ hm.blocks (gless w.1) := fun b hb hb' ↦ by
    have h1 := (List.pairwise_append.mp hdj'.2).2.2 b hb' b hb
    have h2 := hM.pos b hb'
    unfold Apart at h1
    omega
  obtain ⟨w1, w2⟩ := links_words hM.full
  refine ⟨hm, _, hbl', hne, hM, fun h0 ↦ ?_, ?_⟩
  · rw [h0] at w2
    exact (hEG hm.ctrl w1 w2).2.2.2.2 _ (List.mem_append_left _ List.mem_cons_self)
  intro ex ex' σ' hm' m' tb' d' hso hB
  have hblk : ∀ L : List Region, (∀ r ∈ L, r ∈ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
      hk.block lanesBytes) → ∀ p, InRegions L p → d'.get? p = d.get? p := fun L hLs p ⟨r, hr, hin⟩ ↦
    (hB.quiet p (quiet_live hL hso (List.mem_append_left _ (hLs r hr)) (hne r (hLs r hr)) hin)).1
  have oRa : ∀ p, InRange c.ra SegRun.runBytes p → d'.get? p = d.get? p := fun p hp ↦
    (hB.quiet p (quiet_obj hL hso (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) hra hp)).1
  have oLa : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    (hB.quiet p (quiet_obj hL hso (r := (c.la, 24)) (by simp [objRegions]) hla hp)).1
  have oK : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    (hB.quiet p (quiet_ro hso (.inr (.inl hp)))).1
  have hra' : ∀ o i, o + i < 288 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦ oRa _ (inRange_off h)
  refine ⟨hm', hs, ent, hc, pcs, rh, hk, hB.held, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp only [List.append_assoc], ⟨?_, hAl⟩⟩
  · -- the `Run`
    refine hR.agree (SegWalk.AgreeAt.of_inRange oRa) (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
    · exact hblk (hs.block 40) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj)
    · exact hblk (hc.block 4) (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨c.K.entries_frame d d' _ _ (hE i hi).1 oK,
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hblk (hs.block 40)
        (fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · exact WordAt.of_agree h240 fun i hi ↦ hra' 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra' 48 i (by omega)) fun j hj i hi k hk' ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hblk ((rh[j]'hj).outer.block 24) (fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk')
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · exact SegWalk.VecHdrAt.agree hV (SegWalk.AgreeAt.of_inRange oLa)
  · -- the steps
    refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra' 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact oLa p hp
    · exact hblk _ (fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) p hp
  · -- the links' static empty group: empty only if it was, at the same address
    intro ctrl h1 h2
    obtain ⟨n1, n2⟩ := links_words hB.held.full
    obtain ⟨z, e⟩ := hB.links (n2.2.symm.trans h2.2)
    obtain rfl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (h1.2.symm.trans n1.2)).trans e
    rw [z] at w2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG hm.ctrl w1 w2
    have hq : ∀ p, InRange hm.ctrl 16 p → MemQuiet c σ tb hm (gless w.1) d p := fun p hp ↦ by
      refine ⟨⟨a3 p ⟨_, List.mem_singleton_self _, hp⟩, ?_⟩, fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_,
        offTable_byte hM.table hso.apart (hM.empty.2 z) (List.mem_singleton_self _) a1 hp⟩
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
        rw [a2 i (by simpa using hi)]
        rfl
      · exact not_inRange_both (a5 _ (List.mem_append_left _ List.mem_cons_self)) a1
          hso.stack_noWrap hp (scratchRet_of_scratch (c.call_scratch h))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact not_inRange_both (a5 (c.ma, memBytes) (List.mem_append_right _ (by simp [objRegions])))
            a1 (hL.objs_noWrap _ (by simp [objRegions])) hp h
        · have hrl := (hM.live r hr).1
          exact not_inRange_both (a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ hrl))) a1
            (hso.apart.2.2 r hrl).2.1 hp h
    refine ⟨a1, fun i hi ↦ ?_, fun p ⟨r, hr, hin⟩ ↦ ?_, a4, fun r hr ↦ ?_⟩
    · rw [(hB.quiet _ (hq _ (inRange_off0 (by simpa using hi)))).1]
      exact a2 i hi
    · rw [List.mem_singleton] at hr
      subst hr
      exact (hB.quiet p (hq p hin)).2.1.1
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · by_cases hl : r ∈ σ.live
          · exact a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ hl))
          · exact apart_of_inRange (by decide) (hB.after.apart.2.2 r hr).2.2.2.2.1 fun p h1 h2 ↦
              hl ((hB.quiet p (hq p h1)).2.2.2 r hr h2).1
      · exact a5 r (List.mem_append_right _ hr)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
