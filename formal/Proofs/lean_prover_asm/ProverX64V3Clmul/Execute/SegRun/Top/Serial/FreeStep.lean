module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A1
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Runtime.X64.CallRule

/-!
# `segments::run`'s serial part (x86-64): a `free` of one of the function's own blocks

`SegRunPre.frees`: the precondition stays when blocks of the function's own, none the objects', are given back. `sc_free0`: `free` of one of the
call's blocks between two templates without windows, `Sofar` after it (`AfterFree0`); it asks nothing of the objects. `sc_free`: with the
precondition and the pool's state too (`AfterFree`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions LiveSwap)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq Frame.mono Frame.of_postRel apart_of_pairwise)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim Leaf leaf_of leaf_rsp)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre pre_of rhAligned_of reads_static0)

@[expose] public section

/-- **After `free` of the block `b`** of the call's blocks `lv`, `lv'` those left, called from the memory `d1` that a leaf of the walk left (`lim0`
its writes in the frame): the callee's frame, `Sofar`, the live blocks. -/
def AfterFree0 [Host] (c : Ctx) (it : BitVec 64) (σ : RtState) (lv lv' : List Region) (tb : Option GPowHdr) (b : Region)
    (lim0 : List (Nat × Nat × Nat)) (d : DataMem) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  BaseG c it g ∧ m.df = false ∧ ∃ (d1 : DataMem) (σ' : RtState), Leaf c σ lv tb lim0 d d1 ∧
    Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d1) (c.virt m.dmem) ∧ Sofar c σ' lv' tb m.dmem ∧ LiveSwap σ σ' [b] []

/-- **After `free` of the block `b`** of the function's own, `own'` those left: `AfterFree0`, with the precondition at `x` and the pool's state. -/
def AfterFree [Host] (c : Ctx) (it : BitVec 64) (σ : RtState) (x : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (bl own own' : List Region) (tb : Option GPowHdr) (b : Region) (lim0 : List (Nat × Nat × Nat)) (d : DataMem) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  BaseG c it g ∧ m.df = false ∧ ∃ (d1 : DataMem) (σ' : RtState), Leaf c σ (bl ++ own) tb lim0 d d1 ∧
    Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt d1) (c.virt m.dmem) ∧ Sofar c σ' (bl ++ own') tb m.dmem ∧
    SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt m.dmem) ∧
    (WordAt m.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat → PoolAt c σ' tb (bl ++ own') m.dmem)

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {σ σ' : RtState} {bl own own' bs : List Region} {tb : Option GPowHdr} {d d' : DataMem}
  {st : MachineState} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- **`segments::run`'s precondition after giving back the blocks `bs`** of the function's own, none the objects'. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.frees (hpre : EntryPre c) (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) (hso : Sofar c σ (bl ++ own) tb d)
    (so : Sofar c σ' (bl ++ own') tb d') (hbs : ∀ b ∈ bs, b ∈ own ∧ b ∉ bl)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs []) :
    SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads x es bl tb (c.virt d') := by
  have hdisj := h.disj
  have hbσ : ∀ b ∈ bs, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (List.mem_append_right _ (hbs b hb).1)
  have hnw : ∀ b ∈ bs, NoWrap b.1 b.2 := fun b hb ↦ (hso.apart.2.2 b (hbσ b hb)).2.1
  -- a safe byte in none of the blocks keeps its value
  have eq : ∀ q, Safe c σ d q → ¬ InRegions bs q → d'.get? q = d.get? q := fun q hs hn ↦
    F.get_eq hs.1.1 (fun h' ↦ hs.2 (scratchRet_of_scratch h')) hn hs.1.2
  have obj : ∀ r ∈ objRegions c, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦
    eq q (hso.obj_safe hL hr hq) fun ⟨b, hb, hin⟩ ↦
      not_inRange_of_apart' (hso.objsLive r hr b (hbσ b hb)) (hL.objs_noWrap r hr) (hnw b hb) hq hin
  have hma := obj (c.ma, memBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hra := obj (c.ra, runBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hla := obj (c.la, 24) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hbl : ∀ q, InRegions bl q → d'.get? q = d.get? q := fun q ⟨r, hr, hq⟩ ↦
    eq q (hso.live_safe (h.live r hr).1 hq) fun ⟨b, hb, hin⟩ ↦
      not_inRange_of_apart' (apart_of_pairwise hso.apart.2.1 (h.live r hr).1 (hbσ b hb) fun e ↦ (hbs b hb).2 (e ▸ hr))
        (hso.apart.2.2 r (h.live r hr).1).2.1 (hnw b hb) hq hin
  have hrd : ∀ q, c.K.reads q → d'.get? q = d.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := Leave.Sofar.static hso (reads_static0 hpre hq)
    exact eq q ⟨h1, h2⟩ fun ⟨b, hb, hin⟩ ↦
      h3 ⟨b, List.mem_append_right _ (List.mem_append_right _ (hbs b hb).1), hin⟩
  -- the links' static group
  have wma : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d' (c.ma + BitVec.ofNat 64 o) 8 v → WordAt d (c.ma + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ (hma _ (ProverX64V3Clmul.Hints.inRange_off (by show _ + i < 768; omega))).symm
  have grp : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
      Safe c σ d q ∧ ¬ InRegions bs q := fun ctrl h1 h2 q hq ↦ by
    have hs := group_static hso h h1 h2 hq
    refine ⟨⟨hs.1, hs.2.1⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
    exact not_inRange_of_apart' ((h.emptyLive ctrl h1 h2).2.2.2.2 b (hbσ b hb)) (h.empty.1 ctrl h1 h2).1 (hnw b hb) hq hin
  have objs : WalkMem.ObjsAt c.K d' c.ma c.ra c.la x es bl := by
    refine objsAt_agree h.objs ⟨fun r hr ↦ hdisj.1 r ?_, hdisj.2.sublist ?_⟩ (fun ctrl h1 h2 ↦ ?_) hma hra hla hbl hrd
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
    · obtain ⟨a1, a2, -, -, a5⟩ := h.empty.1 ctrl h1 h2
      refine ⟨a1, a2, fun r hr ↦ a5 r ?_, fun q hq ↦ eq q (grp ctrl h1 h2 q hq).1 (grp ctrl h1 h2 q hq).2⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_append_right _ hr
  obtain ⟨-, -, -, -, -, rh, -, -, -, -, -, hrh, -, -, -, hf, -⟩ := objs.objs
  refine pre_of hpre hL so ⟨fun q hq ↦ (so.image q hq).2, so.dispOff.1, so.dispOff.2⟩
    { objs := objs
      go := h.goOk
      prog := by
        obtain ⟨ph, h1, h2⟩ := h.shared
        exact ⟨ph, c.K.shared_frame _ _ _ _ _ _ h1 hrd, h2.of_agree fun i hi ↦
          hma _ (ProverX64V3Clmul.Hints.inRange_off (o := 728) (by show 728 + i < 768; omega))⟩
      len := h.countsLen.of_agree fun i hi ↦ hra _ (ProverX64V3Clmul.Hints.inRange_off (o := 40) (by show 40 + i < 288; omega))
      fp := h.fpLt
      group := fun ctrl h1 h2 ↦ ?_
      groupTable := fun ctrl h1 h2 ↦ h.empty.2 ctrl (wma (o := 696) (by decide) h1) (wma (o := 704) (by decide) h2)
      aligned := fun rh' h' ↦ rhAligned_of hrh (fun r hr ↦ ⟨(hf r hr).1, fun v hv ↦ ((hf r hr).2 v hv).2⟩) h' }
    (List.pairwise_append.mp hdisj.2).2.1
  have w1 := wma (o := 696) (by decide) h1
  have w2 := wma (o := 704) (by decide) h2
  obtain ⟨a1, a2, -, a4, a5⟩ := h.empty.1 ctrl w1 w2
  refine ⟨a1, ProverX64V3Clmul.Hints.BytesAt.of_agree a2 fun i hi ↦ ?_, fun q ⟨r, hr, hin⟩ ho ↦ ?_, a4, fun r hr ↦ ?_⟩
  · obtain ⟨h3, h4⟩ := grp ctrl w1 w2 _ (inRange_off0 (by simpa using hi))
    exact eq _ h3 h4
  · rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨h3, h4⟩ := grp ctrl w1 w2 q hin
    rcases F.2.2.2.2.1 q ho with h' | h' | h'
    · exact h3.1.1 h'
    · exact isSome_isNone h3.1.2 h'
    · exact h4 h'
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact (h.emptyLive ctrl w1 w2).2.2.2.2 r ((mem_of_swap hlive r).mp hr).1
    · refine a5 r (List.mem_append_left _ ?_)
      simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **A live block is apart from every region of the templates.** -/
theorem live_apart_base (hL : Layout c) {lv : List Region} (hso : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) :
    ∀ r ∈ baseRegions c, Apart b.1 b.2 r.1 r.2 := by
  have hbσ := hso.live_of_lv hb
  have hpos := (hso.apart.2.2 b hbσ).2.2.2.2.1
  refine Merge.apart_base hL hso hb hbσ hpos fun w hw ↦ ?_
  refine apart_of_not_inRange ?_ hpos fun i hi hin ↦ hso.out_of_live hL hbσ (inRange_off0 hi) ⟨w, hw, hin⟩
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _

/-- **The base regions but the writable ones** are neither the runtime's nor on the call's stack, at every cut (`base_ro` without the callees'
environment). -/
theorem base_ro0 (hpre : EntryPre c) {lv : List Region} (h : Sofar c σ lv tb d) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (baseRegions c)[r]? = some (b, n)) (hw : r ∉ wIdx) {i : Nat} (hi : i < n) :
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) (b + BitVec.ofNat 64 i) := by
  have hlt : r < 13 := (List.getElem?_eq_some_iff.mp hr).1
  have key : ∀ r < 13, r ∉ wIdx → r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by decide
  have quiet : ∀ {q : BitVec 64}, RoByte c q → ¬ σ.own q ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hq ↦
    ⟨(h.ro_quiet hq).1, (h.ro_quiet hq).2.2.1⟩
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) (gotAddr l + BitVec.ofNat 64 i) := fun hl i hi ↦
    ⟨(h.got.1 _ hl).2.2 i hi, h.rtPre.2.2.2.2.2 _ hl i hi⟩
  have run : ∀ {a : BitVec 64}, (a, 16) ∈ ProverAsm.Statement.tableRegions runRoData → ∀ i < 16,
      ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) (a + BitVec.ofNat 64 i) := fun ha i hi ↦
    quiet (.inl ⟨_, List.mem_append_left _ (List.mem_append_right _ ha), inRange_off0 hi⟩)
  rcases key r hlt hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  · -- the plan's header
    by_cases h8 : i < 8
    · exact quiet (.inr (.inr (inRange_off0 h8)))
    · obtain ⟨ph, hsh, -⟩ := hpre.shared
      have hrd := (c.K.shared_hdr _ _ _ _ _ hsh).2 (i - 8) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at hrd
      exact quiet (.inr (.inl hrd))
  · exact got (l := "malloc") (by decide) i hi
  · exact got (l := "free") (by decide) i hi
  · exact got (l := "calloc") (by decide) i hi
  · exact got (l := "bcmp") (by decide) i hi
  · exact run List.mem_cons_self i hi
  · exact run (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · -- `TOPOLOGY`
    obtain ⟨h1, h2, -⟩ := h.reads _ (c.E.topoReads _ (c.virt d) c.threads h.pool i hi)
    exact ⟨h1, h2⟩

/-- **`TABLE` at a cut**, off the call's stack, from the entry (`RunEnv.table` without the callees' environment). -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Sofar.tableOff {lv : List Region} (h : Sofar c σ lv tb d) (hpre : EntryPre c) :
    ProverX64V3Clmul.Hints.DlogTableAt σ d tb ∧ ProverX64V3Clmul.Hints.TableOffStack (c.virt d) (c.S + segRunFrame) ∧
      ProverX64V3Clmul.Hints.TableBlocksOffStack tb (c.virt d) (c.S + segRunFrame) := by
  obtain ⟨ht, -, -⟩ := h.table _ hpre.table.1
  refine ⟨ht, hpre.table.2.1, fun g e x hx ↦ ?_⟩
  subst e
  exact h.stackLive x (tableBlocks_live ht x hx).1

/-- **`free(b)` between two templates without windows**: from the leaf `S` (its machine `st1`) of a walk at `A` to `B` at its return, `b` one of the
call's blocks `lv`. It asks nothing of the objects. -/
theorem sc_free0 (hpre0 : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write} (hBe : B = sc i' regs' words' (ret := ret'))
    {g : Nat → BitVec 64} (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hAr : A.regions g = baseRegions c)
    {lv lv' : List Region} (hso : Sofar c σ lv tb st.data.dmem) (hdf : st.data.df = false) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim0 : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "free" i')) {b : Region} (hblv : b ∈ lv)
    (hrdi : reg st1.data .rdi = b.1) (hlv' : ∀ y, y ∈ lv' ↔ y ∈ lv ∧ y ≠ b) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    (hok : callOk2 σs [] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σs (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 frameSize (Out c) NoH B
      (AfterFree0 c it σ lv lv' tb b lim0 st.data.dmem)
      (gC σs [] [] (A.envAt c.k g st.data) st2.data) st2 c.rel) st1 := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hAr]; rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hso1 := hl.sofar
  have hbσ := hso1.live_of_lv hblv
  obtain ⟨-, hnwb, hb0, -, -, -⟩ := hso1.apart.2.2 b hbσ
  set E := A.envAt c.k g st.data
  have hEr : ∀ {r : Nat} {a : BitVec 64} {k : Nat}, E.regions[r]? = some (a, k) →
      (baseRegions c)[r]? = some (a, k) := fun {r a k} hr ↦ by
    have hr' : (A.regions g)[r]? = some (a, k) := hr
    rwa [hAr] at hr'
  -- the template's regions: data memory, neither the runtime's, on the callee's stack nor the block's
  have hmapped : ∀ (r : Nat) (a : BitVec 64) (k : Nat), E.regions[r]? = some (a, k) →
      ∀ i < k, (st1.data.dmem.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun r a k hr i hi ↦ hl.kept _ (hA.wf.mapped r a k hr i hi)
  have happ : ∀ (r : Nat) (a : BitVec 64) (k : Nat), E.regions[r]? = some (a, k) → ∀ i < k,
      ¬ (σ.own (a + BitVec.ofNat 64 i) ∨ scratch st1.data (c.S + walkFrame) (a + BitVec.ofNat 64 i) ∨
        InRange b.1 b.2 (a + BitVec.ofNat 64 i)) := fun r a k hr i hi h' ↦ by
    have hbm := List.mem_of_getElem? (hEr hr)
    rcases h' with ha | ha | ha
    · by_cases hr' : r ∈ wIdx
      · exact not_out_of_wIdx hr' (hEr hr) hi (hso1.out_of_own ha)
      · exact (base_ro0 hpre0 hso1 (hEr hr) hr' hi).1 ha
    · by_cases hr' : r ∈ wIdx
      · exact not_out_of_wIdx hr' (hEr hr) hi (hso1.out_of_calleeScratch hL hrsp1 ha)
      · exact (base_ro0 hpre0 hso1 (hEr hr) hr' hi).2 (scratchRet_of_scratch (scratch_callee hrsp1 ha))
    · exact not_inRange_of_apart' (live_apart_base hL hso1 hblv _ hbm) hnwb (hL.noWrap _ hbm) ha (inRange_off0 hi)
  have hPc : FreePre c.rt (c.S + walkFrame) σ b.2 st1.data ∧ CallRule st1.data :=
    ⟨freePre_live (hso1.rtPre_callee hrsp1) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hbσ) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact fun i hi hs ↦ (hso1.live_safe hbσ (inRange_off0 hi)).2
        (scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hs)))), hso1.callRule hL hrsp1 (hm.df.trans hdf)⟩
  have hi : B.i = i' := by rw [hBe]; rfl
  refine At2.call (B := B) (P' := AfterFree0 c it σ lv lv' tb b lim0 st.data.dmem) (H' := NoH) hA hm hpc
    (hfree σ b.2) hPc hi (σ := σs) (res := []) (resM := []) (p := 13) (lim := lim) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + walkFrame) a ∨ InRange b.1 b.2 a ∨ (st1.data.dmem.get? a).isNone) hok
    fun st2 ⟨⟨σ', hcase, hhole⟩, hdf2⟩ ↦ ?_
  rcases hcase with ⟨h0', -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi.symm.trans h0') hb0
  rw [hrdi] at hpost hlive
  have F : Frame c.rt σ σ' c.callStk (InRange b.1 b.2) (c.virt st1.data.dmem) (c.virt st2.data.dmem) :=
    (Frame.of_postRel hpost fun _ h ↦ h).mono (fun _ hq ↦ c.callStk_of_scratch hrsp1 hq) fun _ hq ↦ hq
  have F1 : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions [b]) (c.virt st1.data.dmem) (c.virt st2.data.dmem) :=
    F.mono (fun _ hq ↦ c.call_scratch hq) fun _ hq ↦ ⟨b, List.mem_singleton_self _, hq⟩
  have hsw : LiveSwap σ σ' [b] [] := fun y ↦ by
    rw [hlive, (nodup_live hso1.apart).mem_erase_iff, and_comm, List.mem_singleton]
    exact ⟨.inl, fun hx ↦ hx.resolve_right List.not_mem_nil⟩
  have hso2 : Sofar c σ' lv' tb st2.data.dmem := hso1.freesT (hso1.tableOff hpre0) (fun y hy ↦ List.mem_singleton.mp hy ▸ hblv)
    (fun y ↦ by rw [hlv' y, List.mem_singleton]) F1 hsw hhole hL
  set g' := gC σs [] [] E st2.data with hg'd
  have hgl : ∀ i < 45, g' i = g i := fun i hi' ↦ by
    rw [hg'd, gC_gok σs [] [] E st2.data i rfl]
    unfold sv
    have : σs.lookup i = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := hσ q hq
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [this]
    rfl
  have hg' : BaseG c it g' := Merge.baseG_of_low hg hgl
  have hRB : ∀ r < 13, (B.envAt c.k g' st2.data).regions[r]? = (baseRegions c)[r]? := fun r _ ↦ by
    show (B.regions g')[r]? = _
    rw [hBe, hg'.regions i' regs' words' [] [] [] [] [] ret' [] [] [], List.map_nil, List.append_nil]
  have hlen : B.rs.length ≤ 13 := by rw [hBe]; exact Nat.le_refl _
  refine ⟨CallEff.of_rt_free hpost hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
      (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha)) (fun _ ha ↦ hso1.lv_rel hL hblv ha) hmapped happ,
    (fun q hq ↦ by cases hq), fresh2_none hlen, (fun q hq ↦ by rw [hBe] at hq; cases hq), fun q hq ↦ ?_, fun a ha' ↦ ?_, hg', hdf2,
    st1.data.dmem, σ', hl, F, hso2, hsw⟩
  · -- the bounds: the spills' and the constants' alignment
    have hq' : q ∈ spillAligned ++ [] := by rw [hBe] at hq; exact hq
    rw [List.append_nil] at hq'
    exact spill_ok hg' hL ((hRB 0 (by decide)).trans rfl) ((hRB 10 (by decide)).trans rfl)
      ((hRB 11 (by decide)).trans rfl) q hq'
  · -- the frame
    exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv
      (fun _ h ↦ h) a ha').elim .inl fun h ↦ .inr (.inl h)

/-- **`free(b)` between two templates without windows** (`sc_free0`), `b` a block of the function's own, with the precondition and the pool's
state after it. -/
theorem sc_free (hpre0 : EntryPre c) (hL : Layout c) (hfree : FreeSpec c.rt (c.S + walkFrame)) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write} (hBe : B = sc i' regs' words' (ret := ret'))
    {g : Nat → BitVec 64} (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hAr : A.regions g = baseRegions c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem))
    (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hdf : st.data.df = false) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim0 : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    (h64 : (lim0.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "free" i')) {b : Region} (hb : b ∈ own) (hbl : b ∉ bl)
    (hrdi : reg st1.data .rdi = b.1) (hown : ∀ y, y ∈ own' ↔ y ∈ own ∧ y ≠ b) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hσ : ∀ q ∈ σs, 45 ≤ q.1)
    (hok : callOk2 σs [] [] A B 13 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σs (exOf [] []) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 frameSize (Out c) NoH B
      (AfterFree c it σ x es bl own own' tb b lim0 st.data.dmem)
      (gC σs [] [] (A.envAt c.k g st.data) st2.data) st2 c.rel) st1 := by
  have hblv : b ∈ bl ++ own := List.mem_append_right _ hb
  have hlv : ∀ y, y ∈ bl ++ own' ↔ y ∈ bl ++ own ∧ y ≠ b := fun y ↦ by
    simp only [List.mem_append, hown y]
    exact ⟨fun hy ↦ hy.elim (fun h' ↦ ⟨.inl h', fun e ↦ hbl (e ▸ h')⟩) fun h' ↦ ⟨.inr h'.1, h'.2⟩,
      fun ⟨hy, hn⟩ ↦ hy.imp_right fun h' ↦ ⟨h', hn⟩⟩
  refine (sc_free0 hpre0 hL hfree hBe hg hA hAr hso hdf hm hrsp hw hlim0 hpc hblv hrdi hlv hσ hok hcv).mono fun st2 hB ↦ ?_
  obtain ⟨hg', hdf', d1, σ', hl, F, hso2, hsw⟩ := hB.p
  have F1 : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions [b]) (c.virt d1) (c.virt st2.data.dmem) :=
    F.mono (fun _ hq ↦ c.call_scratch hq) fun _ hq ↦ ⟨b, List.mem_singleton_self _, hq⟩
  have h1 := h.leaf hpre0 hL (fun _ ↦ Iff.rfl) hso hl
  exact ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hg', hdf', d1, σ', hl, F, hso2,
    h1.frees hpre0 hL hl.sofar hso2 (bs := [b]) (fun y hy ↦ List.mem_singleton.mp hy ▸ ⟨hb, hbl⟩) F1 hsw,
    fun hw' ↦ (hP.leaf hL hso hl h64).frees hL hl.sofar hso2 (fun y hy ↦ List.mem_singleton.mp hy ▸ hblv)
      (fun y hy ↦ ((hlv y).mp hy).1) F1 hsw hw'⟩

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.frees
#guard_axioms sc_free0
#guard_axioms sc_free

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
