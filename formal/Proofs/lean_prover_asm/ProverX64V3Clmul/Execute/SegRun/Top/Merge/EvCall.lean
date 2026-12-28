module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvVals
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.WalkMem.CallHole

/-!
# The merge's events in `segments::run` (x86-64): a call on the `Mem`

- `memCall_effW`: what the call does to the cuts' templates, its result in `W`;
- `call_frame`: a call's leaf writes only its return address;
- `EvM.memCall`: from a call's block (`evB i r`) over a callee whose return leaves a `CallBack`: the return's cut
  (`evB r r'`), the objects at the callee's memory, an error's blocks beside;
- `EvCur.call`: the loop's registers across it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.SegWalk (errBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (inLim_win)

@[expose] public section

/-- The ghosts a call on the `Mem` renews: the page table, the pages' count, `used`. -/
def memRes : List (Nat × Nat × Nat) := [(3, 8, 65), (3, 16, 66), (3, 736, 64)]

/-- **The `Mem` at a call of the events**, `x` the objects' memory: what the callees' preconditions are built from. -/
structure AtCall [Host] (c : Ctx) (σ : RtState) (hm : MemHdrs) (x : Mem GPow) (tb : Option GPowHdr)
    (rest : List Region) (m : MachineData) : Prop where
  sofar : Sofar c σ (hm.blocks x ++ rest) tb m.dmem
  env : RunEnv c σ tb m.dmem
  held : MemHeld σ m.dmem c.ma hm x tb
  empty : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)
  rest : ∀ b ∈ rest, b ∉ hm.blocks x
  rsp : rspOf m = c.R - 8#64
  df : m.df = false

end

public section

section
variable [Host] {c : Ctx} {σ σ' : RtState} {hm hm' : MemHdrs} {x x' : Mem GPow} {tb tb' : Option GPowHdr}
  {rest rest' : List Region}

/-- **The callee's precondition on the `Mem`.** -/
theorem AtCall.pre (hL : Layout c) {m : MachineData} (h : AtCall c σ hm x tb rest m) :
    MemCallPre c.rt (c.S + walkFrame) σ c.ma hm x tb m :=
  memCallPre hL h.sofar h.env h.held h.empty h.rsp h.df

/-- **The call's effect for the templates** (`memCall_eff`), a result's bytes `W` in the ranges `clim`. -/
theorem memCall_effW (hL : Layout c) (hK : KitImage c) {m m' : MachineData} {E : Env}
    (hEr : ∀ r < 13, E.regions[r]? = (Top.baseRegions c)[r]?)
    (hwin : ∀ (r : Nat) (b : BitVec 64) (k : Nat), 13 ≤ r → E.regions[r]? = some (b, k) → ∀ i < k,
      MemQuiet c σ tb hm x m.dmem (b + BitVec.ofNat 64 i))
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (k : Nat), E.regions[r]? = some (b, k) → ∀ i < k,
      (m.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem) (hrsp : rspOf m = c.R - 8#64)
    {d2 : DataMem} (hB : MemBack c σ σ' hm hm' x x' tb tb' rest' m.dmem d2) {W : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (h3 : (3, 0, 768) ∈ clim) (hW : ∀ a, W a → InLim E clim a)
    (hrt : RtPostRel c.rt (c.S + walkFrame) σ σ' (fun q ↦ MemW c.ma hm x q ∨ W q ∨ TableMem tb' q)
      (InRegions (hm.blocks x)) m m')
    {B : Cut2} {g' : Nat → BitVec 64} {pn : Nat} :
    CallEff E (Out c) c.m0 B g' pn clim (MemRc c σ tb hm x m) m m' c.rel := by
  have henv' := RunEnv.memBack hso hK henv hB
  have hOut : ∀ a, InRegions (hm.blocks x) a ∨ TableMem tb' a → Out c a := fun a ha ⟨y, hy, hin⟩ ↦ by
    have hy' : y = (c.R - 8#64, 2456) ∨ y ∈ objRegions c := by
      simp only [wrs, objRegions, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
      exact hy
    rcases ha with ⟨b, hb, hq⟩ | hq
    · have hbl := hso.live_of_lv (List.mem_append_left _ hb)
      rcases hy' with rfl | hy'
      · exact (hso.live_safe hbl hq).2 (hso.frame_stack hin)
      · exact not_inRange_both (hso.objsLive y hy' b hbl) (hL.objs_noWrap y hy') (hso.apart.2.2 b hbl).2.1 hin hq
    · rcases hy' with rfl | hy'
      · exact henv'.table_off hB.after hq (hso.frame_stack hin)
      · exact (hB.after.wOk a (.inr ⟨y, List.mem_append_left _ hy', hin⟩)).2.1 hq
  refine CallEff.of_rt_give hrt hso.keptRel (fun _ ↦ hso.own_rel) (fun _ ha ↦ .inl ha.2)
    (fun a ha ↦ .inl (hso.out_of_calleeScratch hL hrsp ha)) (fun a ha ↦ ?_)
    (fun a ha ↦ .inl (ha.elim (fun ha ↦ hOut a (.inl ha)) fun ⟨_, _, ha, _⟩ ↦ ha))
    (fun _ ha ↦ ⟨.inl ha, have ⟨b, hb, hin⟩ := ha; hso.lv_rel hL (List.mem_append_left _ hb) hin⟩) hmapped
    fun r b k hr i hi ha ↦ ?_
  · rcases ha with ⟨y, hy, hin⟩ | hw | ha
    · rcases List.mem_cons.mp hy with rfl | hy
      · refine .inl (inLim_win (k := 3) (o := 0) (n := 768) ((hEr 3 (by decide)).trans rfl)
          (hL.noWrap (c.ma, 768) (by simp [Top.baseRegions])) (show 0 + 768 ≤ 768 by decide) ?_ h3)
        rw [BitVec.add_zero]
        exact hin
      · exact .inr (.inl ⟨y, hy, hin⟩)
    · exact .inl (hW a hw)
    · exact .inr (.inr ⟨tb', ha, hOut a (.inr ha), fun hq ↦ (hB.quiet a hq).2.2.1 ha⟩)
  · by_cases hw : r ∈ wIdx
    · refine not_out_of_wIdx hw ((hEr r (wIdx_lt r hw)).symm.trans hr) hi ?_
      rcases ha with ha | ha | ha | ⟨_, -, ha, -⟩
      · exact hso.out_of_own ha
      · exact hso.out_of_calleeScratch hL hrsp ha
      · exact hOut _ (.inl ha)
      · exact ha
    · have hs : MemQuiet c σ tb hm x m.dmem (b + BitVec.ofNat 64 i) := by
        by_cases h13 : r < 13
        · exact quiet_base hso henv ((hEr r h13).symm.trans hr) hw hi
        · exact hwin r b k (by omega) hr i hi
      rcases ha with ha | ha | ⟨y, hy, hq⟩ | ⟨_, -, -, ha⟩
      · exact hs.1.1 ha
      · exact hs.2.1 (c.callStk_of_scratch hrsp ha)
      · exact hs.2.2.1 ⟨y, List.mem_cons_of_mem _ hy, hq⟩
      · exact ha hs

end

/-- The call's ghosts but the `Mem`'s words are the cut's. -/
theorem memRes_keep [Kraken.Labels] {E : Env} {d : MachineData} {x : Nat} (h1 : x ≠ 64) (h2 : x ≠ 65) (h3 : x ≠ 66) :
    gC [] [] memRes E d x = E.vars x := by
  have hn : memRes.find? (fun q : Nat × Nat × Nat ↦ q.2.2 == x) = none := List.find?_eq_none.mpr fun q hq he ↦ by
    simp only [memRes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp at he <;> omega
  simp only [gC, hn, List.find?_nil]
  rfl

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **The loop's registers across a call** of the events: R13 and R14 are callee-saved, the frame's word `176` and the
function's blocks as they were. -/
theorem EvCur.call {A : Cut2} {xb : List Region} (h : EvM F A xb l m mo g st) {K : Nat} (hcur : EvCur F K st.data)
    {st' : MachineState} (h13 : reg st'.data .r13 = reg st.data .r13) (h14 : reg st'.data .r14 = reg st.data .r14)
    (h176 : WordAt st'.data.dmem (F.c.R + 176#64) 8 (g 45).toNat)
    (ho : ∀ l : List Region, l ⊆ F.own ++ F.ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hx : xb = []) : EvCur F K st'.data := by
  subst hx
  unfold EvCur
  rw [h13]
  exact EvReg.keep h hcur rfl h176 (fun l hl ↦ ho l (by rwa [List.append_nil] at hl)) h14

/-- **The frame across a call's leaf**, which writes only the return address below it. -/
theorem call_frame {c : Ctx} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) (h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456))
    (hnw : NoWrap (c.R - 8#64) 2456) {S : SState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩]) {u : Nat} (hu : u < 2448) :
    st1.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) := by
  have hw : writesWithin S [(0, 0, 8)] = true := by
    unfold writesWithin
    rw [hmem]
    rfl
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  obtain rfl := List.mem_singleton.mp hq
  rw [show (A.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) from h0] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  have e : (c.R + BitVec.ofNat 64 u).toNat = (c.R - 8#64).toNat + (u + 8) := by
    unfold NoWrap at hnw
    rw [← frame_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := u + 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [e] at h2
  dsimp only at h2
  omega

/-- **A call on the `Mem`** from its block `i`, whose callee's return, or stop, is `hcall`'s: at the return's cut `r`,
the objects at the memory `mo'` it left, its error's blocks `eb` beside; its result `ret`. -/
theorem EvM.memCall (hL : Layout F.c) (hK : KitImage F.c) {i r r' : Nat} (h : EvM F (evB i r) [] l m mo g st)
    {S : SState} (hm : Match ((evB i r).envAt F.c.k g st.data) S st1.data) (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩])
    (e13 : S.reg .r13 = some (.reg .r13)) (e14 : S.reg .r14 = some (.reg .r14)) {K : Nat}
    (hcur : EvCur F K st.data) (hrsp : S.reg .rsp = some (.ptr 0 0)) {lab : Label}
    (hpc : Stop.Ok ((evB i r).envAt F.c.k g st.data) F.c.k st1 (.call lab r)) {clim : List (Nat × Nat × Nat)}
    (h3 : (3, 0, 768) ∈ clim) {W : BitVec 64 → Prop} (hWr : ∀ a, W a → InRange (F.c.R + 1024#64) errBytes a)
    (hWl : ∀ a, W a → InLim ((evB i r).envAt F.c.k g st.data) clim a)
    (hok : callOk2 [] [] memRes (evB i r) (evB r r') 14 S Serial.writable clim [] = true)
    (hcov : ((evB i r).dirty ++ Serial.writable ++ clim).all
      (covered [] (exOf [] memRes) (evB i r) (evB r r')) = true)
    {ret : Mem GPow → List Region → MachineData → Prop}
    (hcall : ∀ {σ : RtState} {hm0 : MemHdrs} {tb : Option GPowHdr} {rest : List Region},
      AtCall F.c σ hm0 (gless mo) tb rest st1.data → Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = retOf st1.data ∧ rspOf st'.data = rspOf st1.data + 8#64 ∧ ∃ (mo' : Mem GPow) (eb : List Region),
          CallBack F.c σ hm0 (gless mo) (gless mo') tb rest eb W st1.data st'.data ∧ ret mo' eb st'.data) ∨ AllocAbort st')
        ⟨st1.data, Kraken.Labels.label! lab⟩)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kB : ∀ (mo' : Mem GPow) (eb : List Region) (g' : Nat → BitVec 64) (st' : MachineState),
      EvM F (evB r r') eb l m mo' g' st' → ret mo' eb st'.data →
      (∀ q, calleeSaved q = true → S.reg q = some (.reg q) → reg st'.data q = reg st.data q) →
      FrameC F.c st.data.dmem st'.data.dmem → EvCur F K st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  have hw : writesWithin S scrLim = true := by
    unfold writesWithin
    rw [hmem]
    rfl
  have hrs : (evB i r).rs = Serial.baseRs ++ outR :: [] := rfl
  have hRg := regions_of h.base hrs
  have hA := h.at2
  set E := (evB i r).envAt F.c.k g st.data with hEd
  have hreg0 : ((evB i r).regions g)[0]? = some (F.c.R - 8#64, 2456) := by rw [hRg]; rfl
  -- the state at the call
  obtain ⟨⟨bl, σ, tb, h1⟩, -, -, h176⟩ := h.leaf hL hrs hm hw
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hm0, rs, hbl, hM, hes, hso1, hrest, hcont⟩ := h1.callSplit hL hK
  have henv1 := h1.env.env.1
  dsimp only at henv1 hM hes hso1 hcont
  have hrsp1 : rspOf st1.data = F.c.R - 8#64 := leaf_rsp hreg0 hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans h1.env.base.df
  have hat : AtCall F.c σ hm0 (gless mo) tb (rs ++ (F.own ++ F.ab)) st1.data :=
    ⟨hso1, henv1, hM, hes, hrest, hrsp1, hdf1⟩
  -- output `j`'s window is a block of the function's
  obtain ⟨_, gs, _, gj, ob, _, hO, -⟩ := id h1.model
  have hj : F.j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  have h45 : g 45 = slot ob F.j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have hEr : ∀ q < 13, E.regions[q]? = (Top.baseRegions F.c)[q]? := fun q hq ↦ by
    show ((evB i r).regions g)[q]? = _
    rw [hRg, List.getElem?_append_left (by rw [baseRegions_length]; exact hq)]
  have hwin : ∀ (q : Nat) (b : BitVec 64) (k : Nat), 13 ≤ q → E.regions[q]? = some (b, k) → ∀ x < k,
      MemQuiet F.c σ tb hm0 (gless mo) st1.data.dmem (b + BitVec.ofNat 64 x) := fun q b k hq hb x hx ↦ by
    have hb' : (Top.baseRegions F.c ++ [(g 45, 584)])[q]? = some (b, k) := by
      exact (congrArg (·[q]?) hRg).symm.trans hb
    have hq' : q = 13 := by
      have := (List.getElem?_eq_some_iff.mp hb').1
      rw [List.length_append, baseRegions_length] at this
      simp only [List.length_cons, List.length_nil] at this
      omega
    subst hq'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 45, 584) = some (b, k) from hb'))
    have hin := List.mem_append_left F.ab hO.blocks.1
    exact quiet_live hL hso1 (b := (ob, outBytes * gs.length)) (List.mem_append_right _ hin)
      (hrest _ (List.mem_append_right _ hin)) (by rw [h45]; exact slot_in hj hx)
  refine (At2.callS (Stp := AllocAbort) (B := evB r r') (H' := NoH) (Pc := fun m1 ↦ m1 = st1.data)
    (Qc := fun m1 m' ↦ ∃ (mo' : Mem GPow) (eb : List Region),
      CallBack F.c σ hm0 (gless mo) (gless mo') tb (rs ++ (F.own ++ F.ab)) eb W m1 m' ∧ ret mo' eb m')
    (P' := fun g' m' ↦ BaseG F.c F.it g' ∧ g' 45 = g 45 ∧
      (∀ q, calleeSaved q = true → reg m' q = reg st1.data q) ∧ ∃ (mo' : Mem GPow) (eb : List Region),
        CallBack F.c σ hm0 (gless mo) (gless mo') tb (rs ++ (F.own ++ F.ab)) eb W st1.data m' ∧ ret mo' eb m')
    hA hm hpc (fun m1 e ↦ by subst e; exact hcall hat) rfl rfl (σ := []) (res := []) (resM := memRes) (p := 14)
    (lim := Serial.writable) (clim := clim) (cp := []) (Rc := MemRc F.c σ tb hm0 (gless mo) st1.data) hok
    fun st2 hpost ↦ ?_).bind fun st2 h2 ↦ h2.elim (fun hA2 ↦ ?_) fun h2 ↦ .done _ (hR st2 h2)
  · obtain ⟨mo', eb, hCB, hret⟩ := hpost
    obtain ⟨-, σ', hm', tb', d2, hB, hoff, -, -, -, hrt, -⟩ := id hCB
    set g' := gC [] [] memRes E st2.data
    have hgl : ∀ x, x ≠ 64 → x ≠ 65 → x ≠ 66 → g' x = g x := fun x h1 h2 h3 ↦ memRes_keep h1 h2 h3
    have hg' : BaseG F.c F.it g' := baseG_of_low h.base fun x hx ↦ hgl x (by omega) (by omega) (by omega)
    have e45 : g' 45 = g 45 := hgl 45 (by decide) (by decide) (by decide)
    have hRr : (evB r r').regions g' = Top.baseRegions F.c ++ [(g' 45, 584)] :=
      regions_of hg' (C := evB r r') (rest := [outR]) rfl
    have hr0' : ((evB r r').envAt F.c.k g' st2.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
      show ((evB r r').regions g')[0]? = _
      rw [hRr]
      rfl
    have hb0' : ((evB r r').envAt F.c.k g' st2.data).base 0 = F.c.R - 8#64 := Env.base_eq (n := 2456) hr0'
    have hb13' : ((evB r r').envAt F.c.k g' st2.data).base 13 = g 45 := by
      rw [← e45]
      exact Env.base_eq (n := 584) (show ((evB r r').regions g')[13]? = _ by rw [hRr]; rfl)
    have h176b : WordAt st2.data.dmem (F.c.R + 176#64) 8 (g 45).toNat :=
      WordAt.of_agree h176 fun x hx ↦ (hoff _ fun hw' ↦ off_result (o := 176) (k := 8) (by decide) (by decide) hx
        (hWr _ hw')).trans (hB.quiet _ (quiet_frame hL hso1 henv1 (p := F.c.R + 176#64 + BitVec.ofNat 64 x)
          (inRange_off (show 176 + x < 2448 by omega)))).1
    have heff : CallEff E (Out F.c) F.c.m0 (evB r r') g' 14 clim (MemRc F.c σ tb hm0 (gless mo) st1.data)
        st1.data st2.data F.c.rel :=
      memCall_effW hL hK hEr hwin (fun q b k hr x hx ↦ hk1 _ (hA.wf.mapped q b k hr x hx)) hso1 henv1 hrsp1 hB h3
        hWl hrt
    refine ⟨heff, (fun q hq ↦ by cases hq), fresh2_none (by show (Serial.baseRs ++ [outR]).length ≤ 14; decide),
      fun q hq ↦ ?_, fun q hq ↦ ?_, fun a ha ↦ ?_, hg', e45, heff.saved, mo', eb, hCB, hret⟩
    · -- the alias: output `j` at the frame's word `176`
      obtain rfl : q = outAl := List.mem_singleton.mp hq
      show ((evB r r').envAt F.c.k g' st2.data).load 0 (176 + 8) 8 =
        ((evB r r').envAt F.c.k g' st2.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load hb0' h176b, hb13', ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · -- the bounds: the spills' and the constants' alignment
      have hq' : q ∈ Serial.spillAligned ++ evAligned := hq
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact spill_ok hg' hL hr0' (show ((evB r r').regions g')[10]? = _ by rw [hRr]; rfl)
          (show ((evB r r').regions g')[11]? = _ by rw [hRr]; rfl) q hq'
      · exact evAligned_ok hL hg' hr0' q hq'
    · -- the ranges written
      rcases ha with ha | ha
      · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcov
          (fun _ h ↦ h) a (.inl ha)).elim .inl fun h ↦ .inr (.inl h)
      · exact .inr (.inl ha)
  · -- past the call
    obtain ⟨hg', e45, hsv, mo', eb, ⟨hdf2, σ', hm', tb', d2, hB, hoff, hk2, heb, hdE, -, hsite⟩, hret⟩ := hA2.p
    obtain ⟨hE2, hf, ho⟩ := hcont hB (fun q hq ↦ hoff q fun hw' ↦ hq (hWr q hw')) hk2 heb hdE hsite
      (sc_at hA2 rfl).1 hdf2 (sc_saved hA2 rfl hL)
    have h176c := hf.frameE.word h176 (by decide)
    have hregs : ∀ q, calleeSaved q = true → S.reg q = some (.reg q) → reg st2.data q = reg st.data q := fun q hq e ↦
      (hsv q hq).trans (hm.regs q _ e)
    have hown := h.leaf_own hL hrs hm hw
    refine kB mo' eb _ st2 ⟨hg', ⟨_, σ', tb', hE2⟩, { hA2 with p := trivial }, ?_⟩ hret hregs
      (fun o k a1 a2 x hx ↦ (hf o k a1 a2 x hx).trans ?_)
      (hcur.call h (hregs _ rfl e13) (hregs _ rfl e14) h176c
        (fun l hl q hq ↦ (ho l hl q hq).trans (hown l (by rw [List.append_nil]; exact hl) q hq)) rfl)
    · rw [e45]
      exact h176c
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call_frame hA hreg0 (h1.env.objs.1.1 (F.c.R - 8#64, 2456) (by simp)) hm hmem (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
