module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BcmpStep

/-!
# The merge's events in `segments::run` (x86-64): an error's blocks given back

- `EvMid.frees`: the state inside an event after a run that frees the error's blocks `eb` (`free`, the error's drop);
- `EvM.freeCall`: a call that frees them, from its block (`evB i r`) to the return's cut `B`, the registers and the
  frame as they were at the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_postRel Frame.mono Frame.get_eq not_isNone_of_isSome)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverX64V3Clmul.Trace (ofNat_toNat')
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (leaf_rsp)

@[expose] public section

/-- **A callee that frees the blocks `eb`**, run from the machine `m`: back at the return address, the runtime with
`eb` given back, memory changed only in it, in the callee's stack and in `eb`. -/
def FreeRun [Host] (c : Ctx) (σ : RtState) (eb : List Region) (l : Label) (m : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    st'.data.df = false ∧ ∃ σ', RtPostFree c.rt (c.S + walkFrame) σ σ' (InRegions eb) m st'.data ∧
      LiveSwap σ σ' eb [] ∧ HoleKept m st'.data) ⟨m, Kraken.Labels.label! l⟩

/-- **The state at a call that frees `eb`**: what the callees' preconditions are built from. -/
structure AtFree [Host] (c : Ctx) (σ : RtState) (lv eb : List Region) (tb : Option GPowHdr) (m : MachineData) :
    Prop where
  sofar : Sofar c σ lv tb m.dmem
  sub : ∀ b ∈ eb, b ∈ lv
  rsp : rspOf m = c.R - 8#64
  df : m.df = false

end

public section

section
variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab eb : List Region} {σ σ' : RtState} {tb : Option GPowHdr}
  {l : List Event} {m mo : Mem GPow} {st st' : MachineState}

/-- What `Prediction::args`' environment reads is read-only. -/
theorem argsFoot_ro {q : BitVec 64} (h : ArgsFoot q) : RoByte c q := by
  have im : ∀ {r : Region}, r ∈ segRunRoRegions → InRange r.1 r.2 q → RoByte c q := fun hr hin ↦
    .inl ⟨_, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩
  rcases h with h | ⟨a, ha, h⟩
  · exact im (r := (addrOf emptyTableLabel, 32)) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
  · rw [argsConsts_len a ha] at h
    exact im (r := (addrOf a.1, 16))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))) h

/-- The error's blocks are apart from the function's. -/
theorem EvMid.ebApart [ObPin] (h : EvMid c i s t yp p n j es' bl own ab eb σ tb l m mo st) :
    ∀ r ∈ bl ++ own ++ ab, ∀ b ∈ eb, Apart r.1 r.2 b.1 b.2 := by
  have hd := h.env.disj.2
  rw [← List.append_assoc] at hd
  exact (List.pairwise_append.mp hd).2.2

/-- The error's blocks are none of the function's. -/
theorem EvMid.ebNe [ObPin] (h : EvMid c i s t yp p n j es' bl own ab eb σ tb l m mo st) :
    ∀ r ∈ bl ++ own ++ ab, r ∉ eb := fun r hr hb ↦ by
  have h1 := h.ebApart r hr r hb
  have h2 := (h.env.ownLive r (List.mem_append_right _ (List.mem_append_right _ hb))).2
  unfold Apart at h1
  omega

/-- **The state inside an event after the error's blocks `eb` are given back**: memory changed only in the runtime's,
on the callees' stack and in `eb`. -/
theorem EvMid.frees [ObPin] (hL : Layout c) (hK : KitImage c) (h : EvMid c i s t yp p n j es' bl own ab eb σ tb l m mo st)
    (F : Frame c.rt σ σ' c.callStk (InRegions eb) (c.virt st.data.dmem) (c.virt st'.data.dmem))
    (hlive : LiveSwap σ σ' eb []) (hhole : HoleKept (c.virt st.data.dmem) (c.virt st'.data.dmem))
    (hat : c.At i' st') (hdf : st'.data.df = false) (hsv : Saved c st'.data.dmem) :
    EvMid c i' s t yp p n j es' bl own ab [] σ' tb l m mo st' ∧
      ∀ u < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (c.R + BitVec.ofNat 64 u) := by
  have hE := h.env
  have hso := hE.base.sofar
  obtain ⟨hR, hA⟩ := hE.env
  have F' : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions eb) (c.virt st.data.dmem)
      (c.virt st'.data.dmem) := F.mono (fun _ hq ↦ c.call_scratch hq) fun _ hq ↦ hq
  have hsub : ∀ b ∈ eb, b ∈ bl ++ own ++ (ab ++ eb) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_right _ hb)
  have hbσ : ∀ b ∈ eb, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (hsub b hb)
  have hnw : ∀ b ∈ eb, NoWrap b.1 b.2 := fun b hb ↦ (hso.apart.2.2 b (hbσ b hb)).2.1
  have hap := h.ebApart
  have hne := h.ebNe
  have hlvσ : ∀ r ∈ bl ++ own ++ ab, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (by
    rw [← List.append_assoc]
    exact List.mem_append_left _ hr)
  -- a safe byte off `eb` stays
  have keep : ∀ q, Safe c σ st.data.dmem q → ¬ InRegions eb q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hs hn ↦ F'.get_eq hs.1.1 (fun hq ↦ hs.2 (scratchRet_of_scratch hq)) hn hs.1.2
  have hro : ∀ q, RoByte c q → ¬ InRegions eb q := fun q hq ⟨b, hb, hin⟩ ↦
    (hso.ro_quiet hq).2.2.2 (.inr ⟨b, List.mem_append_right _ (hsub b hb), hin⟩)
  have hblk : ∀ r ∈ bl ++ own ++ ab, ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun r hr q hq ↦ keep q (hso.live_safe (hlvσ r hr) hq) fun ⟨b, hb, hin⟩ ↦
      not_inRange_of_apart' (hap r hr b hb) (hso.apart.2.2 r (hlvσ r hr)).2.1 (hnw b hb) hq hin
  have ho : ∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun l hl q ⟨r, hr, hin⟩ ↦ hblk r (by
      rw [List.append_assoc]
      exact List.mem_append_right _ (hl hr)) q hin
  have hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    keep q (hR.kit_safe hq) (hro q (hK q hq))
  -- the frame
  have hfr : ∀ u < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 u) =
      st.data.dmem.get? (c.R + BitVec.ofNat 64 u) := fun u hu ↦ by
    have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 u) := inRange_off0 hu
    have hst := hso.frame_stack (hso.frame_hi hin)
    exact F.get_eq (hso.rtPre.2.2.2.1 _ hst) (hso.not_callStk hin)
      (fun ⟨b, hb, hb'⟩ ↦ not_inRange_of_apart' (hso.stackLive b (hbσ b hb)) (hnw b hb) hso.stack_noWrap hb' hst)
      (hso.stack_mapped hst)
  have hf : FrameE c st.data.dmem st'.data.dmem := fun o k hoff x hx ↦ by
    have hok : o + k ≤ 2448 := by
      unfold OffE at hoff
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr (o + x) (by omega)
  -- the environments
  have hR' := RunEnv.frees hL hso hR hsub (fun q hq ↦ hro q (hK q hq)) F' hlive
  have hargs : ∀ q, ArgsFoot q → ¬ InRegions eb q := fun q hq ↦ hro q (argsFoot_ro hq)
  have hA' : ArgsEnv c σ' st'.data.dmem :=
    (ArgsEnv.swapOn hA fun q hq hown ↦ (F.2.2.2.2.1 q hown).elim (ArgsFoot.safe hA hq).1.1 fun h' ↦
      h'.elim (not_isNone_of_isSome (ArgsFoot.safe hA hq).1.2) (hargs q hq)).agree
      fun q hq ↦ keep q (ArgsFoot.safe hA hq) (hargs q hq)
  -- the blocks left
  have hmem : ∀ x, x ∈ bl ++ own ++ (ab ++ []) ↔ x ∈ bl ++ own ++ (ab ++ eb) ∧ x ∉ eb := fun x ↦ by
    rw [List.append_nil, ← List.append_assoc]
    constructor
    · exact fun hx ↦ ⟨List.mem_append_left _ hx, hne x hx⟩
    · exact fun ⟨hx, hn⟩ ↦ (List.mem_append.mp hx).resolve_right hn
  have hso' : Sofar c σ' (bl ++ own ++ (ab ++ [])) tb st'.data.dmem :=
    hso.frees hR hsub hmem F' hlive hhole hL
  have hswap : ∀ x ∈ σ.live, x ∉ eb → x ∈ σ'.live := fun x hx hn ↦ (hlive x).mpr (.inl ⟨hx, hn⟩)
  have hsl : ∀ L : List Region, List.Sublist (L ++ bl ++ own ++ (ab ++ [])) (L ++ bl ++ own ++ (ab ++ eb)) := fun L ↦
    List.Sublist.append_left (List.Sublist.append_left (List.nil_sublist _) _) _
  have hdis : ∀ {L L' : List Region}, List.Sublist L L' → Disjoint L' → Disjoint L := fun hs hd ↦
    ⟨fun r hr ↦ hd.1 r (hs.subset hr), hd.2.sublist hs⟩
  have hE' : MergeEnv c i' s t yp p n bl own (ab ++ []) σ' tb st' := by
    refine hE.move ⟨hat, hdf, hsv, hso'⟩ (hE.site.frees hL hso hso' hsub (fun x hx ↦ ((hmem x).mp hx).1) F' hlive
      (hf 64 8 (by decide))) ⟨hR', hA'⟩ hf (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx))
      (fun b hb ↦ ?_) (hdis (hsl []) hE.disj) (hdis (hsl _) hE.objs.1)
    rw [List.append_nil] at hb
    have hb' : b ∈ own ++ (ab ++ eb) := by
      rw [← List.append_assoc]
      exact List.mem_append_left _ hb
    refine ⟨hswap b (hE.ownLive b hb').1 (hne b ?_), (hE.ownLive b hb').2⟩
    rw [List.append_assoc]
    exact List.mem_append_right _ hb
  have hra40 : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 := fun x hx ↦ by
    have hin : InRange c.ra SegRun.runBytes (c.ra + 40#64 + BitVec.ofNat 64 x) :=
      inRange_off (show 40 + x < 288 by omega)
    have hr : (c.ra, SegRun.runBytes) ∈ objRegions c := by simp [objRegions]
    exact keep _ (hso.obj_safe hL hr hin) fun ⟨b, hb, hb'⟩ ↦
      not_inRange_of_apart' (hso.objsLive _ hr b (hbσ b hb)) (hL.objs_noWrap _ hr) (hnw b hb) hin hb'
  obtain ⟨s', gs, w, g, ob, obl, hO, hl, hmg, hobj⟩ := h.model
  have hobj' := ObjsHeld.frees hL hso hR hsub hobj
    (fun x hx ↦ hlvσ x (List.mem_append_left _ (List.mem_append_left _ hx)))
    (fun x hx ↦ hne x (List.mem_append_left _ (List.mem_append_left _ hx))) F' hlive
  refine ⟨⟨hE', h.passE, h.kitOff, h.aEnd.agree (fun x hx ↦ hf 128 8 (by decide) x hx)
      (ho ab fun _ hx ↦ List.mem_append_right _ hx), h.held.agree fun u hu ↦ ?_, fun ob2 h24 ↦ ?_, h.room,
    s', gs, w, g, ob, obl, hO.move hf hra40 (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hkit
    (linksKept_of fun i hi ↦ keep _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)) fun ⟨b, h1, h2⟩ ↦
      not_inRange_of_apart' (hso.objsLive (c.ma, memBytes) (by simp [objRegions]) b (hbσ b h1))
        (hL.objs_noWrap (c.ma, memBytes) (by simp [objRegions])) (hnw b h1) (linksW_in hi) h2), hl, hmg,
    hobj'⟩, hfr⟩
  · have h0 := hf u 1 (by unfold OffE; omega) 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  · have e : ob2 = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans (hf.word hO.words.1 (by decide)).2)
    subst e
    exact hf.word (h.next ob2 hO.words.1) (by decide)

end

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st st1 : MachineState}
  {eb : List Region}

/-- **A call that frees the error's blocks `eb`** from its block `i`, whose callee's run is `hcall`'s: the return's cut
`B`, no error's block left, the callee-saved registers and the frame as at the call. -/
theorem EvM.freeCall [ObPin] (hL : Layout F.c) (hK : KitImage F.c) {i r : Nat} (h : EvM F (evB i r) eb l m mo g st)
    {S : SState} (hm : Match ((evB i r).envAt F.c.k g st.data) S st1.data) (hwr : writesWithin S scrLim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lab : Label}
    (hpc : Stop.Ok ((evB i r).envAt F.c.k g st.data) F.c.k st1 (.call lab r)) {B : Cut2} (hBi : B.i = r)
    (hBrs : B.rs = Serial.baseRs ++ [outR]) (hBal : B.aliases = [outAl]) {bd : List (Sym × Nat)}
    (hBbd : B.bounds = Serial.spillAligned ++ bd) (hbd : ∀ {env : Env},
      env.regions[0]? = some (F.c.R - 8#64, 2456) → ∀ q ∈ bd, (q.1.eval env).toNat < q.2)
    (hBat : ∀ {st' : MachineState}, At2 F.c.k F.c.m0 Serial.frameSize (Out F.c) NoH B (fun _ m' ↦
        m'.df = false ∧ (∀ q, calleeSaved q = true → reg m' q = reg st1.data q) ∧ ∃ (bl : List Region) (σ σ' : RtState)
          (tb : Option GPowHdr), RtPostFree F.c.rt (F.c.S + walkFrame) σ σ' (InRegions eb) st1.data m' ∧
          LiveSwap σ σ' eb [] ∧ HoleKept st1.data m' ∧
          EvMid F.c i F.s F.t F.yp F.p F.n F.j F.es' bl F.own F.ab eb σ tb l m mo
            { st with data := { st.data with dmem := st1.data.dmem } }) g st' F.c.rel →
      F.c.At r st' ∧ Saved F.c st'.data.dmem) {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] (evB i r) B 14 S Serial.writable clim [] = true)
    (hcov : ((evB i r).dirty ++ Serial.writable ++ clim).all (covered [] (exOf [] []) (evB i r) B) = true)
    (hcall : ∀ {σ : RtState} {lv : List Region} {tb : Option GPowHdr}, AtFree F.c σ lv eb tb st1.data →
      FreeRun F.c σ eb lab st1.data) {R : MachineState → Prop}
    (kB : ∀ st' : MachineState, EvM F B [] l m mo g st' →
      (∀ q, calleeSaved q = true → reg st'.data q = reg st1.data q) →
      (∀ u < 2448, st'.data.dmem.get? (F.c.R + BitVec.ofNat 64 u) = st1.data.dmem.get? (F.c.R + BitVec.ofNat 64 u)) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  have hrs : (evB i r).rs = Serial.baseRs ++ outR :: [] := rfl
  have hRg := regions_of h.base hrs
  have hA := h.at2
  have hreg0 : ((evB i r).regions g)[0]? = some (F.c.R - 8#64, 2456) := by rw [hRg]; rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨⟨bl, σ, tb, h1⟩, -, -, h176⟩ := h.leaf hL hrs hm hwr
  have hso1 : Sofar F.c σ (bl ++ F.own ++ (F.ab ++ eb)) tb st1.data.dmem := h1.env.base.sofar
  have henv1 : RunEnv F.c σ tb st1.data.dmem := h1.env.env.1
  have hrsp1 : rspOf st1.data = F.c.R - 8#64 := leaf_rsp hreg0 hm hrsp
  have hdf1 : st1.data.df = false := hm.df.trans h1.env.base.df
  have hsub : ∀ b ∈ eb, b ∈ bl ++ F.own ++ (F.ab ++ eb) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_right _ hb)
  have hbσ : ∀ b ∈ eb, b ∈ σ.live := fun b hb ↦ hso1.live_of_lv (hsub b hb)
  have hnw : ∀ b ∈ eb, NoWrap b.1 b.2 := fun b hb ↦ (hso1.apart.2.2 b (hbσ b hb)).2.1
  have hwrs : ∀ b ∈ eb, ∀ w ∈ wrs F.c, Apart w.1 w.2 b.1 b.2 := fun b hb w hw' ↦
    (List.pairwise_append.mp h1.env.objs.1.2).2.2 w
      (List.mem_append_left _ (List.mem_append_left _ (wrs_eq F.c ▸ hw'))) b (List.mem_append_right _ hb)
  have hout : ∀ q, InRegions eb q → Out F.c q := fun q ⟨b, hb, hin⟩ ↦
    out_of_apart hL (hnw b hb) (hwrs b hb) hin
  have hat : AtFree F.c σ (bl ++ F.own ++ (F.ab ++ eb)) eb tb st1.data := ⟨hso1, hsub, hrsp1, hdf1⟩
  -- output `j`'s window is a block of the function's
  obtain ⟨_, gs, _, gj, ob, _, hO, -⟩ := id h1.model
  have hj : F.j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  have h45 : g 45 = slot ob F.j := BitVec.eq_of_toNat_eq (h176.2.symm.trans hO.words.2.2.2.2.2)
  have hobl : (ob, outBytes * gs.length) ∈ F.own := hO.blocks.1
  have hobσ : (ob, outBytes * gs.length) ∈ σ.live := (h1.env.ownLive _ (List.mem_append_left _ hobl)).1
  have hin45 : ∀ x < 584, InRange ob (outBytes * gs.length) (g 45 + BitVec.ofNat 64 x) := fun x hx ↦ by
    rw [h45]
    exact slot_in hj (by unfold outBytes; omega)
  have hRS : cSteps.regions g = Top.baseRegions F.c ++ [(g 45, 584)] :=
    h.base.regions 2317 headRegs hw [outR] [outAl] [] [] [] 2339 [] [] []
  have happ : ∀ (q : Nat) (b : BitVec 64) (N : Nat), ((evB i r).envAt F.c.k g st.data).regions[q]? = some (b, N) →
      ∀ x < N, ¬ (σ.own (b + BitVec.ofNat 64 x) ∨
        scratch st1.data (F.c.S + walkFrame) (b + BitVec.ofNat 64 x) ∨ InRegions eb (b + BitVec.ofNat 64 x)) := by
    intro q b N hq x hx hh
    have hq' : (Top.baseRegions F.c ++ [(g 45, 584)])[q]? = some (b, N) :=
      (congrArg (·[q]?) hRg).symm.trans hq
    by_cases hwi : q ∈ wIdx
    · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact wIdx_lt q hwi)] at hq'
      refine not_out_of_wIdx hwi hq' hx ?_
      rcases hh with hh | hh | hh
      · exact hso1.out_of_own hh
      · exact hso1.out_of_calleeScratch hL hrsp1 hh
      · exact hout _ hh
    · obtain ⟨n1, n2⟩ := cSteps_ro hL hso1 henv1 h.base (fun x hx ↦ ⟨_, hobσ, hin45 x hx⟩) q b N
        (by rw [hRS]; exact hq') hwi x hx
      rcases hh with hh | hh | ⟨b0, hb0, hh⟩
      · exact n1 hh
      · exact n2 (scratchRet_of_scratch (scratch_callee hrsp1 hh))
      · by_cases hq13 : q < 13
        · rw [List.getElem?_append_left (by rw [baseRegions_length]; exact hq13)] at hq'
          have hbm := List.mem_of_getElem? hq'
          have hpos := (h1.env.ownLive b0 (List.mem_append_right _ (List.mem_append_right _ hb0))).2
          exact not_inRange_of_apart' (apart_base hL hso1 (hsub b0 hb0) (hbσ b0 hb0) hpos (hwrs b0 hb0) _ hbm)
            (hnw b0 hb0) (hL.noWrap _ hbm) hh (inRange_off0 hx)
        · rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length] at hq'
          have hq0 : q - 13 = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp hq').1
          rw [hq0] at hq'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 45, 584) = some (b, N) from hq'))
          exact not_inRange_of_apart' (h1.ebApart _ (List.mem_append_left _ (List.mem_append_right _ hobl)) b0 hb0)
            (hso1.apart.2.2 _ hobσ).2.1 (hnw b0 hb0) (hin45 x hx) hh
  have hcall' := hcall hat
  unfold FreeRun at hcall'
  refine (At2.callS (Stp := fun _ ↦ False) (B := B) (H' := NoH) (Pc := fun m1 ↦ m1 = st1.data)
    (Qc := fun m1 m' ↦ m'.df = false ∧ ∃ σ', RtPostFree F.c.rt (F.c.S + walkFrame) σ σ' (InRegions eb) m1 m' ∧
      LiveSwap σ σ' eb [] ∧ HoleKept m1 m')
    (P' := fun _ m' ↦ m'.df = false ∧ (∀ q, calleeSaved q = true → reg m' q = reg st1.data q) ∧
      ∃ (bl : List Region) (σ σ' : RtState) (tb : Option GPowHdr),
        RtPostFree F.c.rt (F.c.S + walkFrame) σ σ' (InRegions eb) st1.data m' ∧ LiveSwap σ σ' eb [] ∧
        HoleKept st1.data m' ∧ EvMid F.c i F.s F.t F.yp F.p F.n F.j F.es' bl F.own F.ab eb σ tb l m mo
          { st with data := { st.data with dmem := st1.data.dmem } })
    hA hm hpc (fun m1 e ↦ by subst e; exact hcall'.mono fun _ h' ↦ .inl h') rfl hBi (σ := []) (res := []) (resM := [])
    (p := 14) (lim := Serial.writable) (clim := clim) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (F.c.S + walkFrame) a ∨ InRegions eb a ∨ (st1.data.dmem.get? a).isNone)
    hok fun st2 ⟨hdf2, σ', hpost, hlive, hhole⟩ ↦ ?_).bind fun st2 h2 ↦ h2.elim (fun hA2 ↦ ?_) False.elim
  · rw [gC_nil]
    have hS : ∀ q, scratch st1.data (F.c.S + walkFrame) q → F.c.callStk q := fun _ hq ↦ F.c.callStk_of_scratch hrsp1 hq
    have h176b : WordAt st2.data.dmem (F.c.R + 176#64) 8 (g 45).toNat := WordAt.of_agree h176 fun x hx ↦ by
      have hin : InRange F.c.R 2448 (F.c.R + 176#64 + BitVec.ofNat 64 x) := inRange_off (show 176 + x < 2448 by omega)
      have hst := hso1.frame_stack (hso1.frame_hi hin)
      exact (Frame.of_postRel hpost fun _ h ↦ h).get_eq (hso1.rtPre.2.2.2.1 _ hst)
        (fun hq ↦ hso1.not_callStk hin (hS _ hq))
        (fun ⟨b, hb, hb'⟩ ↦ not_inRange_of_apart' (hso1.stackLive b (hbσ b hb)) (hnw b hb) hso1.stack_noWrap hb' hst)
        (hso1.stack_mapped hst)
    have hRr : B.regions g = Top.baseRegions F.c ++ [(g 45, 584)] := regions_of h.base (rest := [outR]) hBrs
    have hr0' : (B.envAt F.c.k g st2.data).regions[0]? = some (F.c.R - 8#64, 2456) := by
      show (B.regions g)[0]? = _
      rw [hRr]
      rfl
    have hb13' : (B.envAt F.c.k g st2.data).base 13 = g 45 :=
      Env.base_eq (n := 584) (show (B.regions g)[13]? = _ by rw [hRr]; rfl)
    have heff : CallEff ((evB i r).envAt F.c.k g st.data) (Out F.c) F.c.m0 B g 14 clim
        (fun a ↦ σ.own a ∨ scratch st1.data (F.c.S + walkFrame) a ∨ InRegions eb a ∨ (st1.data.dmem.get? a).isNone)
        st1.data st2.data F.c.rel :=
      CallEff.of_rt_free hpost hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
        (fun _ ha ↦ .inl (hso1.out_of_calleeScratch hL hrsp1 ha))
        (fun _ ⟨b, hb, hin⟩ ↦ hso1.lv_rel hL (hsub b hb) hin)
        (fun q b N hq x hx ↦ hk1 _ (hA.wf.mapped q b N hq x hx)) happ
    refine ⟨heff, (fun q hq ↦ by cases hq), fresh2_none (by rw [hBrs]; decide), fun q hq ↦ ?_, fun q hq ↦ ?_,
      fun a ha ↦ ?_, hdf2, hpost.1.1, bl, σ, σ', tb, hpost, hlive, hhole, h1⟩
    · rw [hBal] at hq
      obtain rfl : q = outAl := List.mem_singleton.mp hq
      show (B.envAt F.c.k g st2.data).load 0 (176 + 8) 8 = (B.envAt F.c.k g st2.data).base 13 + BitVec.ofInt 64 0
      rw [frame_load (Env.base_eq (n := 2456) hr0') h176b, hb13', ofNat_toNat',
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · rw [hBbd] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact spill_ok h.base hL hr0' (show (B.regions g)[10]? = _ by rw [hRr]; rfl)
          (show (B.regions g)[11]? = _ by rw [hRr]; rfl) q hq
      · exact hbd hr0' q hq
    · rcases ha with ha | ha
      · exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl) hcov
          (fun _ h ↦ h) a (.inl ha)).elim .inl fun h ↦ .inr (.inl h)
      · exact .inr (.inl ha)
  · -- past the call
    rw [gC_nil] at hA2
    obtain ⟨hat', hsv'⟩ := hBat hA2
    obtain ⟨hdf2, hsv, bl', σ1, σ', tb', hpost, hlive, hhole, h1'⟩ := hA2.p
    have hFr : Frame F.c.rt σ1 σ' F.c.callStk (InRegions eb) (F.c.virt st1.data.dmem) (F.c.virt st2.data.dmem) :=
      (Frame.of_postRel hpost fun _ h ↦ h).mono (fun _ hq ↦ F.c.callStk_of_scratch hrsp1 hq) fun _ hq ↦ hq
    obtain ⟨hE2, hfr⟩ := h1'.frees (i' := B.i) hL hK hFr hlive hhole (hBi ▸ hat') hdf2 hsv'
    refine kB st2 ⟨h.base, ⟨bl', σ', tb', hE2⟩, { hA2 with p := trivial }, ?_⟩ hsv hfr
    refine WordAt.of_agree h176 fun x hx ↦ ?_
    rw [BitVec.add_assoc, show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, ← BitVec.ofNat_add]
    exact hfr (176 + x) (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
