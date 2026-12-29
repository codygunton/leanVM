module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStorePart
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemErrBackDef
public import NativeRustcX64.LayerRead.Glue

/-!
# The merge's events in `segments::run` (x86-64): the state after a call on the `Mem`

- `CallBack`: what a call on the `Mem` leaves: its blocks for new ones, the bytes `W` of a result written, an error's
  blocks `eb` live beside; `callBack_of_post` (`Mem::grow`, `Mem::link`), `callBack_of_err` (`Mem::conflict`,
  `Mem::spread`): from the callees' postconditions;
- `EvMid.callSplit`: the state inside an event as the `Mem` and the rest, and the state after a `CallBack`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt errBytes)

@[expose] public section

/-- **What a call on the `Mem` leaves**, from the machine `m` to `m'`: `MemBack` at the returned memory with the
result's bytes (`W`) put back (`d2`), the error's blocks `eb` among the blocks kept; `eb` live, apart from the `Mem`'s
new blocks, in no byte that was quiet before the call; the pool in place. -/
def CallBack [Host] (c : Ctx) (σ : RtState) (hm : MemHdrs) (x x' : Mem GPow) (tb : Option GPowHdr)
    (rest eb : List Region) (W : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr) (d2 : DataMem),
    MemBack c σ σ' hm hm' x x' tb tb' (rest ++ eb) m.dmem d2 ∧ (∀ q, ¬ W q → m'.dmem.get? q = d2.get? q) ∧
    Kept d2 m'.dmem ∧
    (∀ b ∈ eb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, MemQuiet c σ tb hm x m.dmem q → ¬ InRange b.1 b.2 q) ∧
    Disjoint (hm'.blocks x' ++ eb) ∧
    RtPostRel c.rt (c.S + walkFrame) σ σ' (fun q ↦ MemW c.ma hm x q ∨ W q ∨ TableMem tb' q) (InRegions (hm.blocks x))
      m m' ∧
    (SiteIn c σ tb (hm.blocks x ++ rest) m.dmem → SiteIn c σ' tb' (rest ++ (hm'.blocks x' ++ eb)) m'.dmem)

/-- **The frame agrees off a call's result**, the 104 bytes at `R + 1024`. -/
def FrameC [Host] (c : Ctx) (d d' : DataMem) : Prop :=
  ∀ o k, o + k ≤ 2448 → (o + k ≤ 1024 ∨ 1128 ≤ o) → AgreeAt d d' (c.R + BitVec.ofNat 64 o) k

end

public section

theorem FrameC.frameE [Host] {c : Ctx} {d d' : DataMem} (h : FrameC c d d') : FrameE c d d' := fun o k ho ↦ by
  unfold OffE at ho
  exact h o k (by omega) (by omega)

variable [Host] {c : Ctx} {σ σ' : RtState} {hm hm' : MemHdrs} {x x' : Mem GPow} {tb tb' : Option GPowHdr}
  {rest eb : List Region} {m m' : MachineData}

/-- **`Mem::grow` and `Mem::link`**: a call without a result. -/
theorem callBack_of_post (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem)
    (henv : RunEnv c σ tb m.dmem) (hrsp : rspOf m = c.R - 8#64) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (fun _ ↦ False) [] (fun _ _ ↦ True) m m')
    (hh : HoleKept m m') : CallBack c σ hm x x' tb rest [] (fun _ ↦ False) m m' := by
  obtain ⟨hdf, σ', hm', tb', hB, hrt⟩ := memBack hL hso hrsp htb0 hrest hP hh
  refine ⟨hdf, σ', hm', tb', m'.dmem, by rw [List.append_nil]; exact hB, fun _ _ ↦ rfl, Kept.refl _,
    fun b hb ↦ absurd hb List.not_mem_nil, ?_, hrt, fun hs ↦ by rw [List.append_nil]; exact hB.site henv hs⟩
  rw [List.append_nil]
  exact ⟨fun r hr ↦ hB.held.disj.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hB.held.disj.2).2⟩

/-- **`Mem::conflict` and `Mem::spread`**: a call that writes a result at `R + 1024`. -/
theorem callBack_of_err (hL : Layout c) {ret : MemHdrs → MachineData → Prop}
    (hso : Sofar c σ (hm.blocks x ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (hes : hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8))
    (hrsp : rspOf m = c.R - 8#64) (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ hm.blocks x)
    (heb : ∀ hm', ret hm' m' → eb.length ≤ 1 ∧ ∀ b ∈ eb, b ∉ hm'.blocks x')
    (hP : MemCallPost c.rt (c.S + walkFrame) σ c.ma hm x tb x' (InRange (c.R + 1024#64) errBytes) eb ret m m')
    (hh : HoleKept m m') :
    CallBack c σ hm x x' tb rest eb (InRange (c.R + 1024#64) errBytes) m m' ∧ ∃ hm', ret hm' m' := by
  obtain ⟨hdf, σ', hm', tb', d2, h1, h2, -, h4, h5, h6, hs, h7, h8⟩ :=
    memErrBack hL hso henv hes hrsp htb0 hrest heb hP hh
  exact ⟨⟨hdf, σ', hm', tb', d2, h1, h2, h4, h5, h6, h8, hs⟩, hm', h7⟩

/-- A frame byte off the result's words is not the result's. -/
theorem off_result {c : Ctx} {o k i : Nat} (h1 : o + k ≤ 2448) (ho : o + k ≤ 1024 ∨ 1128 ≤ o) (hi : i < k) :
    ¬ InRange (c.R + 1024#64) errBytes (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h ↦ by
  obtain ⟨u, hu, e⟩ := inRange_shift (a := c.R) (o := 1024) h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
  have hu' : u < 104 := hu
  have := ofNat64_inj (by omega) (by omega) (add_left_cancel e)
  omega

variable {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab rs : List Region} {l : List Event} {mc mo : Mem GPow}
  {st : MachineState}

/-- **The blocks after a call on the `Mem`**: its new ones, the others and the error's, apart, live and not empty. -/
theorem MergeEnv.callDisj (hL : Layout c) (hE : MergeEnv c i s t yp p n (hm.blocks x ++ rs) own ab σ tb st)
    (hso : Sofar c σ (hm.blocks x ++ (rs ++ (own ++ ab))) tb st.data.dmem)
    (hne : ∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks x) {d2 : DataMem}
    (hB : MemBack c σ σ' hm hm' x x' tb tb' ((rs ++ (own ++ ab)) ++ eb) st.data.dmem d2)
    (heb : ∀ b ∈ eb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, MemQuiet c σ tb hm x st.data.dmem q → ¬ InRange b.1 b.2 q)
    (hdE : Disjoint (hm'.blocks x' ++ eb)) :
    Disjoint (hm'.blocks x' ++ rs ++ own ++ (ab ++ eb)) ∧
      ∀ b ∈ hm'.blocks x' ++ rs ++ own ++ (ab ++ eb), b ∈ σ'.live := by
  have hlv : ∀ b ∈ hm'.blocks x' ++ ((rs ++ (own ++ ab)) ++ eb), b ∈ σ'.live := fun b hb ↦
    hB.after.live_of_lv (by simp only [List.mem_append] at hb ⊢; tauto)
  have hnw : ∀ b ∈ hm'.blocks x' ++ ((rs ++ (own ++ ab)) ++ eb), NoWrap b.1 b.2 ∧ 0 < b.2 := fun b hb ↦
    ⟨(hB.after.apart.2.2 b (hlv b hb)).2.1, (hB.after.apart.2.2 b (hlv b hb)).2.2.2.2.1⟩
  have e : hm'.blocks x' ++ rs ++ own ++ (ab ++ eb) = hm'.blocks x' ++ ((rs ++ (own ++ ab)) ++ eb) := by
    simp only [List.append_assoc]
  rw [e]
  refine ⟨⟨fun b hb ↦ (hnw b hb).1, List.pairwise_append.mpr ⟨(List.pairwise_append.mp hdE.2).1,
    List.pairwise_append.mpr ⟨?_, (List.pairwise_append.mp hdE.2).2.1, fun a ha b hb ↦ ?_⟩, fun a ha b hb ↦ ?_⟩⟩, hlv⟩
  · have h := hE.disj.2
    simp only [List.append_assoc] at h
    exact (List.pairwise_append.mp h).2.1
  · exact apart_of_inRange (hnw a (List.mem_append_right _ (List.mem_append_left _ ha))).2 (heb b hb).2.1
      fun q h1 h2 ↦ (heb b hb).2.2 q (quiet_live hL hso ha (hne a ha) h1) h2
  · rcases List.mem_append.mp hb with hb | hb
    · exact apart_of_inRange (hnw a (List.mem_append_left _ ha)).2
        (hnw b (List.mem_append_right _ (List.mem_append_left _ hb))).2 fun q h1 h2 ↦
          hB.new a ha q (quiet_live hL hso hb (hne b hb) h2) h1
    · exact (List.pairwise_append.mp hdE.2).2.2 a ha b hb

/-- **`MergeEnv` after a call on the `Mem`**: the `Mem`'s new blocks for the old, an error's `eb` among the extra ones;
every block live. `hap`: the frame and the objects' ranges apart. -/
theorem MergeEnv.callBack (hL : Layout c) (hE : MergeEnv c i s t yp p n (hm.blocks x ++ rs) own ab σ tb st)
    (hso : Sofar c σ (hm.blocks x ++ (rs ++ (own ++ ab))) tb st.data.dmem)
    (hne : ∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks x) {d2 : DataMem} {i' : Nat} {st' : MachineState}
    (hB : MemBack c σ σ' hm hm' x x' tb tb' ((rs ++ (own ++ ab)) ++ eb) st.data.dmem d2)
    (hoff : ∀ q, ¬ InRange (c.R + 1024#64) errBytes q → st'.data.dmem.get? q = d2.get? q)
    (hk2 : Kept d2 st'.data.dmem)
    (heb : ∀ b ∈ eb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, MemQuiet c σ tb hm x st.data.dmem q → ¬ InRange b.1 b.2 q)
    (hdE : Disjoint (hm'.blocks x' ++ eb))
    (hsite : SiteIn c σ tb (hm.blocks x ++ (rs ++ (own ++ ab))) st.data.dmem →
      SiteIn c σ' tb' ((rs ++ (own ++ ab)) ++ (hm'.blocks x' ++ eb)) st'.data.dmem)
    (hat : c.At i' st') (hdf : st'.data.df = false) (hsv : Saved c st'.data.dmem)
    (henv' : RunEnv c σ' tb' st'.data.dmem ∧ ArgsEnv c σ' st'.data.dmem)
    (hf : FrameE c st.data.dmem st'.data.dmem)
    (ho : ∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q) :
    MergeEnv c i' s t yp p n (hm'.blocks x' ++ rs) own (ab ++ eb) σ' tb' st' ∧
      ∀ b ∈ hm'.blocks x' ++ rs ++ own ++ (ab ++ eb), b ∈ σ'.live := by
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hoE : 1024 + errBytes ≤ 2440 := by decide
  have hso2 := hB.after
  -- the blocks
  obtain ⟨hd', hlv⟩ := hE.callDisj hL hso hne hB heb hdE
  have hso3 : Sofar c σ' (hm'.blocks x' ++ rs ++ own ++ (ab ++ eb)) tb' st'.data.dmem :=
    Sofar.congr (hso2.write (fun q hq ↦ .inl (slot_scratch hso hoE hq)) hoff hk2) fun b ↦ by
      simp only [List.mem_append]
      tauto
  have hpos : ∀ b ∈ hm'.blocks x' ++ rs ++ own ++ (ab ++ eb), 0 < b.2 := fun b hb ↦
    (hso3.apart.2.2 b (hlv b hb)).2.2.2.2.1
  have hobj5 : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)], ∀ b ∈ hm'.blocks x' ++ rs ++ own ++ (ab ++ eb), Apart r.1 r.2 b.1 b.2 := fun r hr b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr
    · exact apart_of_inRange (show 0 < 2456 by decide) (hpos b hb) fun q h1 h2 ↦
        (hso3.live_safe (hlv b hb) h2).2 (hso3.frame_stack h1)
    · exact hso3.objsLive r (by simpa [objRegions] using hr) b (hlv b hb)
  have hob : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes),
      (c.la, 24)] ++ (hm'.blocks x' ++ rs) ++ own ++ (ab ++ eb)) := by
    have e : [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, SegRun.runBytes), (c.la, 24)] ++
        (hm'.blocks x' ++ rs) ++ own ++ (ab ++ eb) = [(c.R - 8#64, 2456), (c.res, walkResBytes),
        (c.ma, memBytes), (c.ra, SegRun.runBytes), (c.la, 24)] ++
        (hm'.blocks x' ++ rs ++ own ++ (ab ++ eb)) := by
      simp only [List.append_assoc]
    rw [e]
    exact ⟨fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ hap.1 r (List.mem_append_left _ h)) fun h ↦ hd'.1 r h,
      List.pairwise_append.mpr ⟨(List.pairwise_append.mp hap.2).1, hd'.2, hobj5⟩⟩
  refine ⟨hE.move ⟨hat, hdf, hsv, hso3⟩ ((hsite (hE.site.sub fun b hb ↦ ?_)).sub fun b hb ↦ ?_) henv' hf
    (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) (fun b hb ↦ ?_) hd' hob, hlv⟩
  · simp only [List.mem_append] at hb ⊢
    tauto
  · simp only [List.mem_append] at hb ⊢
    tauto
  · have hb' : b ∈ hm'.blocks x' ++ rs ++ own ++ (ab ++ eb) := by
      rw [List.append_assoc (hm'.blocks x' ++ rs)]
      exact List.mem_append_right _ hb
    exact ⟨hlv b hb', hpos b hb'⟩

/-- **The state inside an event as the `Mem` and the rest**: the `Mem`'s headers `hm`, the other objects' blocks `rs`;
and the state after a call on the `Mem` (`CallBack`'s parts), an error's blocks `eb` beside, at the memory `mo'` the
callee left. -/
theorem EvMid.callSplit [ObPin] (hL : Layout c) (hK : KitImage c)
    (h : EvMid c i s t yp p n j es' bl own ab [] σ tb l mc mo st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless mo) ++ rs ∧
      MemHeld σ st.data.dmem c.ma hm (gless mo) tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) ∧
      Sofar c σ (hm.blocks (gless mo) ++ (rs ++ (own ++ ab))) tb st.data.dmem ∧
      (∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks (gless mo)) ∧
      ∀ {i' : Nat} {σ' : RtState} {hm' : MemHdrs} {tb' : Option GPowHdr} {mo' : Mem GPow} {eb : List Region}
        {d2 : DataMem} {st' : MachineState},
        MemBack c σ σ' hm hm' (gless mo) (gless mo') tb tb' ((rs ++ (own ++ ab)) ++ eb) st.data.dmem d2 →
        (∀ q, ¬ InRange (c.R + 1024#64) errBytes q → st'.data.dmem.get? q = d2.get? q) → Kept d2 st'.data.dmem →
        (∀ b ∈ eb, b ∈ σ'.live ∧ 0 < b.2 ∧
          ∀ q, MemQuiet c σ tb hm (gless mo) st.data.dmem q → ¬ InRange b.1 b.2 q) →
        Disjoint (hm'.blocks (gless mo') ++ eb) →
        (SiteIn c σ tb (hm.blocks (gless mo) ++ (rs ++ (own ++ ab))) st.data.dmem →
          SiteIn c σ' tb' ((rs ++ (own ++ ab)) ++ (hm'.blocks (gless mo') ++ eb)) st'.data.dmem) →
        c.At i' st' → st'.data.df = false → Saved c st'.data.dmem →
        EvMid c i' s t yp p n j es' (hm'.blocks (gless mo') ++ rs) own ab eb σ' tb' l mc mo' st' ∧
          FrameC c st.data.dmem st'.data.dmem ∧
          ∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hE := h.env
  rw [List.append_nil] at hE
  obtain ⟨s', gs, w, g, ob, obl, hO, hl, hmg, hobj⟩ := h.model
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hH5 := (List.pairwise_append.mp hap.2).1
  simp only [List.pairwise_cons] at hH5
  have hra : Apart c.ma memBytes c.ra SegRun.runBytes := hH5.2.2.1 (c.ra, SegRun.runBytes) (by simp)
  have hla : Apart c.ma memBytes c.la 24 := hH5.2.2.1 (c.la, 24) (by simp)
  have hdA := (List.append_assoc bl own ab) ▸ hE.disj
  have hdb : Disjoint bl := ⟨fun r hr ↦ hdA.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp hdA.2).1⟩
  obtain ⟨hm, rs, hbl, hrs, hM, hes, hback⟩ := hobj.split hL hra hla hdb
  have hso : Sofar c σ (hm.blocks (gless mo) ++ (rs ++ (own ++ ab))) tb st.data.dmem := by
    have h' := hE.base.sofar
    rw [hbl] at h'
    simpa only [List.append_assoc] using h'
  have hne : ∀ b ∈ rs ++ (own ++ ab), b ∉ hm.blocks (gless mo) := fun b hb hbx ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact hrs b hb hbx
    have h1 := (List.pairwise_append.mp hdA.2).2.2 b (hbl ▸ List.mem_append_left _ hbx) b hb
    have h2 := (hE.ownLive b hb).2
    unfold Apart at h1
    omega
  refine ⟨hm, rs, hbl, hM, hes, hso, hne, ?_⟩
  intro i' σ' hm' tb' mo' eb d2 st' hB hoff hk2 heb hdE hsite hat hdf hsv
  subst hbl
  obtain ⟨hR, hA⟩ := hE.env
  -- off the call's stack the returned memory is `d2`
  have hoE : 1024 + errBytes ≤ 2440 := by decide
  have hoff' : ∀ q, ¬ scratchRet c.m0 (c.S + segRunFrame) q → st'.data.dmem.get? q = d2.get? q := fun q hq ↦
    hoff q fun hin ↦ hq (scratchRet_of_scratch (slot_scratch hso hoE hin))
  have hqt : ∀ q, MemQuiet c σ tb hm (gless mo) st.data.dmem q → ¬ scratchRet c.m0 (c.S + segRunFrame) q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ (hoff' q h2).trans (hB.quiet q h1).1
  have hfc : FrameC c st.data.dmem st'.data.dmem := fun o k h1 ho x hx ↦
    (hoff _ (off_result h1 ho hx)).trans
      (hB.quiet _ (quiet_frame hL hso hR (inRange_off (show o + x < 2448 by omega)))).1
  have hf := hfc.frameE
  have hra40 : AgreeAt st.data.dmem st'.data.dmem (c.ra + 40#64) 8 := fun x hx ↦ by
    have hin : InRange c.ra SegRun.runBytes (c.ra + 40#64 + BitVec.ofNat 64 x) :=
      inRange_off (show 40 + x < 288 by omega)
    exact hqt _ (quiet_obj hL hso (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) hra hin)
      (hso.obj_safe hL (r := (c.ra, SegRun.runBytes)) (by simp [objRegions]) hin).2
  have ho : ∀ l : List Region, l ⊆ own ++ ab → ∀ q, InRegions l q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun l hl q ⟨r, hr, hin⟩ ↦
    hqt q (quiet_live hL hso (List.mem_append_right _ (hl hr)) (hne r (List.mem_append_right _ (hl hr))) hin)
      (hso.live_safe (hE.ownLive r (hl hr)).1 hin).2
  have hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hqt q (quiet_ro hso (hK q hq)) (hR.kit_safe hq).2
  -- the callees' environment
  have hR2 := RunEnv.memBack hso hK hR hB
  have hA2 := ArgsEnv.memBack hso hA hB
  have hso2 := hB.after
  have henv' : RunEnv c σ' tb' st'.data.dmem ∧ ArgsEnv c σ' st'.data.dmem :=
    ⟨hR2.agree (fun q hq ↦ hk2 q (hR2.mapped hq)) fun q hq ↦ hoff' q (RunFoot.safe hL hso2 hR2 hq).2,
      hA2.agree fun q hq ↦ hoff' q (ArgsFoot.safe hA2 hq).2⟩
  obtain ⟨hE', hlv⟩ := hE.callBack hL hso hne hB hoff hk2 heb hdE hsite hat hdf hsv henv' hf ho
  -- the objects
  have hB' : MemBack c σ σ' hm hm' (gless mo) (gless mo') tb tb' (rs ++ ((own ++ ab) ++ eb)) st.data.dmem d2 := by
    rw [← List.append_assoc]
    exact hB
  have hob2 := hback (ex := own ++ ab) hso hB'
  refine ⟨⟨hE', h.passE, h.kitOff, h.aEnd.agree (fun x hx ↦ hf 128 8 (by decide) x hx)
      (ho ab fun _ hx ↦ List.mem_append_right _ hx), h.held.agree fun u hu ↦ ?_, fun ob2 h24 ↦ ?_, h.room,
    s', gs, w, g, ob, obl, hO.move hf hra40 (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hkit
      ((hB.linksKept hM).trans (linksKept_of fun i hi ↦ hoff' _ (hso2.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)).2)), hl, hmg,
    hob2.agree fun q hq ↦ hoff' q (ObjsFoot.safe hL hso2 hR2 hob2
      (fun r hr ↦ hlv r (List.mem_append_left _ (List.mem_append_left _ hr))) hq).2⟩, hfc, ho⟩
  · have h0 := hf u 1 (by unfold OffE; omega) 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  · have e : ob2 = ob := BitVec.eq_of_toNat_eq (h24.2.symm.trans (hf.word hO.words.1 (by decide)).2)
    subst e
    exact hf.word (h.next ob2 hO.words.1) (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
