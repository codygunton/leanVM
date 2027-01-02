module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Ready
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunDisp
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.JobBytes
public import ProverX64V3Clmul.Runtime.DispKit.SiteCert
public import ProverAsm.Contract.Prove.ImageAll
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunVec
import ProverAsm.Heavy

/-!
# A dispatch site of `open` from the run (x86-64)

For a site `K` of the dispatch kit with `open`'s frame:

- `RoB`: a byte that the call only reads, of the witness (`RoB.of_rd`) or of the linked file (`RoB.of_img`, by `ImgFree`); the run keeps it (`ORun.ro_get`);
- `ORun.headInv`, `ORun.openPre`: what the kit asks of the head;
- `SiteByte`: what a byte of a job is at the head; `site_block`, `site_ours`, `site_frame`, `site_ro` give it; `SiteByte.pub`, `SiteByte.off`, `SiteByte.fixed` are what the pool's contract asks of it at `drain`'s call.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.Prove (Used used_shared used_poolBytes eq_add_of_inRange inRange_of_lt not_unm_of_isSome gotApart_one)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **No byte that the linked file fixes is one that the pool or its threads use.** -/
def ImgFree [Kraken.Labels] (c : OCall) : Prop := ∀ q, InRegions proveImageAll.fixed q → ¬Used c.X c.lines c.m0.dmem q

/-- **A byte that the call only reads**, and that no thread uses. -/
structure RoB [Kraken.Labels] (c : OCall) (q : BitVec 64) : Prop where
  map : (c.m0.dmem.get? q).isSome
  stk : ¬scratchRet c.m0 c.N q
  wr : ¬Wr c q
  prov : ¬Prov c q
  used : ¬Used c.X c.lines c.m0.dmem q
  got : GotApart q 1

/-- **The site's numbers fit the function**: its frame, which may reach up to the arguments on the stack (`920` bytes) for a site whose code reads them before its end, its slots in it, and its vtable in the file. -/
structure SiteFit [Kraken.Labels] (K : DispSite) : Prop where
  fsz : 840 ≤ K.fsz ∧ K.fsz ≤ 920
  slots : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 840
  vt : (K.vt, vtableCall, K.tramp) ∈ proveImageAll.slots
  vtN : NoWrap (addrOf K.vt) (vtableCall + 8)

/-- **A byte of a job at the head**, in the state `d` of the run: none that the pool or its threads use, none of the runtime's or of its GOT slots, data memory, off what the dispatch's own code writes, and
off the callees' stack. -/
structure SiteByte [Host] (K : DispSite) (c : OCall) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  used : ¬Used c.X lines d.dmem q
  own : ¬σc.own q
  map : (d.dmem.get? q).isSome
  got : GotApart q 1
  disp : ¬(DispW K c.dc d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q)
  stack : openK.Stk c.dc q → c.l.toNat + 16 ≤ q.toNat

end

public section

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {q : BitVec 64} {K : DispSite}

omit [Kraken.Labels] in
/-- A byte of the image's fixed part is none of its statics. -/
theorem img_notStatics [Kraken.Labels] (hl : ProverAsm.Contract.Prove.EntryImage.LinkOk proveImageAll) (hq : InRegions proveImageAll.fixed q) : ¬ProverX64V3Clmul.Runtime.Statics q := fun hs ↦ by
  obtain ⟨r, hr, hin⟩ := hq
  have hstat : ∀ l ∈ proveImageAll.statics, ¬InRange (addrOf l.1) l.2 q := fun l h hx ↦ hl.off _ hr (addrOf l.1, l.2) (List.mem_map.mpr ⟨l, h, rfl⟩) q hin hx
  have hready : ∀ l ∈ ProverAsm.Contract.Prove.EntryImage.readyStatics, ¬InRange (addrOf l.1) l.2 q := fun l h ↦ hstat l (ProverAsm.Contract.Prove.EntryImage.proveImageAll_statics.statics l h)
  rcases hs with hx | hx | hx
  · exact hready (topologyLabel, 24) (by decide +kernel) (Nat.lt_of_lt_of_le hx (show topoBytes ≤ 24 by decide))
  · exact hready (poolLabel, 16) (by decide +kernel) (Nat.lt_of_lt_of_le hx (show poolStaticBytes ≤ 16 by decide))
  · exact hready (globalPanicCountLabel, 8) (by decide +kernel) hx

/-- A byte of the witness. -/
theorem RoB.of_rd (he : OEntry c) (hm : ∀ q, c.Rd q → (c.m0.dmem.get? q).isSome) (h : c.Rd q) : RoB c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.rd q h
  exact ⟨hm q h, h2, he.rd_notWr h, he.rd_notProv h (hm q h), fun h ↦ h6 (used_shared h), h7⟩

/-- A byte of the linked file. -/
theorem RoB.of_img (he : OEntry c) (hf : ImgFree c) (hq : InRegions proveImageAll.fixed q) : RoB c q := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := he.image.2 q hq
  refine ⟨o1, o3, ?_, ?_, hf q hq, ?_⟩
  · rintro (h' | h' | h' | h')
    · exact o3 (scratch_ret h')
    · exact o4 (inObjs_rs (out_rs h'))
    · exact o5 h'
    · exact o7 h'
  · rintro (h' | h' | h' | h')
    · exact o2 h'
    · exact not_unm_of_isSome o1 h'
    · exact o7 (.inr (.inr h'))
    · exact takes_off o6 o4 h'
  · obtain ⟨r, hr, hin⟩ := hq
    exact gotApart_one (he.link.got _ (List.mem_append_left _ hr)) hin

/-- **The run keeps what the call only reads.** -/
theorem ORun.ro_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : RoB c q) : d.dmem.get? q = c.m0.dmem.get? q ∧ ¬σc.own q ∧ ¬Used c.X lines d.dmem q := by
  have hG : ¬Given c q := fun h' ↦ hq.prov (.inr (.inr h'))
  have e := h.frame.get_eq (fun h ↦ hq.prov (.inl h)) hq.wr hG hq.map
  refine ⟨e, fun ho ↦ hq.prov (h.born (.inl ho)), fun hs ↦ ?_⟩
  rcases hs with (h' | h' | ⟨i, hi, hin⟩) | h' | h' | h'
  · exact hq.used (.inl (Disp.W_since (lines := c.lines) (h.started he) (.inl h')))
  · exact hq.used (.inl (.inr (.inl h')))
  · exact hq.prov (h.linesFrom i hi q hin)
  · exact hq.used (.inr (.inl h'))
  · exact hq.used (.inr (.inr (.inl h')))
  · exact hq.used (.inr (.inr (.inr (Disp.work_since (h.started he) h'))))

/-! ## The head -/

omit [Kraken.Labels] in
/-- The kit's shared bytes are used bytes. -/
theorem shared_used {c : OCall} {lines : Nat → BitVec 64 × Nat} {d : DataMem} [Kraken.Labels] (h : c.dc.X.Shared lines d q) : Used c.X lines d q := by
  rcases h with (h | h | h) | h
  · exact .inl (.inl ⟨h.1, .inl h.2⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (.inl h)

theorem fixed_disp {d : DataMem} (h : c.dc.X.Fixed d q) : c.X.Fixed d q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- A byte of the arguments on the stack. -/
theorem RoB.of_arg (he : OEntry c) (h : InRange c.argP 24 q) : RoB c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := he.facts.args q h
  have hns : ¬scratchRet c.m0 c.N q := fun hs ↦ by
    have ht := he.facts.argsTop
    have hr := he.rsp_toNat
    rw [he.stack_iff] at hs
    have e : c.argP.toNat = (rspOf c.m0).toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ 8 (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at h
    omega
  refine ⟨he.args_mapped h, hns, fun hw ↦ ?_, he.args_notProv h, fun hu ↦ h5 (used_shared hu), h6⟩
  rcases hw with hw | hw | hw | hw
  · exact hns (scratch_ret hw)
  · exact h2 (inObjs_rs (out_rs hw))
  · exact h3 hw
  · exact h5 (.inl hw)

theorem SiteFit.frameOk (hK : SiteFit K) (he : OEntry c) : FrameOk K c.dc := by
  have h := he.frameOk.1
  have e := hK.fsz
  have e' := he.l_ok.2
  have e2 : c.dc.base.toNat = c.l.toNat := rfl
  exact ⟨h.S8, h.lo, by have := he.facts.argsTop; omega, by omega, h.al⟩

/-- The site's stack below the frame's end is the function's. -/
theorem SiteFit.stk_low (hK : SiteFit K) (he : OEntry c) (h : K.Stk c.dc q) (hq : q.toNat < c.l.toNat + 840) : openK.Stk c.dc q := by
  rw [(hK.frameOk he).stk_iff] at h
  rw [he.frameOk.1.stk_iff]
  exact ⟨h.1, hq⟩

/-- **The site's stack** is the call's, or its arguments. -/
theorem SiteFit.stk_ret (hK : SiteFit K) (he : OEntry c) (h : K.Stk c.dc q) : scratchRet c.m0 c.N q ∨ InRange c.argP 24 q := by
  have hf := hK.fsz
  have ht := he.facts.argsTop
  have hr := he.rsp_toNat
  have hl := he.l_ok.2
  have e : c.argP.toNat = (rspOf c.m0).toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ 8 (by omega)
  rw [(hK.frameOk he).stk_iff, show c.dc.lo = c.lo from rfl, show c.dc.base.toNat = c.l.toNat from rfl] at h
  rw [he.stack_iff, ProverX64V3Clmul.Runtime.inRange_iff (by omega), e]
  omega

/-- **No byte of the site's stack** is one of the dispatches' shared bytes, or one that the runtime could hand out. -/
theorem ORun.site_stk (h : ORun c lines bl sp' pf' pv σc d) (hK : SiteFit K) (he : OEntry c) (hq : K.Stk c.dc q) : ¬c.X.Shared lines d.dmem q ∧ ¬Born σc d.dmem q :=
  (hK.stk_ret he hq).elim (fun hs ↦ ⟨h.stackX q (.inl hs), h.fix_off he (.inl hs)⟩) fun hs ↦ ⟨h.argsX q hs, fun hb ↦ he.args_notProv hs (h.born hb)⟩

/-- A byte of the site's stack is data memory, and none of a GOT slot. -/
theorem ORun.site_stkMap (h : ORun c lines bl sp' pf' pv σc d) (hK : SiteFit K) (he : OEntry c) (hq : K.Stk c.dc q) : (d.dmem.get? q).isSome :=
  Option.isSome_iff_ne_none.mpr fun e ↦ (h.site_stk hK he hq).2 (.inr (by rw [e]; rfl))

theorem SiteFit.vtRo (hK : SiteFit K) (he : OEntry c) (hf : ImgFree c) (hq : InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q) : RoB c q :=
  .of_img he hf ⟨(addrOf K.vt + BitVec.ofNat 64 vtableCall, 8), List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hK.vt, rfl⟩))), hq⟩

/-- The vtable's slot is none of the site's stack. -/
theorem SiteFit.vt_stk (hK : SiteFit K) (he : OEntry c) (hq : InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q) : ¬K.Stk c.dc q := fun hs ↦ by
  have hr : InRegions proveImageAll.fixed q := ⟨(addrOf K.vt + BitVec.ofNat 64 vtableCall, 8), List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hK.vt, rfl⟩))), hq⟩
  exact (hK.stk_ret he hs).elim (he.image.2 q hr).2.2.1 fun h ↦ (he.facts.args q h).2.2.2.2.2.2 hr

/-- **The kit's context at the head of a site**, from the run. -/
theorem ORun.headInv (hK : SiteFit K) (he : OEntry c) (hf : ImgFree c) (h : ORun c lines bl sp' pf' pv σc d) : HeadInv K c.dc σc lines d := by
  have hdisp := h.disp
  have hvt := fun i (hi : i < 8) ↦ hK.vtRo he hf (inRange_of_lt (addrOf K.vt + BitVec.ofNat 64 vtableCall) hi)
  refine ⟨hK.frameOk he, fun q hq ↦ h.site_stkMap hK he hq, fun q hq hs ↦ (h.site_stk hK he hq).1 (used_shared (shared_used hs)), fun q hq ho ↦ (h.site_stk hK he hq).2 (.inl ho),
    fun l hl i hi hq ↦ (hK.stk_ret he hq).elim (h.got_off he hl hi).1 fun hs ↦ (he.facts.args _ hs).2.2.2.2.2.1 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _), h.frame.rtAt, hdisp.pub, hdisp.pool, hdisp.tls, fun q hs ↦ hdisp.own q (used_shared (shared_used hs)), fun q hs ↦ hdisp.mapped q (used_shared (shared_used hs)),
    fun i hi q hq hx ↦ hdisp.linesApart i hi q hq (fixed_disp hx), ⟨?_, fun i hi ↦ ⟨fun hs ↦ hK.vt_stk he (inRange_of_lt _ hi) hs, fun hs ↦ (h.ro_get he (hvt i hi)).2.2 (shared_used hs)⟩⟩⟩
  have hw := he.image.1.slot _ hK.vt
  exact ⟨hw.of_agree fun i hi ↦ (h.ro_get he (hvt i hi)).1, hK.vtN⟩

/-- **What an opened dispatch asks of the head.** -/
theorem ORun.openPre (hK : SiteFit K) (he : OEntry c) (hf : ImgFree c) (h : ORun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) (hr : rspOf d = c.l + 16#64) : OpenPre K c.dc σc lines d := by
  have hdisp := h.disp
  have hthere := h.there he hT
  have hfr := hK.frameOk he
  have hfs := hK.fsz
  have hst : ∀ {q}, K.Stk c.dc q → ¬c.X.Shared lines d.dmem q := fun hq ↦ (h.site_stk hK he hq).1
  have hscr : ∀ q, scratchRet d (c.dc.S + 8) q → K.Stk c.dc q := fun q hq ↦ by
    have hq := (head_scratchRet hfr hr).mp hq
    have hlo := hfr.lo
    rw [hfr.stk_iff]
    omega
  have hrt : RtPre c.rt (c.dc.S + 8) σc d := by
    have I := h.headInv hK he hf
    obtain ⟨hinv, hla, hgs⟩ := I.rt
    have hlo := hfr.lo
    have htop := hfr.top
    have hS8 := hfr.S8
    have e : (rspOf d).toNat = c.dc.base.toNat + 16 := by rw [hr]; exact NativeRustcX64.Sym.toNat_add_ofNat c.dc.base 16 (by omega)
    have hal := hfr.al
    have e1 : (rspOf d - BitVec.ofNat 64 (c.dc.S + 8)).toNat = (rspOf d).toNat - (c.dc.S + 8) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
    refine ⟨⟨by rw [e]; omega, by rw [e]; omega, fun i hi ↦ I.stkMapped _ (hscr _ ?_)⟩, hinv, hla, fun q hq ↦ I.stkOwn q (hscr q hq), hgs, fun l hl i hi hq ↦ I.stkGot l hl i hi (hscr _ hq)⟩
    exact inRange_of_lt _ (by omega)
  have hlateW : ∀ {q}, LateMem σc c.X.T c.X.tbs q → c.X.PoolW d.dmem q := fun hq ↦ ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr hq)⟩
  have hWS : ∀ {q}, c.X.PoolW d.dmem q → c.X.Shared lines d.dmem q := fun hq ↦ .inl (.inl hq)
  refine ⟨hthere.entryOk hrt hdisp (fun q hq ↦ hst (hscr q hq)) fun q hq ↦ ?_, fun q hq hl ↦ (h.ro_get he (hK.vtRo he hf hq)).2.2 (.inl (.inl (hlateW hl))), fun q hq ↦ ?_, fun i hi q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have r := hK.vtRo he hf hq
    obtain ⟨a1, a2, a3⟩ := h.ro_get he r
    refine ⟨by rw [a1]; exact r.map, a2, fun hs ↦ hK.vt_stk he hq (hscr q hs), fun ⟨r, hr', hin⟩ ↦ a3 ?_⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact .inr (.inr (.inl ⟨i, hi, hin⟩))
    · obtain rfl := List.mem_singleton.1 hr'
      exact .inl (.inr (.inr ⟨i, hi, hin⟩))
  · exact ⟨fun hs ↦ hst hs (hdisp.shared_of_id hq), (hdisp.id_off hq).1, (hdisp.id_off hq).2⟩
  · refine ⟨fun hs ↦ hst hs (.inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))), fun e ↦ ?_, fun hm ↦ ?_⟩
    · exact (hdisp.apart q (.inr (.inl (by rw [e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
    · exact (hdisp.apart q (.inl ⟨hT, .inl hm⟩)).2.2.2.1 i hi hq
  · exact ⟨fun hs ↦ hst hs (Disp.shared_of_ro hT hq), fun e ↦ hthere.itRo ((show q = c.X.it from e) ▸ hq), fun hm ↦ hthere.ro_not_W hdisp hT hq (.inl ⟨hT, .inl hm⟩)⟩
  · have hw := hlateW hq
    have ha := hdisp.apart q (.inl hw)
    exact ⟨fun hs ↦ hst hs (hWS hw), fun e ↦ hdisp.it_poolW ((show q = c.X.it from e) ▸ hw), ha.1, ha.2.1⟩

end

/-! ## The bytes of a job -/

section
variable [Host] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d o m : MachineData} {q : BitVec 64} {K : DispSite} {n Sd : Nat}

/-- **What a dispatch of the site does not write**: a byte that is neither used by the pool nor the runtime's, off the frame's lowest bytes, the site's slots and the callees' stack. -/
theorem off_disp (h : ORun c lines bl sp' pf' pv σc d) (hS : ¬Used c.X lines d.dmem q) (ho : ¬σc.own q) (hm : (d.dmem.get? q).isSome) (h16 : ¬InRange c.l 16 q)
    (hsl : ∀ s ∈ K.slots, ¬InRange (c.l + BitVec.ofNat 64 s.1) s.2.1 q) (hlo : ¬InRange c.dc.lo (c.dc.S - 8) q) :
    ¬(DispW K c.dc d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q) := by
  have hdisp := h.disp
  rintro ((h | h | ⟨s, hs, h⟩ | ⟨hT, h⟩ | h) | ⟨hT, h⟩ | h | h | h)
  · exact hS (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))
  · exact h16 h
  · exact hsl s hs h
  · exact hS (.inl (.inl ⟨hT, .inl h⟩))
  · exact hlo h
  · rcases h with h | ⟨i, -, hi, h⟩
    · exact hS (.inl (.inl ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr h)⟩))
    · refine hS (.inl (.inl ⟨hT, .inl ⟨hT, .inr (.inl ?_)⟩⟩))
      have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.array (hdisp.pool hT).pool).2
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hpnw
      unfold InRange workerBytes at h ⊢
      unfold workerBytes at h1
      bv_omega
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · obtain ⟨i, hi, h⟩ := h
    exact hS (.inl (.inr (.inr ⟨i, hi, h⟩)))

/-- A byte off the call's stack is none of what the dispatch writes there. -/
theorem off_stack (hK : SiteFit K) (he : OEntry c) (hns : ¬scratchRet c.m0 c.N q) : ¬InRange c.l 16 q ∧ (∀ s ∈ K.slots, ¬InRange (c.l + BitVec.ofNat 64 s.1) s.2.1 q) ∧ ¬InRange c.dc.lo (c.dc.S - 8) q := by
  have hf := he.frameOk.1
  have hS : ∀ {q}, openK.Stk c.dc q → scratchRet c.m0 c.N q := fun h ↦ he.stk_ret h
  refine ⟨fun h ↦ hns (hS (hf.frame_stk (by show InRange c.l 840 q; unfold InRange at h ⊢; omega))), fun s hs h ↦ hns (hS (hf.frame_stk ?_)), fun h ↦ hns (hS (hf.out_stack h).1)⟩
  exact inRange_sub h (hK.slots s hs)

/-- A byte of a block of the run. -/
theorem site_block (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) (hq : InRange b.1 b.2 q) : SiteByte K c lines σc d q := by
  have hoff := h.live_off (h.blocks b hb).1 hq
  have hm : (d.dmem.get? q).isSome := Option.isSome_iff_ne_none.mpr fun e ↦ hoff (.inr (by rw [e]; rfl))
  have hns := (h.block_off he hb hq).1
  have hS : ¬Used c.X lines d.dmem q := fun hu ↦ (h.blOff b hb q hq).1 (used_shared hu)
  obtain ⟨o1, o2, o3⟩ := off_stack hK he hns
  exact ⟨hS, fun ho ↦ hoff (.inl ho), hm, gotApart_one (h.frame.rtAt.2.2.2.1 b (h.blocks b hb).1) hq, off_disp h hS (fun ho ↦ hoff (.inl ho)) hm o1 o2 o3, fun hs ↦ absurd (he.stk_ret hs) hns⟩

/-- **A byte that the run may give to a callee to write** is none of the dispatches' shared bytes, none that the runtime could hand out, off the call's stack and the runtime's GOT slots. -/
theorem ours_off (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : Ours c bl q) : ¬c.X.Shared lines d.dmem q ∧ ¬Born σc d.dmem q ∧ ¬scratchRet c.m0 c.N q ∧ GotApart q 1 :=
  hq.elim (fun hq ↦ ⟨h.stackX q (.inr (.inr (.inr (out_rs hq)))), h.fix_off he (.inr (.inr (out_rs hq))), (he.rsOff q (out_rs hq)).1, (he.rsOff q (out_rs hq)).2.2.2.2.2⟩)
    fun ⟨b, hb, hq⟩ ↦ ⟨(h.blOff b hb q hq).1, h.live_off (h.blocks b hb).1 hq, (h.block_off he hb hq).1, gotApart_one (h.frame.rtAt.2.2.2.1 b (h.blocks b hb).1) hq⟩

/-- It is none of a site's stack. -/
theorem ours_notStk (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : Ours c bl q) : ¬K.Stk c.dc q := fun hs ↦
  (hK.stk_ret he hs).elim (ours_off he h hq).2.2.1 fun ha ↦ hq.elim (fun hq ↦ (he.facts.args q ha).2.1 (inObjs_rs (out_rs hq))) fun ⟨b, hb, hq⟩ ↦ he.args_notProv ha ((h.blocks b hb).2.2 q hq)

/-- It is none that the call only reads. -/
theorem RoB.not_ours (h : ORun c lines bl sp' pf' pv σc d) (hr : RoB c q) : ¬Ours c bl q := fun hq ↦ hq.elim
  (fun hq ↦ hr.wr (.inr (.inl hq))) fun ⟨b, hb, hq⟩ ↦ hr.prov ((h.blocks b hb).2.2 q hq)

/-- A byte that the run may give to a callee to write. -/
theorem site_ours (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : Ours c bl q) : SiteByte K c lines σc d q := by
  obtain ⟨h1, h2, h3, h4⟩ := ours_off he h hq
  have hS : ¬Used c.X lines d.dmem q := fun hu ↦ h1 (used_shared hu)
  have hm : (d.dmem.get? q).isSome := Option.isSome_iff_ne_none.mpr fun e ↦ h2 (.inr (by rw [e]; rfl))
  obtain ⟨o1, o2, o3⟩ := off_stack hK he h3
  exact ⟨hS, fun ho ↦ h2 (.inl ho), hm, h4, off_disp h hS (fun ho ↦ h2 (.inl ho)) hm o1 o2 o3, fun hs ↦ absurd (he.stk_ret hs) h3⟩

/-- A byte of the frame from `16` on, off the site's slots. -/
theorem site_frame (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {o : Nat} (h1 : 16 ≤ o) (h2 : o < 840) (hs : ∀ s ∈ K.slots, o < s.1 ∨ s.1 + s.2.1 ≤ o) :
    SiteByte K c lines σc d (c.l + BitVec.ofNat 64 o) := by
  have hf := he.frameOk.1
  have hst := hf.frame_stack (o := o) h2
  have hsr := he.stk_ret hst
  have htop := hf.top
  have hlo := hf.lo
  have e74 : openK.fsz = 840 := rfl
  have e : ∀ {j : Nat}, j < 840 → (c.l + BitVec.ofNat 64 j).toNat = c.l.toNat + j := fun hj ↦ hf.base_add hj
  have hl : c.dc.base = c.l := rfl
  rw [hl] at htop hlo
  have hS : ¬Used c.X lines d.dmem (c.l + BitVec.ofNat 64 o) := fun hu ↦ h.stackX _ (.inl hsr) (used_shared hu)
  have ho : ¬σc.own (c.l + BitVec.ofNat 64 o) := fun ho ↦ h.fix_off he (.inl hsr) (.inl ho)
  have hm := h.stackMapped he hsr
  refine ⟨hS, ho, hm, fun l hl' i hi hin ↦ (h.got_off he hl' hi).1 ?_, off_disp h hS ho hm ?_ (fun s hs' hin ↦ ?_) ?_, fun _ ↦ by rw [e h2]; omega⟩
  · rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact hsr
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e h2]; omega
  · have h3 := hK.slots s hs'
    obtain ⟨j, hj, e'⟩ := eq_add_of_inRange hin
    have h5 := congrArg BitVec.toNat e'
    rw [Prove.add_add_ofNat, e h2, e (by omega)] at h5
    have := hs s hs'
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e h2]; omega

/-- A byte that the call only reads. -/
theorem site_ro (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : RoB c q) : SiteByte K c lines σc d q := by
  obtain ⟨h1, h2, h3⟩ := h.ro_get he hq
  have hm : (d.dmem.get? q).isSome := by rw [h1]; exact hq.map
  obtain ⟨o1, o2, o3⟩ := off_stack hK he hq.stk
  exact ⟨h3, h2, hm, hq.got, off_disp h h3 h2 hm o1 o2 o3, fun hs ↦ absurd (he.stk_ret hs) hq.stk⟩

/-- **What the publication leaves of the job's memory.** -/
theorem SiteByte.pub (_ : SiteFit K) {sl : List (Nat × Nat × DVal)} {d' : DataMem} (hk : PubKeep K c.dc sl d d') (hq : SiteByte K c lines σc d q) : d'.get? q = d.dmem.get? q := by
  by_cases hin : InRange c.l K.fsz q
  · exact hk.frame q (fun h ↦ hq.disp (.inl h)) hin
  · refine hk.same q fun h ↦ hq.disp (.inl ?_)
    rcases h with h | h | h | h
    · exact .inl h
    · exact absurd h hin
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

theorem SiteByte.notPool (h : ORun c lines bl sp' pf' pv σc d) (hq : SiteByte K c lines σc d q) : ¬PoolBytes σc c.X.T c.X.p c.X.wp c.X.cell c.X.tbs d.dmem q := fun hb ↦ hq.used (used_poolBytes h.disp.thr hb)

/-- **The job's bytes at `drain`'s call** `m`, as the pool's contract asks. -/
theorem SiteByte.off (hK : SiteFit K) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) (hSd : Sd + drainFrame + 8 ≤ c.dc.S) (HP : OpenPre K c.dc σc lines d) (OF : ProverX64V3Clmul.DispKit.OpenFacts K c.dc σc lines n Sd d o m)
    (hq : SiteByte K c lines σc d q) {stop : MachineState → Prop} (slot : BitVec 64 → Prop) (stk mem) :
    let D := dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c.dc n) c.X.cell σc lines 0 m slot (fun _ ↦ False) stop stk mem
    ¬scratch D.m (D.S + drainFrame) q ∧ ¬D.Id q ∧ ¬D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q := by
  have hf := hK.frameOk he
  have hlo := hf.lo; have htop := hf.top; have hS8 := hf.S8; have hfs := hK.fsz
  have hrsp : rspOf m = c.dc.base + 8#64 := OF.rsp
  obtain ⟨f1, f2⟩ := free_byte (rt := c.rt) (S' := Sd) (job := K.job c.dc n) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
    (priv := fun _ ↦ False) (stop := stop) (sc := ⟨c.X.tbs, c.X.off, lines⟩) hT HP.E OF.sinceV OF.rdi (hq.notPool h) hq.got fun h ↦ h
  refine ⟨fun hs ↦ ?_, f2, f1, hq.own, hq.got, fun i hi hs ↦ hq.used (hs.elim (fun hs ↦ .inr (.inr (.inl ⟨i, hi, hs⟩))) fun hs ↦ .inl (.inr (.inr ⟨i, hi, hs⟩)))⟩
  have hs : scratch m (Sd + drainFrame) q := hs
  have hsR : scratchRet m (Sd + drainFrame) q := by unfold scratch at hs; unfold scratchRet; unfold InRange at hs ⊢; omega
  have h8 : (c.dc.base + 8#64).toNat = c.dc.base.toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  have e1 : (c.dc.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat = c.dc.base.toNat + 8 - (Sd + drainFrame) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, h8]; omega), h8, BitVec.toNat_ofNat]; omega
  unfold scratch at hs
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hs
  have h1 : c.dc.base.toNat + 16 ≤ q.toNat := hq.stack (hK.stk_low he (OF.scr q hsR) (by show q.toNat < c.dc.base.toNat + 840; omega))
  omega

/-- **The bytes that the claims write** are none that the pool's code reads. -/
theorem SiteByte.fixedO (hK : SiteFit K) (he : OEntry c) (hf : ImgFree c) (h : ORun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) (OF : ProverX64V3Clmul.DispKit.OpenFacts K c.dc σc lines n Sd d o m) (hq' : Ours c bl q)
    {stop : MachineState → Prop} {slot : BitVec 64 → Prop} (hsl : ∀ q, ¬slot q) (stk mem) :
    ¬(dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c.dc n) c.X.cell σc lines 0 m slot (fun _ ↦ False) stop stk mem).Fixed q := by
  have hq := site_ours hK he h hq'
  obtain ⟨h1, h2, h3, -⟩ := ours_off he h hq'
  have hfr := hK.frameOk he
  refine free_write (rt := c.rt) (S' := Sd) (σ := σc) (sc := ⟨c.X.tbs, c.X.off, lines⟩) (md := m) (job := K.job c.dc n) (lines := lines) (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := stop)
    (hq.notPool h) hq.got (fun hv ↦ ?_) (fun hs ↦ ?_) (hsl q) fun ht ↦ h1 (Disp.shared_of_ro hT ht)
  · exact (hK.vtRo he hf hv).not_ours h hq'
  · rw [show rspOf m = c.dc.base + 8#64 from OF.rsp] at hs
    refine h3 (he.stk_ret (he.frameOk.1.frame_stk ?_))
    exact inRange_sub (o := 8) hs (by show 8 + 8 ≤ 840; decide)

/-- **The bytes of a block that the claims write** are none that the pool's code reads. -/
theorem SiteByte.fixed (hK : SiteFit K) (he : OEntry c) (hf : ImgFree c) (h : ORun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) (OF : ProverX64V3Clmul.DispKit.OpenFacts K c.dc σc lines n Sd d o m) {b : Region} (hb : b ∈ bl) (hin : InRange b.1 b.2 q)
    {stop : MachineState → Prop} {slot : BitVec 64 → Prop} (hsl : ∀ q, ¬slot q) (stk mem) :
    ¬(dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c.dc n) c.X.cell σc lines 0 m slot (fun _ ↦ False) stop stk mem).Fixed q :=
  SiteByte.fixedO hK he hf h hT OF (.inr ⟨b, hb, hin⟩) hsl stk mem

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.openPre
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.SiteByte.off
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.SiteByte.fixed
