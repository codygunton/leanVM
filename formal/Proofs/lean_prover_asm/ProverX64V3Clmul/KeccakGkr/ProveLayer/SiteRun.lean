module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunDisp
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.JobBytes
public import ProverX64V3Clmul.Runtime.DispKit.SiteCert
public import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Heavy

/-!
# A dispatch site of `prove_layer` from the run (x86-64)

For a site `K` of the dispatch kit with `prove_layer`'s frame:

- `RoB`: a byte that the call only reads, of the witness (`RoB.of_rd`) or of the linked file (`RoB.of_img`, by `ImgFree`); the run keeps it (`LRun.ro_get`);
- `LRun.headInv`, `LRun.openPre`: what the kit asks of the head;
- `SiteByte`: what a byte of a job is at the head; `site_block`, `site_frame`, `site_ro` give it; `SiteByte.pub`, `SiteByte.off`, `SiteByte.fixed` are what the pool's contract asks of it at `drain`'s call.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.Prove (Used used_shared used_poolBytes eq_add_of_inRange inRange_of_lt not_unm_of_isSome add_add_ofNat gotApart_one)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **No byte that the linked file fixes is one that the pool or its threads use.** -/
def ImgFree [Kraken.Labels] (c : LCall) : Prop := ∀ q, InRegions proveImageAll.fixed q → ¬Used c.X c.lines c.m0.dmem q

/-- **A byte that the call only reads**, and that no thread uses. -/
structure RoB [Kraken.Labels] (c : LCall) (q : BitVec 64) : Prop where
  map : (c.m0.dmem.get? q).isSome
  stk : ¬scratchRet c.m0 c.N q
  wr : ¬Wr c q
  prov : ¬Prov c q
  used : ¬Used c.X c.lines c.m0.dmem q
  got : GotApart q 1

/-- **The site's numbers fit the function**: its frame, its slots in it, and its vtable's `call` word in the file. -/
structure SiteFit (K : DispSite) : Prop where
  fsz : K.fsz = 74480
  slots : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 74480
  vt : (K.vt, vtableCall, K.tramp) ∈ proveImageAll.slots

/-- **A byte of a job at the head**, in the state `d` of the run: none that the pool or its threads use, none of the runtime's or of its GOT slots, data memory, off what the dispatch's own code writes, and
off the callees' stack. -/
structure SiteByte [Host] (K : DispSite) (c : LCall) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  used : ¬Used c.X lines d.dmem q
  own : ¬σc.own q
  map : (d.dmem.get? q).isSome
  got : GotApart q 1
  disp : ¬(DispW K c.dc d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q)
  stack : skipK.Stk c.dc q → c.l.toNat + 16 ≤ q.toNat

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {q : BitVec 64} {K : DispSite}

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
theorem RoB.of_rd (he : LEntry c) (hm : ∀ q, c.Rd q → (c.m0.dmem.get? q).isSome) (h : c.Rd q) : RoB c q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.rd q h
  exact ⟨hm q h, h2, he.rd_notWr h, he.rd_notProv h (hm q h), fun h ↦ h6 (used_shared h), h7⟩

/-- A byte of the linked file. -/
theorem RoB.of_img (he : LEntry c) (hf : ImgFree c) (hq : InRegions proveImageAll.fixed q) : RoB c q := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := he.image.2 q hq
  refine ⟨o1, o3, ?_, ?_, hf q hq, ?_⟩
  · rintro (h' | h' | h' | h' | h')
    · exact o3 (scratch_ret h')
    · exact o4 (out_rs (.inl h'))
    · exact o4 (out_rs (.inr h'))
    · exact o5 h'
    · exact o7 h'
  · rintro (h' | h' | h' | h')
    · exact o2 h'
    · exact not_unm_of_isSome o1 h'
    · exact o7 (.inr (.inr h'))
    · exact o6 (block_blocks h')
  · obtain ⟨r, hr, hin⟩ := hq
    exact gotApart_one (he.link.got _ (List.mem_append_left _ hr)) hin

/-- **The run keeps what the call only reads.** -/
theorem LRun.ro_get (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) (hq : RoB c q) : d.dmem.get? q = c.m0.dmem.get? q ∧ ¬σc.own q ∧ ¬Used c.X lines d.dmem q := by
  have hG : ¬(oldLine c q ∨ InRegions (c.h.proof.block 1) q) := fun h' ↦ hq.prov (h'.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr h)))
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
theorem shared_used {c : LCall} {lines : Nat → BitVec 64 × Nat} {d : DataMem} [Kraken.Labels] (h : c.dc.X.Shared lines d q) : Used c.X lines d q := by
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

theorem SiteFit.frameOk (hK : SiteFit K) (he : LEntry c) : FrameOk K c.dc := by
  have h := he.frameOk.1
  have e := hK.fsz
  have e' : skipK.fsz = 74480 := rfl
  exact ⟨h.S8, h.lo, by have := h.top; omega, by omega, h.al⟩

theorem SiteFit.stk_iff (hK : SiteFit K) (he : LEntry c) : K.Stk c.dc q ↔ skipK.Stk c.dc q := by
  rw [(hK.frameOk he).stk_iff, he.frameOk.1.stk_iff, hK.fsz]
  exact Iff.rfl

theorem SiteFit.vtRo (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (hq : InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q) : RoB c q :=
  .of_img he hf ⟨(addrOf K.vt + BitVec.ofNat 64 vtableCall, 8), List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hK.vt, rfl⟩))), hq⟩

/-- **The kit's context at the head of a site**, from the run. -/
theorem LRun.headInv (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) : HeadInv K c.dc σc lines d := by
  have hdisp := h.disp
  have hst : ∀ {q}, K.Stk c.dc q → scratchRet c.m0 c.N q := fun hq ↦ he.stk_ret ((hK.stk_iff he).mp hq)
  have hvt := fun i (hi : i < 8) ↦ hK.vtRo he hf (inRange_of_lt (addrOf K.vt + BitVec.ofNat 64 vtableCall) hi)
  refine ⟨hK.frameOk he, fun q hq ↦ h.stackMapped he (hst hq), fun q hq hs ↦ h.stackX q (.inl (hst hq)) (used_shared (shared_used hs)), fun q hq ho ↦ h.fix_off he (.inl (hst hq)) (.inl ho),
    fun l hl i hi hq ↦ (h.got_off he hl hi).1 (hst hq), h.frame.rtAt, hdisp.pub, hdisp.pool, hdisp.tls, fun q hs ↦ hdisp.own q (used_shared (shared_used hs)), fun q hs ↦ hdisp.mapped q (used_shared (shared_used hs)),
    fun i hi q hq hx ↦ hdisp.linesApart i hi q hq (fixed_disp hx), ⟨?_, fun i hi ↦ ⟨fun hs ↦ (hvt i hi).stk (hst hs), fun hs ↦ (h.ro_get he (hvt i hi)).2.2 (shared_used hs)⟩⟩⟩
  have hw := he.image.1.slot _ hK.vt
  exact hw.of_agree fun i hi ↦ (h.ro_get he (hvt i hi)).1

/-- **What an opened dispatch asks of the head.** -/
theorem LRun.openPre (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) (hT : 2 ≤ c.X.T) (hr : rspOf d = c.l + 16#64) : OpenPre K c.dc σc lines d := by
  have hdisp := h.disp
  have hthere := h.there he hT
  have hfr := hK.frameOk he
  have hfs := hK.fsz
  have hst : ∀ {q}, K.Stk c.dc q → ¬c.X.Shared lines d.dmem q := fun hq ↦ h.stackX _ (.inl (he.stk_ret ((hK.stk_iff he).mp hq)))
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
    sorry
  have hlateW : ∀ {q}, LateMem σc c.X.T c.X.tbs q → c.X.PoolW d.dmem q := fun hq ↦ ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr hq)⟩
  have hWS : ∀ {q}, c.X.PoolW d.dmem q → c.X.Shared lines d.dmem q := fun hq ↦ .inl (.inl hq)
  refine ⟨hthere.entryOk hrt hdisp (fun q hq ↦ hst (hscr q hq)) fun q hq ↦ ?_, fun q hq hl ↦ (h.ro_get he (hK.vtRo he hf hq)).2.2 (.inl (.inl (hlateW hl))), fun q hq ↦ ?_, fun i hi q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have r := hK.vtRo he hf hq
    obtain ⟨a1, a2, a3⟩ := h.ro_get he r
    refine ⟨by rw [a1]; exact r.map, a2, fun hs ↦ r.stk (he.stk_ret ((hK.stk_iff he).mp (hscr q hs))), fun ⟨r, hr', hin⟩ ↦ a3 ?_⟩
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

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
