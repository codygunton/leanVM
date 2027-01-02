module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SiteRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunDisp
public import ProverX64V3Clmul.Runtime.DispKit.OpenDisp

/-!
# After a dispatch site of `prove_layer` (x86-64)

- `SiteEnd`: what a dispatch of the site did since the head, whichever path the code took: on the pool's path from the kit's `OpenEnd` (`of_open`), where
  the site calls the trampoline itself from `AtDoneK` (`of_done`);
- `LRun.site`: the run goes on with the runtime and the scratch lines that the dispatch left, and with the blocks `nb` that its job kept.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt not_unm_of_isSome)

set_option Elab.async false

@[expose] public section

/-- **What a dispatch of the site did** from the head's data `d` (runtime `σc`, lines `lines`) to its end `d'` (`σ'`, `lines'`); `Bf` are the bytes that its job writes of the run's blocks. -/
structure SiteEnd [Kraken.Labels] (K : DispSite) (c : LCall) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop) (d : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (d' : MachineData) : Prop where
  rsp : rspOf d' = c.l + 16#64
  df : d'.df = false
  kept : KeptOff (RtMem σc c.X.T lines d.dmem) d.dmem d'.dmem
  same : SameOutside d.dmem d'.dmem fun q ↦ DispW K c.dc d q ∨ Bf q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q
  it : d'.dmem.get? c.X.it = some 0
  own : ∀ q, σ'.own q → RtMem σc c.X.T lines d.dmem q
  newLines : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σc c.X.T lines d.dmem q
  thr : SameThreads σc σ'
  tls : TlsScratch σ' c.X.T c.X.tbs c.X.off lines' d'.dmem
  rt : RtAt c.rt σ' d'.dmem
  hole : HoleKept d d'
  pool : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ' lines' d'.dmem ∧ PoolIdle c.X.p c.X.wp c.X.T d'.dmem

/-- The frame's ranges that a site writes. -/
def siteDr (K : DispSite) : List (Nat × Nat) := (0, 16) :: K.slots.map fun s ↦ (s.1, s.1 + s.2.1)

end

public section

variable [Host] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {bl nb : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {d d' : MachineData} {q : BitVec 64} {K : DispSite}
  {Bf : BitVec 64 → Prop} {st : MachineState} {k : Nat}

theorem SiteEnd.of_open {d2 : DataMem} (hT : 2 ≤ c.X.T) (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d) (E : OpenEnd K k c.dc σc lines Bf d d2 σ' lines' st) : SiteEnd K c σc lines Bf d σ' lines' st.data := by
  have hRt : ∀ {q}, Loose σc c.X.T lines [] d.dmem q → RtMem σc c.X.T lines d.dmem q := fun hq ↦ hq.elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hL : CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ' lines' st.data.dmem := E.since
  exact ⟨E.rsp, E.df, E.kept, fun q hq ↦ E.same q fun h ↦ hq (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left fun h ↦ ⟨hT, h⟩), E.it, fun q hq ↦ hRt (hL.own q hq), fun i hi q hq ↦ hRt (hL.lines i hi q hq),
    hL.threads, E.tls, E.rt, fun q hq _ ↦ hho _ _ E.rt q hq, fun _ ↦ ⟨hL, E.idle⟩⟩

theorem SiteEnd.of_done (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) (hT : ¬2 ≤ c.X.T) (hho : ∀ σ d, RtAt c.rt σ d → HoleUnmapped d)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop} (E : AtDoneK K k c.dc σc lines Bf Val d σ' lines' st) : SiteEnd K c σc lines Bf d σ' lines' st.data := by
  obtain ⟨m, m', -, -, F⟩ := E.eff
  obtain ⟨s1, s2, s3, -, s5, -, s7⟩ := F.step
  have hdisp := h.disp
  have hstk : ∀ {q}, K.Stk c.dc q → ¬c.X.Shared lines d.dmem q := fun hq ↦ h.stackX _ (.inl (he.stk_ret ((hK.stk_iff he).mp hq)))
  -- Without a second thread the site's own code writes `IN_TASK` and the stack.
  have hP : ∀ {q}, PubSet K c.dc d q → q = c.X.it ∨ K.Stk c.dc q := fun {q} hq ↦ by
    rcases hq with hq | hq | ⟨hT', _⟩ | hq
    · exact .inl hq
    · exact .inr ((hK.frameOk he).frame_stk hq)
    · exact absurd hT' hT
    · exact .inr ((hK.frameOk he).out_stack hq).1
  have hm0 : ∀ {q}, RtMem σc c.X.T lines m.dmem q → RtMem σc c.X.T lines d.dmem q := fun {q} hq ↦ hq.imp_right fun hq ↦ hq.imp_left fun hq ↦ by
    cases hx : d.dmem.get? q with
    | none => rfl
    | some v => exact absurd hq (not_isNone_of_isSome (F.k1 q (by rw [hx]; rfl)))
  have hitF : c.X.Fixed d.dmem c.X.it := .inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
  have hnRt : ∀ {q}, PubSet K c.dc d q → ¬RtMem σc c.X.T lines d.dmem q := fun {q} hq hr ↦ by
    have hs := hP hq
    rcases hr with hr | hr | ⟨i, hi, hr⟩
    · exact hs.elim (fun e ↦ (hdisp.own _ (Disp.shared_iff.mpr (.inl hitF))).1 (e ▸ hr)) fun hs ↦ h.fix_off he (.inl (he.stk_ret ((hK.stk_iff he).mp hs))) (.inl hr)
    · exact hs.elim (fun e ↦ not_isNone_of_isSome (hdisp.mapped _ (Disp.shared_iff.mpr (.inl hitF))) (e ▸ hr)) fun hs ↦ not_isNone_of_isSome (h.stackMapped he (he.stk_ret ((hK.stk_iff he).mp hs))) hr
    · exact hs.elim (fun e ↦ hdisp.linesApart i hi _ hr (e ▸ hitF)) fun hs ↦ hstk hs (Disp.shared_iff.mpr (.inr ⟨i, hi, hr⟩))
  have hrt : RtAt c.rt σ' st.data.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same s1 F.k3 F.s3 (fun q hq ho ↦ hnRt hq (hm0 (s5 q ho)))
    fun l hl i hi hq ↦ (pub_offRt (h.headInv hK he hf) hq).2 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)
  refine ⟨E.rsp, E.df, E.same.1, fun q hq ↦ E.same.2 q fun h ↦ hq (h.imp_right fun h ↦ h.imp_right .inr), F.it, fun q hq ↦ hm0 (s5 q hq), fun i hi q hq ↦ hm0 (s3 i hi q hq), s7,
    ProverX64V3Clmul.DispKit.tls_of_same s2 F.k3 F.s3 fun i hi q hq hx ↦ ?_, hrt, fun q hq _ ↦ hho _ _ hrt q hq, fun h ↦ absurd h hT⟩
  rcases hP hx with e | hs
  · exact (hdisp.apart q (.inr (.inl (by rw [e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
  · exact hstk hs (.inr (.inr (.inr (.inl ⟨i, hi, hq⟩))))

/-- What a late worker writes is the pool's. -/
theorem LRun.late_pool (h : LRun c lines bl sp' pf' pv σc d) {q : BitVec 64} (hT : 2 ≤ c.X.T) (hq : LateFree σc c.X.wp c.X.T c.X.tbs q) : c.X.PoolW d.dmem q := by
  rcases hq with hq | ⟨i, -, hi, hq⟩
  · exact ⟨hT, .inr ((Disp.late_iff h.disp.thr).mpr hq)⟩
  · refine ⟨hT, .inl ⟨hT, .inr (.inl ?_)⟩⟩
    have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.array (h.disp.pool hT).pool).2
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    unfold NoWrap workerBytes at hpnw
    unfold InRange workerBytes at hq ⊢
    unfold workerBytes at h1
    bv_omega

/-- **The run across a dispatch of the site**, whose job writes bytes `Bf` that are the run's. -/
theorem LRun.siteO (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 16#64) (hdf : d.df = false)
    (hbp : reg d' .rbp = reg d .rbp) (E : SiteEnd K c σc lines Bf d σ' lines' d') (hBf : ∀ q, Bf q → Ours c bl q) (hlv : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live)
    (hnl : ∀ b ∈ σ'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → Born σc d.dmem q ∨ LineB c lines q)
    (hnb : ∀ b ∈ nb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc d.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q)
    (hap : nb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines' (nb ++ bl) sp' pf' pv σ' d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (LineB c lines) fun q ↦ c.X.W lines d.dmem q ∨ Bf q) (siteDr K) d σ' d' := by
  have hdisp := h.disp
  have hfr := he.frameOk.1
  have hl : c.dc.base = c.l := rfl
  have hfS : ∀ {q}, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q := fun hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hnRt : ∀ {q}, c.X.Fixed d.dmem q → ¬ RtMem σc c.X.T lines d.dmem q := by
    rintro q hf (hr | hr | ⟨i, hi, hr⟩)
    · exact (hdisp.own q (hfS hf)).1 hr
    · exact not_isNone_of_isSome (hdisp.mapped q (hfS hf)) hr
    · exact hdisp.linesApart i hi q hr hf
  have hlateW : ∀ {q}, 2 ≤ c.X.T → LateFree σc c.X.wp c.X.T c.X.tbs q → c.X.PoolW d.dmem q := h.late_pool
  -- What the dispatch's own code writes: the slots, the stack, `IN_TASK`, the pool.
  have hDW : ∀ q, DispW K c.dc d q → (InRange c.l 16 q ∨ InRange c.dc.lo (c.dc.S - 8) q) ∨ InDr c (siteDr K) q ∨ q = c.X.it ∨ c.X.PoolW d.dmem q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨s, hs, hin⟩ | ⟨hT, hq⟩ | hq
    · exact .inr (.inr (.inl hq))
    · exact .inl (.inl hq)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hK.slots s hs
      exact .inr (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩), s.1 + j, by omega, by simp, by simp only; omega, Prove.add_add_ofNat ..⟩)
    · exact .inr (.inr (.inr ⟨hT, .inl hq⟩))
    · exact .inl (.inr hq)
  have hDrS : ∀ q, InDr c (siteDr K) q → skipK.Stk c.dc q := fun q ⟨_, _, j, hj, _, _, e⟩ ↦ e ▸ hfr.frame_stack hj
  have hZ : ∀ q, (InRange c.l 16 q ∨ InRange c.dc.lo (c.dc.S - 8) q) → skipK.Stk c.dc q ∧ ∀ j < 74480, 16 ≤ j → q ≠ c.l + BitVec.ofNat 64 j := fun q hq ↦ by
    have htop := hfr.top; have hlo := hfr.lo
    have e74 : skipK.fsz = 74480 := rfl
    rw [hl] at htop hlo
    rcases hq with hq | hq
    · refine ⟨hfr.frame_stk (by show InRange c.l 74480 q; unfold InRange at hq ⊢; omega), fun j hj h16 e ↦ ?_⟩
      have hb := hfr.base_add (o := j) hj
      rw [hl] at hb
      rw [e, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
      omega
    · refine ⟨(hfr.out_stack hq).1, fun j hj h16 e ↦ ?_⟩
      have hb := hfr.base_add (o := j) hj
      rw [hl] at hb
      rw [e, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
      omega
  have hitF : c.X.Fixed d.dmem c.X.it := .inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
  have hit0 : d.dmem.get? c.X.it = some 0 := by
    have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hdisp.pub.inTask) 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hstk : ∀ {q}, skipK.Stk c.dc q → ¬c.X.Shared lines d.dmem q := fun hq ↦ h.stackX _ (.inl (he.stk_ret hq))
  -- A fixed byte off the pool's is as at the head.
  have hag : ∀ q, c.X.Fixed d.dmem q → ¬ c.X.PoolW d.dmem q → d'.dmem.get? q = d.dmem.get? q := fun q hf' hn ↦ by
    by_cases hi : q = c.X.it
    · rw [hi]; exact E.it.trans hit0.symm
    refine E.same q fun hx ↦ ?_
    rcases hx with hx | hx | ⟨hT, hx⟩ | hx
    · rcases hDW q hx with hx | hx | hx | hx
      · exact hstk (hZ q hx).1 (hfS hf')
      · exact hstk (hDrS q hx) (hfS hf')
      · exact hi hx
      · exact hn hx
    · exact (ours_off he h (hBf q hx)).1 (hfS hf')
    · exact hn (hlateW hT hx)
    · exact hnRt hf' hx
  have hst : 2 ≤ c.X.T → c.X.Started d.dmem d'.dmem := fun hT ↦ .of_since (E.pool hT).1 hdisp.thr
  have hpp : 2 ≤ c.X.T → PoolPre c.X.p c.X.wp c.X.T c.X.it c.X.cell σ' d'.dmem := fun hT ↦ by
    have hready : ProverAsm.Statement.Commit.X64.PoolReady σ' c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines'⟩ d'.dmem :=
      poolReady_of_since (sc := ⟨c.X.tbs, c.X.off, lines⟩) (h.openPre hK he hf hT hr).E (fun hT ↦ (E.pool hT).1) E.thr (fun b hb hne _ ↦ hlv b hb hne) E.tls (fun hT ↦ (E.pool hT).2)
        fun q hq _ ↦ by
          have hq' : ProverX64V3Clmul.Runtime.Statics q ∨ InRange c.X.cell 8 q := by
            rcases hq with hq | hq | hq | hq
            · exact .inl (.inl hq)
            · exact .inl (.inr (.inl hq))
            · exact .inr hq
            · exact .inl (.inr (.inr hq))
          exact hag q (.inr (.inr (.inl (hq'.imp id .inr)))) fun hw ↦ have ha := hdisp.apart q (.inl hw); hq'.elim ha.1 ha.2.1
    exact { hready.1.2.1 hT with itApart := fun hq ↦ hdisp.it_poolW (Disp.poolW_since hst ⟨hT, .inl hq⟩) }
  have hdisp' : DispAt c.X σ' lines' d'.dmem :=
    hdisp.of_step_pool E.thr (fun q hf ↦ E.kept q (hnRt hf) (hdisp.mapped q (hfS hf))) hag hst hpp (fun q hf ho ↦ hnRt hf (E.own q ho)) E.tls E.newLines E.rt.2.1 E.rt.2.2
  refine h.dispatchZ he (r := 16) hr hdf (W := fun q ↦ InDr c (siteDr K) q ∨ c.X.W lines d.dmem q ∨ Bf q) hZ
    ⟨fun q hq hm ↦ E.kept q (fun h' ↦ h'.elim (fun h' ↦ hq (.inl h')) fun h' ↦ h'.elim (not_isNone_of_isSome hm) fun h' ↦ hq (.inr h')) hm, E.rt.1, E.rt.2.1, fun q hq ↦ E.same q fun h' ↦ hq ?_, E.own,
      E.rt.2.2, E.thr, E.hole⟩ E.rsp E.df hbp (List.mem_cons_self ..) (fun _ hq ↦ hq) hBf (fun b hb _ hne ↦ hlv b hb hne) hdisp' (fun q ⟨i, hi, hq⟩ ↦ ?_) (fun hT ↦ (E.pool hT).1) (fun b hb ↦ (hnl b hb).imp_right .inl) hnb hap
  · rcases h' with h' | h' | ⟨hT, h'⟩ | h' | h' | h'
    · rcases hDW q h' with h' | h' | h' | h'
      · exact .inr (.inl (.inl h'))
      · exact .inr (.inl (.inr (.inl h')))
      · exact .inr (.inl (.inr (.inr (.inl (.inr (.inl (by rw [h']; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))))
      · exact .inr (.inl (.inr (.inr (.inl (.inl h')))))
    · exact .inr (.inl (.inr (.inr (.inr h'))))
    · exact .inr (.inl (.inr (.inr (.inl (.inl (hlateW hT h'))))))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
  · rcases E.newLines i hi q hq with h1 | h1 | h1
    · exact .inl (.inl h1)
    · exact .inl (.inr h1)
    · exact .inr (.inr (.inr h1))

/-- **The run across a dispatch of the site**, whose job writes the run's blocks. -/
theorem LRun.site (hK : SiteFit K) (he : LEntry c) (hf : ImgFree c) (h : LRun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 16#64) (hdf : d.df = false)
    (hbp : reg d' .rbp = reg d .rbp) (E : SiteEnd K c σc lines Bf d σ' lines' d') (hBf : ∀ q, Bf q → InRegions bl q) (hlv : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live)
    (hnl : ∀ b ∈ σ'.live, b ∈ σc.live ∨ ∀ q, InRange b.1 b.2 q → Born σc d.dmem q ∨ LineB c lines q)
    (hnb : ∀ b ∈ nb, b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc d.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q)
    (hap : nb.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    LRun c lines' (nb ++ bl) sp' pf' pv σ' d' ∧ LSt c.dc 16 (KeepBut c σc d.dmem (LineB c lines) fun q ↦ c.X.W lines d.dmem q ∨ Bf q) (siteDr K) d σ' d' :=
  h.siteO hK he hf hr hdf hbp E (fun q hq ↦ .inr (hBf q hq)) hlv hnl hnb hap

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
