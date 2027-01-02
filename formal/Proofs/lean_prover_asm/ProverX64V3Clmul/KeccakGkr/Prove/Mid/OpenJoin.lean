module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitProve
public import ProverX64V3Clmul.Runtime.DispKit.OpenDisp

/-!
# `Witness::prove`'s inline dispatches from their opening (x86-64)

`DispKit.OpenDisp` for a site of `prove`:

- `openPre_of`: what it asks of the head (`OpenPre`), from `prove`'s run there;
- `Away.openedN`, `Away.opened`: after the dispatch (`OpenEnd`) `prove`'s run holds again, away from the cuts. Workers may have started since.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {K : DispSite} {k : Nat} {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st0 : MachineState} {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState} {n : Nat} {d : MachineData}

/-- **What an opened dispatch asks of the head**, from `prove`'s run there. -/
theorem openPre_of (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d) (hT : 2 ≤ c.X.T) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp)
    (hr : rspOf d = c.base + 16#64) : ProverX64V3Clmul.DispKit.OpenPre K.kit c σc lines d := by
  have hdisp := hrun.disp
  have hthere := hrun.there he hT
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hf := frameOk_of (K := K) he
  have hfS : (c : ProverX64V3Clmul.DispKit.DispCtx).S = c.S := rfl
  have hstk : ∀ {q}, K.kit.Stk c q → ¬ c.X.Shared lines d.dmem q := fun hq ↦ hrun.stackX _ (.inl ((stk_iff he).mp hq))
  have hscr : ∀ q, scratchRet d (c.S + 8) q → K.kit.Stk c q := fun q hq ↦ by
    have hq := (ProverX64V3Clmul.DispKit.head_scratchRet hf hr).mp hq
    have h24 : K.kit.fsz = 2016 := rfl
    have hlo : (c : ProverX64V3Clmul.DispKit.DispCtx).lo.toNat + ((c : ProverX64V3Clmul.DispKit.DispCtx).S - 8) =
      (c : ProverX64V3Clmul.DispKit.DispCtx).base.toNat := hf.lo
    rw [hf.stk_iff]
    omega
  have e8 : c.S + proveFrame = c.S + 8 + 1992 := by unfold proveFrame; omega
  have hrt : RtPre c.rt (c.S + 8) σc d := by
    have h0 : RtPre c.rt (c.S + 8 + 1992) c.σ c.m0 := by
      have := he.rt
      rwa [e8] at this
    refine RtPre.at_frame h0 hrun.frame (fun q hp hs ↦ (he.oldLine_off hp).1 (by rwa [← e8] at hs)) ?_
    rw [hr]
    bv_omega
  have hvtq : ∀ q, InRange (addrOf K.vt + BitVec.ofNat 64 vtableCall) 8 q → (d.dmem.get? q).isSome ∧ ¬ σc.own q ∧ ¬ scratchRet c.m0 c.n q ∧
      ¬ c.X.Shared lines d.dmem q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← add_add_ofNat] at hrd
    have hm := hvt.1.1.1 i hi
    refine ⟨?_, fun ho ↦ ?_, (he.rd _ hrd).2.1, hrun.rd_notShared he hrd hm⟩
    · have e : d.dmem.get? (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) = _ := hrun.rd_get he hrd hm
      rw [e]; exact hm
    · exact (rel_of_born (hrun.born (.inl ho))).elim (he.rd_not_rel hrd) (not_unm_of_isSome hm)
  have hlateW : ∀ {q}, LateMem σc c.X.T c.X.tbs q → c.X.PoolW d.dmem q := fun hq ↦ ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr hq)⟩
  have hWS : ∀ {q}, c.X.PoolW d.dmem q → c.X.Shared lines d.dmem q := fun hq ↦ .inl (.inl hq)
  refine ⟨hthere.entryOk hrt hdisp (fun q hq ↦ hstk (hscr q hq)) fun q hq ↦ ?_, fun q hq hl ↦ (hvtq q hq).2.2.2 (hWS (hlateW hl)),
    fun q hq ↦ ?_, fun i hi q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hvtq q hq
    refine ⟨a1, a2, fun hs ↦ a3 ((stk_iff he).mp (hscr q hs)), fun ⟨r, hr', hin⟩ ↦ a4 ?_⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact .inr (.inr (.inr (.inl ⟨i, hi, hin⟩)))
    · obtain rfl := List.mem_singleton.1 hr'
      exact .inl (.inr (.inr ⟨i, hi, hin⟩))
  · exact ⟨fun hs ↦ hstk hs (hdisp.shared_of_id hq), (hdisp.id_off hq).1, (hdisp.id_off hq).2⟩
  · refine ⟨fun hs ↦ hstk hs (.inr (.inr (.inr (.inl ⟨i, hi, hq⟩)))), fun e ↦ ?_, fun hm ↦ ?_⟩
    · exact (hdisp.apart q (.inr (.inl (by rw [e]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))).2.2.2.1 i hi hq
    · exact (hdisp.apart q (.inl ⟨hT, .inl hm⟩)).2.2.2.1 i hi hq
  · exact ⟨fun hs ↦ hstk hs (Disp.shared_of_ro hT hq), fun e ↦ hthere.itRo ((show q = c.X.it from e) ▸ hq), fun hm ↦ hthere.ro_not_W hdisp hT hq (.inl ⟨hT, .inl hm⟩)⟩
  · have hw := hlateW hq
    have ha := hdisp.apart q (.inl hw)
    exact ⟨fun hs ↦ hstk hs (hWS hw), fun e ↦ hdisp.it_poolW ((show q = c.X.it from e) ▸ hw), ha.1, ha.2.1⟩

/-- **After an opened dispatch**, away from the cuts again: the run holds with the runtime `σ'` and the lines `lines'` that the dispatch left, with the blocks `nb` that its claims kept. -/
theorem Away.openedN (he : Entry c) (h : Away k c A P g st0 W lines bl σc d) (hT : 2 ≤ c.X.T) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp)
    (hr : rspOf d = c.base + 16#64) (hsl : ProverX64V3Clmul.DispKit.slotsOk K.kit = true) (hpos : ∀ b ∈ bl, 0 < b.2) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) {d2 : DataMem} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st' : MachineState}
    (hlv : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live)
    (E : ProverX64V3Clmul.DispKit.OpenEnd K.kit k c σc lines Bf d d2 σ' lines' st')
    (hnl : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ p, InRange b.1 b.2 p → RtMem σc c.X.T lines d.dmem p)
    {nb : List Region} (hnb : NewBlocks c σc lines d σ' lines' nb) :
    Away k c A P g st0 (fun q ↦ W q ∨ InRange c.base 2008 q) lines' (nb ++ bl) σ' st'.data := by
  have hrun := h.run
  have hdisp := hrun.disp
  have H := openPre_of (K := K) he hrun hT hvt hr
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ 2008 ∧ 0 < s.2.1 := fun s hs ↦ by
    have := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at this
    omega
  have hL : CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ' lines' st'.data.dmem := E.since
  have hRt : ∀ {q}, Loose σc c.X.T lines [] d.dmem q → RtMem σc c.X.T lines d.dmem q := fun hq ↦
    hq.elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hfS : ∀ {q}, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q := fun hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hnRt : ∀ {q}, c.X.Fixed d.dmem q → ¬ RtMem σc c.X.T lines d.dmem q := by
    rintro q hf (hr | hr | ⟨i, hi, hr⟩)
    · exact (hdisp.own q (hfS hf)).1 hr
    · exact not_isNone_of_isSome (hdisp.mapped q (hfS hf)) hr
    · exact hdisp.linesApart i hi q hr hf
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.array (hdisp.pool hT).pool).2
  have hlateW : ∀ {q}, LateFree σc c.X.wp c.X.T c.X.tbs q → c.X.PoolW d.dmem q := fun {q} hq ↦ by
    rcases hq with hq | ⟨i, -, hi, hq⟩
    · exact ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr hq)⟩
    · refine ⟨hT, .inl ⟨hT, .inr (.inl ?_)⟩⟩
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hpnw
      unfold InRange workerBytes at hq ⊢
      unfold workerBytes at h1
      bv_omega
  -- What the dispatch's own code writes: the frame, the callees' stack, `IN_TASK`, the pool.
  have hDW : ∀ q, DispW K c d q → InRange c.base 2008 q ∨ InRange c.lo (c.S - 8) q ∨ q = c.X.it ∨ c.X.PoolW d.dmem q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨s, hs, hin⟩ | ⟨hT, hq⟩ | hq
    · exact .inr (.inr (.inl hq))
    · change InRange c.base 16 q at hq
      exact .inl (by unfold InRange at hq ⊢; omega)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hsl8 s hs
      have hb := toNat_add_ofNat c.base s.1 (by omega)
      have hb' := toNat_add_ofNat (c.base + BitVec.ofNat 64 s.1) j (by rw [hb]; omega)
      refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb', hb]
      omega
    · exact .inr (.inr (.inr ⟨hT, .inl hq⟩))
    · exact .inr (.inl hq)
  have hfrS : ∀ {q}, InRange c.base 2008 q → scratchRet c.m0 c.n q := fun hq ↦ frame_scratch he (by unfold InRange at hq ⊢; omega)
  have hitF : c.X.Fixed d.dmem c.X.it := .inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))
  have hit0 : d.dmem.get? c.X.it = some 0 := by
    have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hdisp.pub.inTask) 0 (by decide)
    rwa [BitVec.add_zero] at this
  -- A fixed byte off the pool's is as at the head.
  have hag : ∀ q, c.X.Fixed d.dmem q → ¬ c.X.PoolW d.dmem q → st'.data.dmem.get? q = d.dmem.get? q := fun q hf hn ↦ by
    by_cases hi : q = c.X.it
    · rw [hi]; exact E.it.trans hit0.symm
    refine E.same q fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · rcases hDW q hx with hx | hx | hx | hx
      · exact hrun.stackX q (.inl (hfrS hx)) (hfS hf)
      · exact hrun.stackX q (.inl (he.out_stack hx).1) (hfS hf)
      · exact hi hx
      · exact hn hx
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact (hrun.blOff b hb q hin).1 (hfS hf)
    · exact hn (hlateW hx)
    · exact hnRt hf hx
  have hst : 2 ≤ c.X.T → c.X.Started d.dmem st'.data.dmem := fun _ ↦ .of_since hL hdisp.thr
  have hready : ProverAsm.Statement.Commit.X64.PoolReady σ' c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines'⟩ st'.data.dmem :=
    poolReady_of_since (sc := ⟨c.X.tbs, c.X.off, lines⟩) H.E (fun _ ↦ hL) hL.threads (fun b hb hne _ ↦ hlv b hb hne) E.tls (fun _ ↦ E.idle)
      fun q hq _ ↦ by
        have hq' : ProverX64V3Clmul.Runtime.Statics q ∨ InRange c.X.cell 8 q := by
          rcases hq with hq | hq | hq | hq
          · exact .inl (.inl hq)
          · exact .inl (.inr (.inl hq))
          · exact .inr hq
          · exact .inl (.inr (.inr hq))
        exact hag q (.inr (.inr (.inl (hq'.imp id .inr)))) fun hw ↦ have ha := hdisp.apart q (.inl hw); hq'.elim ha.1 ha.2.1
  have hdisp' : DispAt c.X σ' lines' st'.data.dmem :=
    hdisp.of_step_pool hL.threads (fun q hf ↦ E.kept q (hnRt hf) (hdisp.mapped q (hfS hf))) hag hst
      (fun _ ↦ { hready.1.2.1 hT with itApart := fun hq ↦ hdisp.it_poolW (Disp.poolW_since hst ⟨hT, .inl hq⟩) })
      (fun q hf ho ↦ hnRt hf (hRt (hL.own q ho))) E.tls (fun i hi q hq ↦ hRt (hL.lines i hi q hq)) E.rt.2.1 E.rt.2.2
  have hf : Frame c.rt σc σ' (fun q ↦ DispW K c d q ∨ Bf q ∨ LateFree σc c.X.wp c.X.T c.X.tbs q)
      (fun q ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) d st'.data := by
    refine ⟨fun q hq hm ↦ E.kept q (fun h' ↦ h'.elim (fun h' ↦ hq (.inl h')) fun h' ↦ h'.elim
      (not_isNone_of_isSome hm) fun h' ↦ hq (.inr h')) hm, E.rt.1, E.rt.2.1, fun q hq ↦ E.same q fun h' ↦ hq ?_, fun q hq ↦ hRt (hL.own q hq),
      E.rt.2.2, hL.threads⟩
    rcases h' with h' | h' | h' | h' | h' | h'
    · exact .inr (.inl (.inl h'))
    · exact .inr (.inl (.inr (.inl h')))
    · exact .inr (.inl (.inr (.inr h')))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl h'))
  have hrun' : RunAt c lines' (nb ++ bl) (sp1 c) σ' st'.data := by
    refine RunAt.dispatchW (nb := nb) he hrun hf (fun q hq ↦ ?_) (fun b hb _ hne ↦ hlv b hb hne) hdisp' (fun i hi q hq ↦ ?_) (fun _ ↦ hL) hnl hpos
      hnb
    · rcases hq with hq | hq | hq
      · rcases hDW q hq with hq | hq | hq | hq
        · exact .inl (hfrS hq)
        · exact .inl (he.out_stack hq).1
        · exact .inr (.inl (.inr (.inl (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))
        · exact .inr (.inl (.inl hq))
      · exact .inr (.inr (hBf q hq))
      · exact .inr (.inl (.inl (hlateW hq)))
    · rcases hRt (hL.lines i hi q hq) with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inr (.inr h1)))
  have hrel : ∀ q, RtMem σc c.X.T lines d.dmem q → c.σ.own q ∨ Unm c.m0 q ∨ oldLine c q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨i, hi, hin⟩
    · exact hrun.born (.inl hq)
    · exact hrun.born (.inr hq)
    · exact hrun.linesFrom i hi q hin
  have hPo : ∀ {q}, c.X.PoolW d.dmem q → Out c q := fun hq ↦ .inr (.inr (.inl (Disp.poolW_since hrun.started hq)))
  refine h.step E.kept (fun q hq ↦ rel_of_born (hrel q hq)) E.same (W' := InRange c.base 2008) (fun q hq ↦ ?_) (fun q hq ↦ .inl hq) hrun' E.df
  rcases hq with hq | hq | hq | hq
  · rcases hDW q hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl (.inr (.inl hq)))
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))))
    · exact .inr (.inl (hPo hq))
  · obtain ⟨b, hb, hin⟩ := hBf q hq
    exact .inr (hrun.block_out hb hin)
  · exact .inr (.inl (hPo (hlateW hq)))
  · exact .inr (born3_out (hrel q hq))

/-- **After an opened dispatch**, `Away.openedN` with no new block: the run holds with the runtime `σ'` and the lines `lines'` that the dispatch left. -/
theorem Away.opened (he : Entry c) (h : Away k c A P g st0 W lines bl σc d) (hT : 2 ≤ c.X.T) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp)
    (hr : rspOf d = c.base + 16#64) (hsl : ProverX64V3Clmul.DispKit.slotsOk K.kit = true) (hpos : ∀ b ∈ bl, 0 < b.2) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) {d2 : DataMem} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {st' : MachineState}
    (hlv : ∀ b ∈ σc.live, (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live)
    (E : ProverX64V3Clmul.DispKit.OpenEnd K.kit k c σc lines Bf d d2 σ' lines' st')
    (hnl : ∀ b ∈ σ'.live, b ∉ σc.live → ∀ p, InRange b.1 b.2 p → RtMem σc c.X.T lines d.dmem p) :
    Away k c A P g st0 (fun q ↦ W q ∨ InRange c.base 2008 q) lines' bl σ' st'.data :=
  h.openedN he hT hvt hr hsl hpos hBf hlv E hnl (nb := []) fun _ hb ↦ absurd hb List.not_mem_nil

end

#guard_axioms openPre_of
#guard_axioms Away.openedN
#guard_axioms Away.opened

end ProverX64V3Clmul.KeccakGkr.Prove
