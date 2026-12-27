module

public import ProverX64V3Clmul.Ntt.Transform.HaEnd
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: from directive 1246 to the return

- `Call.Handed.record`: after the wait and the release of the locks, the runtime's record (`Call.LateRt`), the `Pool`'s
  words (`PoolWords`), and the new live blocks: the job's heap and the workers' lines.
- `Call.HandAt.returns`: the run from 1246 to the return address, with `TransformPost`. No pass was deferred.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

public section

section
variable [Host] {k kh S Ss : Nat} {c : Call} {it : BitVec 64} {ls ls' : Nat → BitVec 64 × Nat} {σ σ' : RtState}
  {Bad : BitVec 64 → Prop} {bs : List Nat} {s m : MachineData} {st : MachineState} {d : DataMem}

/-- What the runtime may change from `drain`'s entry on may be released since `transform`'s entry. -/
theorem Call.LateRt.gone_of {W : BitVec 64 → Prop} {m : MachineData} (L : c.LateRt W σ ls s.dmem)
    (hk : Kept s.dmem m.dmem) {p : BitVec 64} (hx : RtMem σ c.T ls m.dmem p) : c.RtGone p := by
  rcases hx with hx | hx | ⟨i, hi, hx⟩
  · exact L.own p hx
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hk p (L.kept p hn ?_)) hx
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  · exact L.lines i hi p hx

/-- **A block of the entry** that was no worker's line is no line later. -/
theorem Call.LateRt.old_ne {W : BitVec 64 → Prop} (L : c.LateRt W σ ls d) (hp : Pre c) {b : BitVec 64 × Nat}
    (hb : b ∈ c.σ.live) (hne : ∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) {i : Nat} (hi : i < c.T) :
    b ≠ lineBlock (ls i) := fun e => by
  have hla : LiveApart c.σ c.m0.dmem := hp.pre.2.2.1.2.2.1
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hbm := hla.2.2 b hb
  have hq : InRange b.1 b.2 b.1 := by simpa [InRange] using hbm.2.2.2.2.1
  rcases L.lines i hi b.1 (by rw [← e]; exact hq) with hx | hx | ⟨j, hj, hx⟩
  · refine hla.1 b hb 0 hbm.2.2.2.2.1 ?_
    rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _]
    exact hx
  · exact ProverAsm.Runtime.not_none_of_some (BarFix.mapped hbm.1 hq) hx
  · have h0 : 0 < (c.sc.lines j).2 := by
      have hx : (b.1 - (lineBlock (c.sc.lines j)).1).toNat < lineBytes * (c.sc.lines j).2 := hx
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; omega
    have hl := ((hPR.1.2.2.2.1 j hj).2.1 h0)
    exact Fragment.not_apart hbm.2.1 (hla.2.2 _ hl).2.1 hq hx (live_apart hla.2.1 b hb _ hl (hne j hj))

/-- **After the wait and the release**, `d` the memory: the record, the `Pool`'s words and the new live blocks. -/
theorem Call.Handed.record (H : c.Handed it k S ls σ s.dmem m σ' ls' bs st) (h : c.HandAt Ss it ls σ s) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d) :
    c.LateRt (c.HandW it) σ' ls' d ∧ PoolWords c.pool c.wp c.T d ∧
      NewLiveIn c.σ σ' c.T c.sc.lines ls' (c.H st.data.dmem) := by
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have L := h.late.core
  have PP := h.site.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := H.step
  have rtm : ∀ p, RtMem σ c.T ls m.dmem p → c.RtGone p := fun p hx => L.gone_of E.mem.kept hx
  have some : ∀ p, ¬ c.RtGone p → (c.m0.dmem.get? p).isSome := fun p hn => by
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have core : c.LateRt (c.HandW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans L.threads.1, r7.2.trans L.threads.2⟩,
      fun b hb hne => r4 b (L.live b hb hne) fun i hi => L.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => H.kept p (fun hx => hg (rtm p hx)) (E.mem.kept p (L.kept p hg hm)),
      fun p hp0 hu => H.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_⟩
    · by_cases hl : b ∈ σ.live
      · exact L.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · rw [E.mem.same p fun hx => ?_]
      · exact L.hole p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (handSite_ok.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨two, .inl hx⟩)) hu
    · have n1 : ¬ c.LateW it q := fun hx => hq (.inl (.inl hx))
      have ng : ¬ c.RtGone q := fun hx => n1 (.inr (.inr (.inr (.inl hx))))
      have nst : ¬ scratchRet c.m0 c.S q := fun hx => n1 (.inr (.inr (.inl hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => n1 (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hx⟩)))))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      refine (H.same q (fun hx => ng (L.own q hx)) (fun i hi hx => hx.elim
        (fun hx => n1 (.inr (.inr (.inr (.inr (.inl (cell_region hi hx))))))) fun hx => ng (L.lines i hi q hx))
        (E.mem.kept q (L.kept q ng (some q ng))) (fun hx => nst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
        ⟨low (by decide), fun hx => hx.elim (low (by decide)) (low (by decide))⟩ (fun hx => n1 (.inr (.inr (.inr (.inr
          (.inr ⟨two, .inr (hx.imp_left fun hx => lateMem_same L.threads hx)⟩)))))) fun hx => hq (.inr
            (hx.imp_right .inl))).trans ((E.mem.same q fun hx => ?_).trans (L.mem q fun hx => hq (.inl hx)))
      exact hx.elim (fun hx => nst (hp.fr_stk (handSite_ok.inWr hx))) npl
    · have hw := H.woken
      rw [L.threads.2] at hw
      exact (L.woken two).trans ((Woken.of_kept fun q hq => E.mem.arr h.site handSite_ok hp hs hq).trans hw)
  refine ⟨core.write hrel.kept (W' := InRange c.pool poolBytes) hrel.far fun q hq => ?_,
    H.same.words E h.site handSite_ok hp hs hS (fun _ hq => hp.job_off hP two (.inl hq)) H.waited hrel,
    fun b hb hn => ?_⟩
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨two, .inl hq⟩
    obtain ⟨-, a2, a3, a4, -⟩ := hp.pool_off (.inl hr)
    exact ⟨not_gone a2 (hp.reads_some hr) a4, a3, a4, fun _ hx =>
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hb.2
        (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hx hq,
      .inl (.inl (.inr (.inr (.inr (.inr (.inr ⟨two, .inl hq⟩))))))⟩
  · by_cases hl : b ∈ σ.live
    · exact H.new b hb (.inr ((h.late.new b hl hn).resolve_left List.not_mem_nil))
    · exact H.new b hb (.inl hl)

/-! ## The frame's end -/

/-- **`transform` from `hand_over`'s dispatch to the return.** -/
theorem Call.HandAt.returns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hso : c.SinkOff it) (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) (hSs : Ss + 32 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {s : MachineState}
    (h : c.HandAt Ss it ls σ s.data) (hpc : s.pc = Host.addrOf (k + 1246)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data) s := by
  refine (h.handed hk hkh hp hP hBad hs hv hin hso hS hbud hSs hd hst hC hfr hpc).bind fun st h' => ?_
  rcases h' with h' | ⟨m, σ', ls', bs, H⟩
  · exact .done _ (.inl h')
  obtain ⟨_, E⟩ := id H.entry
  have two := h.site.two
  have hjo := hP.2.2.2.2.2.2.1
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hWP : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq => hp.job_off hP two (.inl hq)
  have hWS : ∀ q, scratchRet c.m0 c.S q → ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := fun _ hq =>
    hp.job_off hP two (.inr hq)
  -- the registers and the frame at the end of the wait
  obtain ⟨hsp, haft, hdf⟩ := handSite_ok.at_out hk H.regs H.pc
  have haft : ∀ r ∈ [Reg64.rbx, .rbp], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have hbx : reg st.data .rbx = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have hbp : (reg st.data .rbp).toNat % 256 = 0 := by
    rw [haft _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact E.regs
  have fw : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt m.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun ho hw => hw.of_agree fun i hi => by
    rw [po_off]
    exact H.same.frame E h.site handSite_ok hp hs hS hWS (by omega) (by omega)
  have hpc' : st.pc = Host.addrOf (k + 1306) :=
    H.pc.trans (congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 1287 19))
  refine (hand_join hk (E.env_wf h.site hp hs H.kept) hpc' hsp hbx (fw (by decide) (E.mem.lockw 104 rfl))
    (H.same.waitEnd E h.site handSite_ok hp hs hS hWP)).bind fun s1 ⟨p1, p2, p3, p4, hrel⟩ => ?_
  obtain ⟨R, hPW, hnew⟩ := H.record h hp hP hs hS hrel
  -- a byte of the frame after the release
  have fs : ∀ {i : Nat}, 28 ≤ i ∧ (i < 104 ∨ 112 ≤ i) ∧ i < 632 →
      s1.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = s.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) :=
    fun {i} hi => by
      have hfr := ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi.2.2
      have hnp : ¬ InRange c.pool poolBytes (c.fbase + BitVec.ofNat 64 i) := fun hx =>
        (h.site.stack_off hp hs (hp.fr_stk hfr)).1 ⟨two, .inl hx⟩
      have ha : (c.fbase + BitVec.ofNat 64 i).toNat = c.fbase.toNat + i := po_add (by omega)
      refine (hrel.far _ hnp).trans ((H.same.frame E h.site handSite_ok hp hs hS hWS (by omega) hi.2.2).trans
        (E.mem.same _ fun hx => hx.elim (hand_inWr hp.fr_nw (by omega) (by omega)) hnp))
  have word : ∀ {o v : Nat}, 28 ≤ o ∧ (o + 8 ≤ 104 ∨ 112 ≤ o) ∧ o + 8 ≤ 632 → WordAt s.data.dmem (c.fr o) 8 v →
      WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw => by
    have hw : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := hw
    refine hw.of_agree fun i hi => ?_
    rw [po_off]
    exact fs (by omega)
  have hitw : WordAt s1.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat := (fw (by decide) E.mem.itw).of_agree
    fun i hi => hrel.far _ fun hx => (h.site.stack_off hp hs (hp.fr_stk (by
      rw [po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))).1 ⟨two, .inl hx⟩
  -- the job's bytes at the end of the wait
  have jOff : ∀ {q}, JobByte c.J c.H st.data.dmem q → JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q := fun hq =>
    hq.elim (fun hq => .inl (.inl hq)) fun hq => (H.grown _ hq).imp_left .inr
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads fun q (hq : JobByte c.J c.H st.data.dmem q) =>
    hrel.far q fun hx => hWP q (.inl (.inl ⟨two, .inl hx⟩)) (jOff hq)
  have eH : c.H s1.data.dmem = c.H st.data.dmem := eH
  obtain ⟨d, e1, e2⟩ := H.rel
  obtain ⟨deep, maxG, g1, g2, g3, g4⟩ := h.plan
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  have E1 : c.EndAt it false bs ls' σ' s1.data := by
    refine ⟨p2, p3.trans hdf, by rw [p4]; exact hbp, R, fun _ => hPW, by rw [eH]; exact hnew,
      fun b hb => H.heap b (by rw [← eH]; exact hb), fun q ⟨b, hb, hx⟩ => H.grown q ⟨b, by rw [← eH]; exact hb, hx⟩,
      ⟨H.order, (ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre).2.1⟩, ⟨d, e1, fun q hq => ?_⟩,
      fun hlt => absurd h.whole (Nat.ne_of_lt hlt), fun q hq => ?_, fun y hy => word ?_ (h.saved y hy),
      word (by decide) h.res, deep, maxG, g1, g2, g3, fun e => absurd e Bool.false_ne_true,
      fun y hy => word ?_ (g4 y hy), fun r hr l hl j hj => ?_⟩
    · by_cases hj : JobByte c.J c.H st.data.dmem q
      · exact (hrel.far q fun hx => hWP q (.inl (.inl ⟨two, .inl hx⟩)) (jOff hj)).trans (e2 q fun hx => hx.2 hj)
      have hq : ¬ c.EndW it q := fun hx => hq ⟨fun h => hj ((hiff q).1 h), hx⟩
      have hD : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := fun hx => hq (.inl hx)
      have hi : q ≠ it := fun hx => hq (.inr (.inr (.inr hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => hD (.inr (.inr (.inr (.inl (.inl ⟨two, .inl hx⟩)))))
      have nW : c.LateS it q → InRange (rspOf c.m0) 8 q := fun hx => Classical.byContradiction fun hn =>
        (hx.free hp hn hi).elim hD fun hx => hq (.inr (hx.imp_right .inl))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      -- not a byte of the return address, for what the dispatch frees
      have nRet : InRange (rspOf c.m0) 8 q → ¬ q.toNat < c.fbase.toNat + 8 := fun hx => by
        rw [← top] at hx
        have hx : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hx
        rw [po_in (by decide) (by omega)] at hx
        omega
      refine (hrel.far q npl).trans (e2 q fun ⟨hx, _⟩ => ?_)
      rcases hx with hx | hx | hx | hx | hx | hx | ⟨w, hw, hx⟩
      · refine hx ?_
        by_cases hr : InRange (rspOf c.m0) 8 q
        · refine (E.mem.same q fun hw => hw.elim (fun hw => ?_) npl).trans (h.ret q hr)
          have hfr := handSite_ok.inWr hw
          rw [NativeRustcX64.Sym.inRange_iff hB] at hfr
          rw [← top] at hr
          have hr : InRange (c.fbase + BitVec.ofNat 64 624) 8 q := hr
          rw [po_in (by decide) (by omega)] at hr
          exact hand_inWr hB (by omega) (by omega) hw
        · have n1 : ¬ c.LateS it q := fun hx => hr (nW hx)
          refine (E.mem.same q fun hw => hw.elim (fun hw => ?_) npl).trans (h.late.core.mem q n1)
          exact n1 (.inl (.inr (.inr (.inl (hp.fr_stk (handSite_ok.inWr hw))))))
      · obtain ⟨x1, x2⟩ := hp.callee_stk hS E.rsp (BarFix.toRet hx)
        exact nRet (nW (.inl (.inr (.inr (.inl x1))))) x2
      · exact low (by decide) hx
      · exact hx.elim (low (by decide)) (low (by decide))
      · rcases (lateFree_mem (c := c) hp two (hx.imp_left fun hx => lateMem_same h.late.core.threads hx)) with hx | hx
        · exact hD (.inr (.inr (.inr (.inl (.inl hx)))))
        · exact hD (.inr (.inr (.inr (.inl (.inr ⟨two, hx⟩)))))
      · rcases h.late.core.gone_of E.mem.kept hx with hx | hx | ⟨i, hi, hx⟩
        · exact hD (.inr (.inl hx))
        · exact hD (.inr (.inr (.inl hx)))
        · exact hD (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨w, hw, .inl hx⟩)))))
    · refine Eq.trans ?_ (h.ret q hq)
      rw [← top] at hq
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by
        show (c.fbase + BitVec.ofNat 64 624).toNat + 8 ≤ 2 ^ 64
        rw [po_add (by omega)]
        omega) hq
      rw [po_off]
      exact fs (by omega)
    · exact (show ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
        28 ≤ y.2 ∧ (y.2 + 8 ≤ 104 ∨ 112 ≤ y.2) ∧ y.2 + 8 ≤ 632 by decide) y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    · -- the rows
      have hj8 : j < 8 := by
        have hj : j < (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes.length := hj
        rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
      have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
        have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at this
        omega
      refine Eq.trans ?_ (h.win.rows r hr l hl j hj)
      have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
          (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := by
        rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
        exact ProverAsm.Runtime.inRange_ofLt hlt
      obtain ⟨f, f1, f2⟩ := hand_rs (Ss := Ss) E h.site hp hs hin hso hjo hS S0.stk hfr
        ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, by simp [ProverX64V3Clmul.Ntt.HandOver.HoArgs.rs, Call.hoArgs], hq⟩
      exact (hrel.far _ fun hx => f.pool (.inl (.inl ⟨two, .inl hx⟩))).trans
        ((H.same.far E h.site handSite_ok hp hs f.pool f.off.1 f.off.2.2 f.mapped f.stack
          fun hx => hx.elim f1 f2).trans f.same)
  exact (E1.returns hk hp hP hit hsh hs hin hc hcp hso hC hitw p1).mono fun _ hx => .inr hx

end

end

#guard_axioms Call.Handed.record
#guard_axioms Call.HandAt.returns

end ProverX64V3Clmul.Ntt.Transform
