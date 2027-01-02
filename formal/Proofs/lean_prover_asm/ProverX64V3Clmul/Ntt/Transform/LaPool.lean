module

public import ProverX64V3Clmul.Ntt.Transform.LaRows
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import ProverX64V3Clmul.Ntt.Transform.PoGathered
public import ProverX64V3Clmul.Ntt.Transform.WpPasses
import ProverAsm.Heavy

/-!
# `transform`: the first pass on a lane-major message, on the pool, to its end (452)

- `Call.PoolAt.lanes`: from 619 to the end of the wait, with the site and the record at 619.
- `Call.WaitSame.lateP`: the record after the release of the pool's locks, for any site and job.
- `Call.PoolAt.tail`: from 619 to `Call.Tail`, the end of the pass, with the source's tag `3`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

public section

section
variable [Host] {Stp : MachineState → Prop} {k kg kr ka kf ks kl k0 k1 k2 kt Sc S : Nat} {c : Call} {it ev tb : BitVec 64} {σ : RtState}
  {stream : Bool} {s0 m : MachineData} {st : MachineState} {d : DataMem} {g : Nat → BitVec 64}

/-! ## The ghost of the thread's block -/

/-- A ghost that no pass's fact names, `30`. -/
theorem Call.GaN.block {d' : MachineData} (h : c.GaN Sc it g d') (x : BitVec 64) : c.GaN Sc it (setG g 30 x) d' := by
  obtain ⟨hD, h83, h84, h86, h87, hV⟩ := h
  have ne : ∀ j, j ≠ 30 → setG g 30 x j = g j := fun j hj => setG_ne hj
  refine ⟨⟨hD.df, hD.plan.congr fun j hj => ne j (by omega), ?_, ?_, ?_, ?_, hD.mem, hD.rt⟩, ?_, ?_, ?_, ?_,
    hV.congr fun j hj => ne j (by omega)⟩
  · rw [ne 80 (by decide), ne 2 (by decide)]; exact hD.layer
  · rw [ne 81 (by decide)]; exact hD.addr
  · rw [ne 82 (by decide)]; exact hD.tag
  · rw [ne 17 (by decide), ne 19 (by decide)]; exact hD.stk
  · rw [ne 83 (by decide)]; exact h83
  · rw [ne 84 (by decide)]; exact h84
  · rw [ne 86 (by decide)]; exact h86
  · rw [ne 87 (by decide)]; exact h87

omit [Host] in
theorem block_free : stFree (some 30) c619.S = true ∧ stFree (some 30) c728.S = true ∧
    ∀ x ∈ gaRs, x.1 ≠ 30 := by
  decide +kernel

/-- **The facts of a pass** (`Call.WAt`) for the first pass, the ghost `30` the thread's block. -/
theorem Call.DAt.wAt {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {R : BitVec 64 → Prop} (hp : Pre c)
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel R)) (h : c.DAt Sc it g st.data)
    (h30 : g 30 = it - addrOf inTaskDtpoffLabel) : c.WAt it c.a.start 3 g st.data := by
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have h2 : g 2 = BitVec.ofNat 64 c.a.start :=
    ofNat_of_toNat ((congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx)
  refine ⟨h.df, h.plan.planW, h.layer.trans h2, h.addr, h.tag, h.stk, ?_⟩
  rw [h30, h.addr, BitVec.sub_add_cancel]

/-! ## From 619 to the end of the wait -/

/-- **At 619 the record holds** at the site's runtime. -/
theorem Call.PoolAt.lateP (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own))
    (hlive : σ.live = c.σ.live) (h : PoolSite passSite c it c.sc.lines σ s.data) :
    c.LateP it σ c.sc.lines s.data.dmem := by
  have hD : c.DAt Sc it g s.data := hA.p.1.1
  refine hD.memAt.lateP hp hSc hsh (fun q h1 h2 => hA.kept.getRt h1 h2) h.rt h.since.threads hlive (fun q hq => ?_)
    h.ready.1.2.2.2.1
  rcases h.since.own q hq with hx | ⟨_, hx, -⟩
  · exact hx
  · exact absurd hx List.not_mem_nil

/-- **The first pass on the pool**, from directive 619 to the end of the wait, with the site and the record at 619. -/
theorem Call.PoolAt.lanes (P : NumPlaced ks kl k0 k1 k2 kt)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hok : StopsOk Stp)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 2384 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hmsg : c.a.msgPtr ≠ 0#64) {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ ev tb stream σ m,
      c.LateP it σ c.sc.lines s.data.dmem ∧ PoolSite passSite c it c.sc.lines σ s.data ∧
        c.Gathered it k S ev tb stream σ s.data.dmem m st) s := by
  obtain ⟨σ, hlive, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  obtain ⟨ev, tb, stream, hNt, hI, hal, htl⟩ := Call.PoolAt.inv hp hit harg hSc hin ht hA
  refine (h.to_drain hk passSite_ok hp hs hs.vt hS (by omega) hA.pc).bind fun o ⟨_, E⟩ => ?_
  have hDA := E.dispatchStop hok hk passSite_ok hp hs hs.vt hS h
  have hout : Host.addrOf (k + passSite.ret + passSite.out) = Host.addrOf (k + 678) :=
    congrArg (fun i => Host.addrOf i) (Nat.add_assoc k 660 18)
  -- the window at `drain`'s entry
  have hwin : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S c.sc.lines σ s.data.dmem (c.poView passSite k S σ.thr o.data) q := fun q hq =>
    E.free (stream := stream) h hp hs hin ht hS hNt (.inr hq)
  have hg : (c.gjob ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  refine (dispatch_tasks (y := c.gjob ev tb stream) hd hDA hkg hkr hka hkf (fun short => @NumPlaced.loopCalls (Host.because short) _ _ _ _ _ _ (P.because short) _ _ hkg (Nat.le_refl _))
    (hp.laneOk hA.p.1.1.plan.2.2.2.2.2.2.2.2.2 hmsg ev tb hal) rfl hp.passGp_ok hg (by omega) hroom hp.window_nw
    (fun i hi => (hwin _ (ProverAsm.Runtime.inRange_ofLt hi)).mapped) hnull fun stk mem P => ?_).mono
    fun st h' => h'.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨ev, tb, stream, σ, _, Call.PoolAt.lateP hp hSc hsh hA hlive h, h, h1.trans hout, h2, h3, ⟨o, E⟩, h4, h5⟩
  exact E.gsite h hp hs hin ht htl hS (by omega) hNt hI (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil) rfl
    (hDA.entry stk mem) (hDA.pool stk mem) P

/-! ## The end of the wait -/

/-- The window is data memory at `drain`'s entry. -/
theorem Call.Gathered.win (h : c.Gathered it k S ev tb stream σ s0.dmem m st) (L : c.LateP it σ c.sc.lines s0.dmem)
    (hp : Pre c) (hin : c.InlShared it) : Mapped m.dmem c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := fun i hi => by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨_, _, -, -, ⟨-, -, -, -, -, -, -, hmw⟩, -⟩ := hp.args
  exact E.mem.kept _ (L.core.kept _ (hp.window_quiet hin (ProverAsm.Runtime.inRange_ofLt hi)).1 (hmw i hi))

/-- **What the pass leaves as it was**: the bytes off the window, the pool's and its threads', the scratches and the
stack. -/
theorem Call.Gathered.same (h : c.Gathered it k S ev tb stream σ s0.dmem m st) (L : c.LateP it σ c.sc.lines s0.dmem)
    (hp : Pre c) (hin : c.InlShared it) :
    c.WaitSame S σ c.sc.lines (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))) m st.data.dmem := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', ls', P⟩ := id h.post
  obtain ⟨cs, hcs, hrun⟩ := P.run
  intro q h1 h2 h3 h4 h5 h6 h7
  have e1 := (GJob.runClaims_eff (y := c.gjob ev tb stream) hp.passGp_ok hp.window_nw cs hcs.pairwise m.dmem
    (h.win L hp hin)).1 q fun _ _ hw => h7 hw.win
  refine (hrun q fun hx => ?_).trans e1
  rw [E.rdi] at hx
  rcases hx with hx | (hx | hx) | (⟨i, hi, hx⟩ | hx) | ⟨hx | hx | ⟨i, hi, hx⟩, -⟩
  · exact h4 hx
  · exact h5.1 hx
  · exact h5.2 hx
  · exact h2 i hi (.inl hx)
  · exact h6 hx
  · exact h1 hx
  · exact ProverAsm.Runtime.not_none_of_some h3 hx
  · exact h2 i hi (.inr hx)

/-- **The record after a dispatch on the pool**, for any site `X` and job, `s0` the state at the site's first directive,
`d` the memory after the release of the locks. -/
theorem Call.WaitSame.lateP {X : PubSite} {o : MachineState} {job : Job} {eff : Claim → DataMem → DataMem}
    {ls ls' : Nat → BitVec 64 × Nat} {σ' : RtState}
    (h : c.WaitSame S σ ls (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))) m st.data.dmem)
    (E : DrainEntry X c it k S ls σ s0.dmem o m)
    (P : DrainEnd S c.T job 0 eff (CellsLate σ c.wp c.T c.sc.tbs c.sc.off) c.rt σ c.sc.tbs c.sc.off ls m
      { m with dmem := st.data.dmem } σ' ls')
    (hw : Woken c.T c.wp σ.thr m.dmem st.data.dmem) (hj : ∃ j, Waited (reg m .rdi) j st.data.dmem)
    (hS0 : PoolSite X c it ls σ s0) (hX : X.Ok) (L : c.LateP it σ ls s0.dmem) (hp : Pre c) (hin : c.InlShared it)
    (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d) :
    c.LateP it σ' ls' d := by
  have hT := hS0.two
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := P.step
  have rtm : ∀ p, RtMem σ c.T ls m.dmem p → c.RtGone p := fun p hx => L.gone E hx
  have some : ∀ p, ¬ c.RtGone p → (c.m0.dmem.get? p).isSome := fun p hn => by
    cases hm : c.m0.dmem.get? p with
    | none => exact absurd (.inr (.inl (by unfold Unm; rw [hm]; rfl))) hn
    | some v => rfl
  have core : c.LateRt (c.LateW it) σ' ls' st.data.dmem := by
    refine ⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
      ⟨r7.1.trans L.core.threads.1, r7.2.trans L.core.threads.2⟩,
      fun b hb hne => r4 b (L.core.live b hb hne) fun i hi => L.core.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
      fun p hg hm => P.saved.2 p (fun hx => hg (rtm p hx)) (E.mem.kept p (L.core.kept p hg hm)),
      fun p hp0 hu => P.hole p hp0 ?_, fun q hq => ?_, fun _ => ?_, P.ids c.wp E.there.array.1 E.there.vals⟩
    · by_cases hl : b ∈ σ.live
      · exact L.core.fresh b hl hnb p hx
      · exact rtm p (r6 b hb hl p hx)
    · rw [E.mem.same p fun hx => ?_]
      · exact L.core.hole p hp0 hu
      · rcases hx with hx | hx
        · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some (hp.fr_stk (hX.inWr hx))) hu
        · exact ProverAsm.Runtime.not_none_of_some (hp.reads_some (.inl ⟨hT, .inl hx⟩)) hu
    · have ng : ¬ c.RtGone q := fun hx => hq (.inr (.inr (.inr (.inl hx))))
      have nst : ¬ scratchRet c.m0 c.S q := fun hx => hq (.inr (.inr (.inl hx)))
      have npl : ¬ InRange c.pool poolBytes q := fun hx => hq (.inr (.inr (.inr (.inr (.inr ⟨hT, .inl hx⟩)))))
      have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
        npl (BarFix.sub hx ho (by decide))
      refine (h q (fun hx => ng (L.core.own q hx)) (fun i hi hx => hx.elim
        (fun hx => hq (.inr (.inr (.inr (.inr (.inl (cell_region hi hx))))))) fun hx => ng (L.core.lines i hi q hx))
        (E.mem.kept q (L.core.kept q ng (some q ng))) (fun hx => nst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
        ⟨low (by decide), fun hx => hx.elim (low (by decide)) (low (by decide))⟩ (fun hx => hq (.inr (.inr (.inr (.inr
          (.inr ⟨hT, .inr (hx.imp_left fun hx => lateMem_same L.core.threads hx)⟩)))))) fun hx => hq (.inr
            (.inl hx))).trans ((E.mem.same q fun hx => ?_).trans (L.core.mem q hq))
      exact hx.elim (fun hx => nst (hp.fr_stk (hX.inWr hx))) npl
    · have hw' := hw
      rw [L.core.threads.2] at hw'
      exact (L.core.woken hT).trans ((Woken.of_kept fun q hq => E.mem.arr hS0 hX hp hs hq).trans hw')
  exact ⟨core.write hrel.kept (W' := InRange c.pool poolBytes) hrel.far (fun _ hq => hp.pool_quiet hS0 hq)
      fun _ hq => hp.pool_not_id hT hq,
    fun _ => h.words E hS0 hX hp hs hS (fun _ hq hx => (hp.window_off hin hx).1 hq) hj hrel,
    newLive_trans L.new P.new⟩

/-- **The rows after the pass.** -/
theorem Call.Gathered.rows (h : c.Gathered it k S ev tb stream σ s0.dmem m st)
    (L : c.LateP it σ c.sc.lines s0.dmem) (hT : 2 ≤ c.T) (hrl : ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hp : Pre c) (hin : c.InlShared it) (hS : S + drainFrame + 624 ≤ c.S) (hrel : Released c.pool st.data.dmem d) :
    c.RowsAt (c.a.start + c.passG) d := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', ls', P⟩ := id h.post
  obtain ⟨cs, hcs, hrun⟩ := P.run
  refine Call.rows_of_bytes hp fun b hb => ?_
  have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (c.a.w + BitVec.ofNat 64 b) :=
    ProverAsm.Runtime.inRange_ofLt hb
  obtain ⟨hng, hst⟩ := hp.window_quiet hin hq
  have hnp := (hp.window_off hin hq).1
  -- the claim that has the byte
  have ht : (c.gjob ev tb stream).task b < c.passStep / 8 := Call.gjob_task hrl b
  obtain ⟨cl, hcl, h1, h2⟩ := hcs.cover _ (Nat.zero_le _) ht
  have hW : (c.gjob ev tb stream).W cl (c.a.w + BitVec.ofNat 64 b) := ⟨b, hb, rfl, h1, h2⟩
  have e1 := (GJob.runClaims_eff (y := c.gjob ev tb stream) hp.passGp_ok hp.window_nw cs hcs.pairwise m.dmem
    (h.win L hp hin)).2 cl hcl _ hW
  refine (hrel.far _ fun hx => hnp (.inl (.inl ⟨hT, .inl hx⟩))).trans ((hrun _ fun hx => ?_).trans
    (e1.trans (Call.gjob_byte hp hb h1 h2)))
  rw [E.rdi] at hx
  have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 (c.a.w + BitVec.ofNat 64 b) :=
    fun ho hx => hnp (.inl (.inl ⟨hT, .inl (BarFix.sub hx ho (by decide))⟩))
  rcases hx with hx | (hx | hx | hx) | (⟨i, hi, hx⟩ | hx) | ⟨hx, -⟩
  · exact hst (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1
  · exact low (by decide) hx
  · exact low (by decide) hx
  · exact low (by decide) hx
  · obtain ⟨_, _, _, -, -, hI⟩ := hp.inputs hin
    exact (hI _ ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩).2.2.2.1 (cell_region hi hx)
  · exact hnp (hp.lateFree_bytes hT (hx.imp_left fun hx => lateMem_same L.core.threads hx))
  · exact hng (L.gone E hx)

/-! ## To 452 -/

/-- **From the end of the wait to the end of the pass**, `s` the state at 619. -/
theorem Call.Gathered.tail {s : MachineState} (h : c.Gathered it k S ev tb stream σ s.data.dmem m st)
    (hS0 : PoolSite passSite c it c.sc.lines σ s.data) (L : c.LateP it σ c.sc.lines s.data.dmem)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hs : c.PubShared it)
    (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S)
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (c.Tail k it c.a.start 3) st := by
  obtain ⟨_, E⟩ := id h.entry
  obtain ⟨σ', lines', P⟩ := id h.post
  have hX := passSite_ok
  -- the ghost `30` is the thread's block
  obtain ⟨f30, -, hrs⟩ := block_free
  have hA1 : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it)
      (setG g 30 (it - addrOf inTaskDtpoffLabel)) s (rtRel c.σ.own) :=
    hA.update (by decide) hrs f30 (fun _ => Iff.rfl) ⟨hA.p.1.block _, hA.p.2⟩
  have hN := hA1.p.1
  have hWA := hN.1.wAt hp hA1 setG_eq
  -- the registers at the end of the wait
  have hout : k + passSite.ret + passSite.out = k + 678 := Nat.add_assoc k 660 18
  obtain ⟨hsp, haft, hdf⟩ := hX.at_out hk h.regs (by rw [hout]; exact h.pc)
  have haft : ∀ r ∈ [Reg64.r14, .r12], reg st.data r = reg m r := haft
  have hsp : rspOf st.data = c.fbase + 8#64 := by rw [hsp, E.rsp]
  have h14 : reg st.data .r14 = c.pool := (haft _ List.mem_cons_self).trans E.pool
  have h12 : reg st.data .r12 = setG g 30 (it - addrOf inTaskDtpoffLabel) 83 := by
    refine (haft _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (BitVec.eq_of_toNat_eq ?_)
    exact E.regs.2.trans hN.2.1.symm
  -- nothing of the entry's memory is gone but what the claims may release
  have hgone : KeptOff c.RtGone s.data.dmem st.data.dmem := fun q hn hm =>
    P.saved.2 q (fun hx => hn (L.gone E hx)) (E.mem.kept q hm)
  have own : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q := by
    rintro q (hq | rfl)
    · exact (hp.regs_off harg hS hq).1
    · exact hit.2.1
  have hW := h.same L hp hin
  refine (win_join hk (E.env_wf hS0 hp hs P.saved.2) h.pc hsp h14
    (hW.waitEnd E hS0 hX hp hs hS fun _ hq hx => (hp.window_off hin hx).1 hq)).mono
    fun st' ⟨p1, p2, p3, p4, hrel⟩ => ⟨⟨setG g 30 (it - addrOf inTaskDtpoffLabel), ?_⟩, σ', lines',
      hW.lateP E P h.woken h.waited hS0 hX L hp hin hs hS hrel,
      h.rows L hS0.two hA.p.1.1.plan.2.2.2.2.2.2.2.2.2 hp hin hS hrel⟩
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (pCut 619 c619.ret regsN) (c.PoolAt Sc it)
      (setG g 30 (it - addrOf inTaskDtpoffLabel)) s (rtRel c.σ.own) := by
    rw [← c619_cut]
    exact hA1
  refine Call.at452_of hp hA' (fun _ hq => .inl hq) hWA hN.2.1 p1 p2 (p4.trans h12) (p3.trans hdf)
    (fun q hn hm => hrel.kept q (hgone q hn hm)) (fun q hq => hp.regs_gone hit hin hs hc (own q hq) hq)
    fun q hq hw => ?_
  obtain ⟨e1, e2⟩ := hW.regs_same E hS0 hX hp hit harg hs hin hc hcp hS hq hw
  rw [hrel.far q e2, e1]

/-- **The first pass on the pool, from 619 to its end** (452), for a lane-major message. -/
theorem Call.PoolAt.tail (P : NumPlaced ks kl k0 k1 k2 kt)
    (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hok : StopsOk Stp)
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 2384 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hmsg : c.a.msgPtr ≠ 0#64) {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Tail k it c.a.start 3 st) s := by
  refine (Call.PoolAt.lanes P hk hkg hkr hka hkf hok hnull hp hit harg hSc hsh hs hin ht hS hroom hd hmsg hA).bind
    fun st h => ?_
  rcases h with h | ⟨ev, tb, stream, σ, m, L, hS0, hG⟩
  · exact .done _ (.inl h)
  · exact (hG.tail hS0 L hk hp hit harg hs hin hc hcp hS hA).mono fun _ h => .inr h

end

end

#guard_axioms Call.Gathered.tail
#guard_axioms Call.PoolAt.tail

end ProverX64V3Clmul.Ntt.Transform
