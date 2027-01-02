import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Witness.StopConditions
import ProverAsm.Witness.FullBuild
import ProverAsm.Heavy

/-!
# From the launch of the segments' dispatch to `POOL`'s setup, where the heap is full (x86-64)

- `launch_setup`: with no pool, the dispatch of `segments::run` comes from its launch (2006) to the entry of `POOL`'s setup, with the setup's precondition; only its stack and `IN_TASK` are written;
- **`launch_system`**: with a full heap the conditions on the system (`SetupSystem`) hold for the runs from the launch. Each run comes to the setup's entry, and from there it stops at the first allocation.

**Nothing here is about a run that completes the setup.**
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall (FrameFit SiteG wakeSt_stk)
open ProverX64V3Clmul.Pool.SegRun
open ProverX64V3Clmul.DispKit
open ProverAsm.Witness.StopRun
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.X64.PoolInit (initStack threadIdCounterLabel)

/-- What the dispatch writes before the setup: the call's stack and `IN_TASK`. -/
def KickW [Host] (c : SegRun.Top.Ctx) (tb : BitVec 64) (q : BitVec 64) : Prop := scratchRet c.m0 (c.S + segRunFrame) q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q

section
variable [Host] {I : Image} {c : SegRun.Top.Ctx} {σ : RtState} {tb : BitVec 64} {off Si : Nat} {line : BitVec 64 × Nat} {d : DataMem}

/-- **The launch comes to `POOL`'s setup.** -/
theorem launch_setup {k : Nat} (hp : NativeRustcX64.Placed code k) (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (h16 : 8 ≤ c.S + WalkMem.walkFrame) (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Kraken.label! poolInitLabel ∧ ProverAsm.Runtime.PoolInitPre c.rt Si σ c.threads tb off s.data ∧ SetupStack I Si σ tb line s.data ∧
      (∀ q, scratchRet s.data Si q → scratchRet c.m0 (c.S + segRunFrame) q) ∧ Kept d s.data.dmem ∧ SameOutside d s.data.dmem (KickW c tb)) st := by
  have hlo := hF.lo
  have hhi := hF.hi
  have base : (c.R - 16#64).toNat = c.R.toNat - 16 := by
    rw [BitVec.toNat_sub]
    have := c.R.isLt
    simp only [BitVec.toNat_ofNat]
    omega
  have e8 : c.R - 16#64 + 8#64 = c.R - 8#64 := by bv_omega
  have e16 : c.R - 16#64 + 16#64 = c.R := by bv_omega
  -- the walk's frame is on the call's stack
  have fr : ∀ {q}, InRange (c.R - 16#64) coldFrame q → scratchRet c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ (stk_iff c d q).1 (by
    have h2 := hF.stkBase
    have := q.isLt
    unfold Pool.FinishCall.stk InRange at *
    unfold coldFrame at hq
    rw [BitVec.toNat_sub, base] at hq
    rw [BitVec.toNat_sub, h2]
    omega)
  have low : ∀ {q}, InRange (c.R - 16#64) 16 q → InRange (c.R - 16#64) coldFrame q := fun hq ↦ Nat.lt_of_lt_of_le hq (show 16 ≤ coldFrame by decide)
  have fnw : NoWrap (c.R - 16#64) coldFrame := by unfold NoWrap coldFrame; omega
  refine (seg_head (F := site c (noPool tb off 0) σ (fun _ ↦ line) d) hp (h.headPlace hF) hit hwit hpc hrsp hmem).bind fun st1 ⟨hpc1, hrsp1, hdf1, hbx1, hk1, hs1⟩ ↦ ?_
  have hpc1 : st1.pc = Host.addrOf (k + 2024) := by
    rcases hpc1 with ⟨hpc1, -⟩ | ⟨-, hT⟩
    · exact hpc1
    · exact absurd hT (Nat.not_lt.2 h.two)
  have hk1 : Kept d st1.data.dmem := hk1
  have hs1' : SameOutside d st1.data.dmem (KickW c tb) := fun q hq ↦ hs1 q fun hi ↦ hq (.inr hi)
  obtain ⟨cold1, -⟩ := h.same hk1 hs1'
  have hPr : (addrOf poolLabel, 16) ∈ imageRegions I tb := Obj.region (setupObj_in h.sub pool_obj)
  have hPn : NoWrap (addrOf poolLabel) 16 := h.link.noWrap hPr
  have p12 : ∀ i < 12, InRange (addrOf poolLabel) 16 (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦ ProverAsm.Runtime.inRange_add (by omega)
  have key : ∀ m, AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data m → ProverAsm.Runtime.PoolInitPre c.rt Si σ c.threads tb off m ∧ SetupStack I Si σ tb line m ∧
      (∀ q, scratchRet m Si q → scratchRet c.m0 (c.S + segRunFrame) q) ∧ Kept d m.dmem ∧ SameOutside d m.dmem (KickW c tb) := fun m hA ↦ by
    have hkm : Kept d m.dmem := fun q hq ↦ hA.kept q (hk1 q hq)
    have hsm : SameOutside d m.dmem (KickW c tb) := fun q hq ↦ (hA.same q fun h' ↦ hq (.inl (fr (low h')))).trans (hs1' q hq)
    have sub : ∀ {q}, scratchRet m Si q → scratchRet c.m0 (c.S + segRunFrame) q := fun {q} hq ↦ by
      refine (stk_iff c d q).1 (wakeSt_stk hF hSi ?_)
      unfold scratchRet at hq
      rw [hA.rsp, e8] at hq
      exact hq
    have hr : rspOf m = c.R - 8#64 := hA.rsp.trans e8
    have stack : SetupStack I Si σ tb line m := by
      refine ⟨⟨?_, ?_, fun i hi ↦ hkm _ (h.stack (sub (ProverAsm.Runtime.inRange_add hi))).1⟩, fun q hq ↦ ⟨(h.stack (sub hq)).2.1, h.stk q (sub hq)⟩,
        fun l hl i hi hq ↦ h.rt.2.2.2.2.2 l hl i hi (sub hq), hA.df.trans (hdf1.trans hdf), ?_⟩
      · rw [hr, hF.fb]; omega
      · rw [hr, hF.fb]; omega
      · rw [hr, hF.fb]; omega
    obtain ⟨c1, c2⟩ := h.same hkm hsm
    exact ⟨poolPre_of_cold c1 h.link stack h.sub c2 h.lt, stack, fun _ ↦ sub, hkm, hsm⟩
  refine (init_stepOf (Stp := fun s ↦ s.pc = Kraken.label! poolInitLabel ∧ AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data s.data) (P := AtSetupCall k 4382 (c.R - 16#64) [.rbx] st1.data) (Q := fun _ _ ↦ False)
    (hp.walkFrom 2024) (hp.walkFrom 4382) sIc_run sIc_ok sJc_run sJc_ok (fun m hm ↦ .done _ (.inr ⟨rfl, hm⟩)) (fun _ _ h ↦ h.elim) (by decide) fnw hpc1 (by rw [e16]; exact hrsp1)
    (fun i hi ↦ hk1 _ (h.stack (fr (ProverAsm.Runtime.inRange_add hi))).1) (by unfold NoWrap at *; omega) (fun i hi ↦ (cold1.image _ hPr).1 i (by omega))
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (h.stk _ (fr hin)).1 ⟨_, hPr, p12 i hi⟩) cold1.once fun _ h ↦ h).mono fun s hs ↦ ?_
  rcases hs with ⟨h1, h2⟩ | ⟨_, _, _, h, _⟩
  · exact ⟨h1, key _ h2⟩
  · exact h.elim

end

/-- What `launch_setup` gives at the setup's entry. -/
def AtKick [Host] (I : Image) (c : SegRun.Top.Ctx) (σ : RtState) (tb : BitVec 64) (off Si : Nat) (line : BitVec 64 × Nat) (d : DataMem) (s : MachineState) : Prop :=
  s.pc = Kraken.label! poolInitLabel ∧ ProverAsm.Runtime.PoolInitPre c.rt Si σ c.threads tb off s.data ∧ SetupStack I Si σ tb line s.data ∧
    (∀ q, scratchRet s.data Si q → scratchRet c.m0 (c.S + segRunFrame) q) ∧ Kept d s.data.dmem ∧ SameOutside d s.data.dmem (KickW c tb)

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {I : Image} {c : SegRun.Top.Ctx} {σ : RtState} {tb : BitVec 64} {off Si : Nat} {line : BitVec 64 × Nat} {d : DataMem} {s : MachineState}

/-- The same call at a host with data in the place of some directives. -/
def maskCtx (N : Nat → Prop) [DecidablePred N] (c : SegRun.Top.Ctx) : @SegRun.Top.Ctx (H.mask N) :=
  @SegRun.Top.Ctx.mk (H.mask N) c.K c.KSreads c.KSentries (@ProverX64V3Clmul.Execute.ExecOnce.DispatchEnv.mk (H.mask N) c.E.Ok c.E.writes c.E.reads c.E.needs c.E.fresh_ok c.E.one_le c.E.keep c.E.reads_frame c.E.writes_frame c.E.fresh_ok_of c.E.needs_frame
    c.E.not_needs c.E.reads_own (by rw [mask_inst]; exact c.E.topo) (by rw [mask_inst]; exact c.E.topoReads)) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 c.k

/-- The facts at the launch speak of labels only. -/
theorem coldSite_mask (h : ColdSite I c σ tb off line d) : @ColdSite (H.mask N) I (maskCtx N c) σ tb off line d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine @ColdSite.mk (H.mask N) I (maskCtx N c) σ tb off line d ?_ ?_ h3 ?_ h5 h6 ?_ ?_
  all_goals rwa [mask_inst]

theorem atKick_unmask (h : @AtKick (H.mask N) I (maskCtx N c) σ tb off Si line d s) : AtKick I c σ tb off Si line d s := by
  unfold AtKick KickW at h ⊢
  rw [mask_inst] at h
  exact h

end

/-- The dispatch's code has the entry label of neither setup. -/
private theorem seg_apart : apartSetups code = true := by decide +kernel

section
variable [H : Host] {I : Image} {c : SegRun.Top.Ctx} {σ : RtState} {tb : BitVec 64} {off B : Nat} {line : BitVec 64 × Nat} {d : DataMem}

/-- The code of the setup of `POOL` up to its first allocation, and of the end of a run with no memory. -/
structure KickCode [Host] : Prop where
  setups : SetupsPlaced
  ends : EndsPlaced
  closure : ∃ k, NativeRustcX64.Placed ProverAsm.Witness.StopPool.codeL k
  once : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k
  libc : ∃ k, NativeRustcX64.Placed lib0 k
  clear : ∀ F ∈ [ProverAsm.Witness.StopPool.codeE, ProverAsm.Witness.StopPool.codeL, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F
  pool : addrOf poolLabel ≠ 0

/-- **The conditions on the system hold for the runs from a launch with no pool and a full heap**, where the memory is below `2 ^ 32` and the counter of the thread ids is at `0`. -/
theorem launch_system {k : Nat} (K : KickCode) (hp : NativeRustcX64.Placed code k) (hrt : c.rt = (wrt B).withBudget B) (hT : c.threads = 2) (h : ColdSite I c σ tb off line d) (hF : FrameFit (c.S + WalkMem.walkFrame) c.R)
    (hal : c.R.toNat % 16 = 0) (hSi : initStack 64 ≤ c.S + WalkMem.walkFrame) (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0)
    (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat) (hlib : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) (hfull : Full d) (low : ∀ p, (d.get? p).isSome → p.toNat < 2 ^ 32) (hcnt : WordAt d (addrOf threadIdCounterLabel) 8 0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) (hbase : st.data.fsBase = Host.tp) : SetupSystem st := by
  have run := @launch_setup (H.mask (AtBad AtSetup)) I (maskCtx _ c) σ tb off (initStack 64) line d k (hp.mask fun i hi hz ↦ clear_setups K.setups seg_apart _ hp i hi hz) (coldSite_mask h) hF hal hSi (Nat.le_trans (by decide) hSi)
    (by rw [mask_inst]; exact hit) (by rw [mask_inst]; exact hwit) st (by rw [mask_addrOf]; exact hpc) hrsp hdf hmem
  have back : ∀ s, @AtKick (H.mask (AtBad AtSetup)) I (maskCtx _ c) σ tb off (initStack 64) line d s → AtKick I c σ tb off (initStack 64) line d s := fun _ ↦ atKick_unmask
  have run := letI : Host := H.mask (AtBad AtSetup)
    run.mono back
  have hcr : (addrOf threadIdCounterLabel, 8) ∈ imageRegions I tb := by
    obtain ⟨o, ho, hin⟩ : ∃ o ∈ setupObjs, o.at tb = (addrOf threadIdCounterLabel, 8) := ⟨.static (threadIdCounterLabel, 8), by decide +kernel, rfl⟩
    exact hin ▸ Obj.region (setupObj_in h.sub ho)
  have offW : ∀ {l : Kraken.Label} {n : Nat}, (.static (l, n) : Obj) ∈ setupObjs → (l, n) ≠ (poolLabel, 16) → ∀ q, InRange (addrOf l) n q → ¬ KickW c tb q ∧ ¬ InRange (addrOf poolLabel) 16 q := fun {l n} ho hne q hq ↦
    ⟨fun hx ↦ hx.elim (fun hx ↦ (h.stk q hx).1 ⟨_, Obj.region (setupObj_in h.sub ho), hq⟩) fun hx ↦ obj_disjoint h.link (setupObj_in h.sub ho) (setupObj_in h.sub inTask_obj) nofun hq hx,
      fun hx ↦ obj_disjoint h.link (setupObj_in h.sub ho) (setupObj_in h.sub pool_obj) (fun e ↦ hne (Obj.static.inj e)) hq hx⟩
  have own : ∀ {q}, KickW c tb q → ¬ σ.own q := fun hx ↦ hx.elim (fun hx ↦ (h.stack hx).2.1) fun hx ↦ ((h.cold.image _ h.it_region).2 _ hx).1
  obtain rfl : σ.tls 0 = tb := h.cold.main
  have sys : ∀ s : MachineState, AtKick I c σ (σ.tls 0) off (initStack 64) line d s → s.data.fsBase = Host.tp → SetupSystem s := fun s ⟨h1, h2, h3, h4, h5, h6⟩ hsb ↦ by
    obtain ⟨m, pc⟩ := s
    obtain rfl : pc = Kraken.label! poolInitLabel := h1
    rw [hT, hrt, show (wrt B).withBudget B = wrt B from rfl] at h2
    have he : ProverAsm.Runtime.X64.PoolInit.Entry (wrt B) 64 σ 2 (σ.tls 0) m := ProverAsm.Runtime.X64.PoolInit.Entry.of_pre (off := off) h2
    obtain ⟨-, ⟨k1, hk1⟩, ⟨k0, k2, k3, k4, k5, hch⟩, hap⟩ := K.setups
    obtain ⟨_, hkl⟩ := K.closure
    obtain ⟨_, hko⟩ := K.once
    obtain ⟨_, hkb⟩ := K.libc
    have lowm : ∀ p, (m.dmem.get? p).isSome → p.toNat < 2 ^ 32 := fun p hp ↦ by
      by_cases hx : KickW c (σ.tls 0) p
      · exact low p (hx.elim (fun hx ↦ (h.stack hx).1) fun hx ↦ ProverAsm.Runtime.BarFix.mapped (h.cold.image _ h.it_region).1 hx)
      · exact low p (h6 p hx ▸ hp)
    have hf : Full m.dmem := by
      obtain ⟨⟨x, hi⟩, -⟩ := he.rtp.2
      obtain ⟨⟨x', hi'⟩, -⟩ := (hrt ▸ h.rt).2
      exact ⟨hfull.bump.of_agree fun i hi ↦ h6 _ fun hx ↦ own hx (hi'.ownBump i (by omega)), hfull.thr.of_agree fun i hi ↦ h6 _ fun hx ↦ own hx (hi'.ownThr hi)⟩
    have hr : (rspOf m).toNat < 2 ^ 56 := by
      have := lowm (rspOf m) (by
        have := he.rtp.1.2.2 (initStack 64) (by omega)
        rwa [BitVec.sub_add_cancel] at this)
      omega
    have run := pool_states hk1 hkl hko hkb K.ends hch hap K.clear K.pool hlib hR hsb he hf (by decide) hr
    obtain ⟨a, b, ta, tb', -, hab, -⟩ : TopologyAt 2 m.dmem := hT ▸ (h.same h5 h6).2
    have offP : ∀ {l : Kraken.Label} {n : Nat}, (.static (l, n) : Obj) ∈ setupObjs → (l, n) ≠ (poolLabel, 16) → ∀ q, InRange (addrOf l) n q → ¬ ProverAsm.Witness.StopPool.WP 64 m q := fun ho hne q hq hx ↦ by
      obtain ⟨g1, g2⟩ := offW ho hne q hq
      rcases hx with hx | hx
      · exact g1 (.inl (h4 q hx))
      · exact g2 (ProverAsm.Runtime.X64.PoolInit.static_in (ProverAsm.Runtime.X64.PoolInit.word_in hx))
    have tO : ((.static (topologyLabel, 24)) : Obj) ∈ setupObjs := by decide +kernel
    have tN : ((topologyLabel, 24) : Kraken.Label × Nat) ≠ (poolLabel, 16) := by decide +kernel
    have cO : ((.static (threadIdCounterLabel, 8)) : Obj) ∈ setupObjs := by decide +kernel
    have cN : ((threadIdCounterLabel, 8) : Kraken.Label × Nat) ≠ (poolLabel, 16) := by decide +kernel
    exact (run.system K.ends (fun p hx ↦ hx.elim (fun hx ↦ (ProverAsm.Runtime.X64.PoolInit.istack_mine he.rtp hx).1) fun hx ↦
        ProverAsm.Runtime.X64.PoolInit.mapped_inRange he.map (ProverAsm.Runtime.X64.PoolInit.static_in (ProverAsm.Runtime.X64.PoolInit.word_in hx))) lowm
      ta tb' (by omega) (fun i hi ↦ offP tO tN _ (ProverAsm.Runtime.inRange_add (by omega))) (fun i hi ↦ by
        rw [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (8 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact offP tO tN _ (ProverAsm.Runtime.inRange_add (by omega)))
      (hcnt.of_agree fun i hi ↦ h6 _ (offW cO cN _ (ProverAsm.Runtime.inRange_add hi)).1) (by decide) fun i hi ↦ offP cO cN _ (ProverAsm.Runtime.inRange_add hi)).1
  have go : ∀ {t : MachineState}, Runs Host.exe st t → AtSetup t.pc → ∃ p, SetupSystem p ∧ Runs Host.exe p t := fun hr ha ↦ by
    rcases each_state (I := fun s ↦ ¬ AtSetup s.pc) (eventually_shut (fun a _ ↦ hlib a) hbase run) hr with h1 | ⟨p, hp, hr'⟩
    · exact absurd ha h1
    · exact ⟨p, sys p hp ((runs_base hr').symm.trans ((runs_base hr).trans hbase)), hr'⟩
  exact ⟨fun m hr ↦ let ⟨p, hp, hr'⟩ := go hr (.inl rfl); hp.topology m hr', fun m hr ↦ let ⟨p, hp, hr'⟩ := go hr (.inr rfl); hp.pool m hr'⟩

end

#guard_axioms launch_setup
#guard_axioms launch_system

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
