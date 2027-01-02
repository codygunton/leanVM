import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.AtLaunch
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.ColdReal
import ProverX64V3Clmul.Execute.SegRun.Top.RoOff
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
import ProverAsm.Heavy

/-!
# P.06: the launch of a dispatch in a process with no pool

The pass of `Pass.lean` before its two segments run, from the call of `ColdReal.lean`. The rest of the heap is given out.

- `plain_of`: the call's read-only bytes are none of the setups' objects, and not the dispatcher's line;
- `coldLaunch_of`, `system_of`: the facts at the launch, and the conditions on the system for the runs from it;
- **`cold_met`**: the launch meets all premises of the clause of `P06EventsFixed` from the launch to the join, and those of its part with no pool; `cold_goes`: the clause applied there.

**What it does not show**: a run that sets the pool up. The run from this state comes to the setup's entry and stops at its first allocation, as the heap is full.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (segmentCount segMachine SegOut RunSegs Prediction Arg)
open ProverAsm.Contract.Prove.EntryImage (Image ImageLink setupObjs)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (SetupConditions SetupParts SetupSystem NamedSetupStop)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open Frozen.P06

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {I : Image} {line : BitVec 64 × Nat} {σ0 σ : RtState} {xb : List Region} {d0 d : DataMem} {q : BitVec 64}

local notation "ec" => call2 c σ0 d0

/-- The dispatcher's line is not in the plan's block. -/
theorem line_off (E : EntryOf c σ0 xb d0) (S : Cold c I off line σ0 (xb ++ c.bl0) d0) (hq : InRange (lineBlock line).1 (lineBlock line).2 q) : ¬ InRange pl 2128 q := fun hp ↦
  (S.away q (.inr hq)).1 ⟨(pl, 2128), List.mem_append_right _ (List.mem_append_left _ (E.blocks _ (List.mem_cons_self ..))), hp⟩

/-- **The call's read-only bytes are off the setups' objects and the dispatcher's line.** -/
theorem plain_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) (S : Cold ec I off line σ (blV ++ (ownV ++ [])) d) (cw : ColdWrites c off line)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRange pl 2128 q) (hq : RoByte ec q) : Plain ec σ tls line d q := by
  obtain ⟨m1, m2, m3, -⟩ := H.so.ro_quiet hq
  have ht : (ec).σ0.tls 0 = tls := (congrFun E.ok.so.threads.1 0).trans R.tls0
  have plan : InRange pl 2128 q → Plain ec σ tls line d q := fun hp ↦ by
    have hb : (pl, 2128) ∈ σ.live := H.so.swap.keeps _ (E.ok.live (E.blocks _ (List.mem_cons_self ..))) fun h ↦ (E.ok.objsIn _ h).2 (List.mem_singleton_self _)
    refine ⟨m2, m1, fun l hl i hi hx ↦ H.so.got.2.1 _ hb l hl i hi (ProverAsm.Runtime.BarFix.one hx ▸ hp), m3, fun o ho hin ↦ ?_, fun h ↦ hl q h hp⟩
    rw [← ht] at hin
    exact (S.site.cold.image _ (ProverAsm.Contract.Prove.EntryImage.Obj.region (ProverAsm.Contract.Prove.EntryImage.setupObj_in S.site.sub ho))).2 q hin |>.2 _ hb hp
  rcases hq with hi | hp | hp
  · obtain ⟨g, w, ho⟩ := R.lib.finish.ro q (.inl hi)
    exact ⟨m2, m1, g, m3, R.tls0 ▸ ho, fun h ↦ w (cw q (.inr (.inr (.inr h))))⟩
  · exact plan hp
  · exact plan (Nat.lt_of_lt_of_le hp (by decide))

/-- **The launch with no pool**, for the claims' stack. -/
theorem coldLaunch_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) (S : Cold ec I off line σ (blV ++ (ownV ++ [])) d) (cw : ColdWrites c off line)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRange pl 2128 q) :
    ColdLaunch ec I line (c.rt.budget + 6128 + SegRun.workerFrame) σ (ec).tb0 (blV ++ (ownV ++ [])) d c.rt.budget Sw tls off := by
  have ht : (ec).σ0.tls 0 = tls := (congrFun E.ok.so.threads.1 0).trans R.tls0
  have ro : ∀ q, RoByte ec q → Plain ec σ tls line d q := fun q hq ↦ plain_of R E H S cw hl hq
  have hma : Has d ((ec).ma, 768, Cells1216.wf (maW ptA (addrOf SegRun.Args.emptyGroupLabel) (pl + 80#64) gN (GPow.new 0) N0 2)) := H.bytes _ (List.mem_append_right _ (by simp [objP]))
  have hls : LinksStatic d (ec).ma := fun ctrl h1 _ ↦ BitVec.eq_of_toNat_eq (h1.2.symm.trans (has_word hma 696 (addrOf SegRun.Args.emptyGroupLabel).toNat rfl (by decide) rfl).2)
  have hL := (E.lib R).2.layout
  have C : SegRun.Top.ColdSite I ec σ tls off line d := ht ▸ S.site
  have hoff : ColdOff I ec tls line (ec).tb0 (blV ++ (ownV ++ [])) := ht ▸ S.away
  have hcw : ∀ q, ColdWr tls (ec).threads off line q → (ec).E.writes (ec).m0 q := fun q hq ↦ .inl (cw q (R.tls0.symm ▸ hq))
  have henv := H.env.1.table
  exact {
    place := C
    held := .of_off C hoff (fun q hq ↦ hq.elim (fun ⟨r, hr, hin⟩ ↦ by
      obtain ⟨h1, -, -, h4, h5⟩ := H.so.wOk q (.inr ⟨r, List.mem_append_left _ hr, hin⟩)
      exact ⟨h5, h1, fun l hl i hi hx ↦ h4 l hl i hi (ProverAsm.Runtime.BarFix.one hx).symm, fun hs ↦ ProverAsm.Runtime.not_inRange_both (H.so.objsOff r hr) (hL.objs_noWrap r hr) H.so.stack_noWrap hin hs⟩)
      fun h ↦ table_mem H.so henv.1 henv.2.1 henv.2.2 h) (fun q hq ↦ ro q (.inl (by
        obtain ⟨r, hr, hin⟩ := hq
        exact ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩))) fun b hb ↦ (H.so.apart.2.2 b (H.so.live_of_lv hb)).2.2.2.2.1
    clear := ht ▸ S.clear
    setup := fun q hq ↦ by
      obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
      exact ⟨hcw q (.inl hq), (hoff q (.inl ⟨_, ProverAsm.Contract.Prove.EntryImage.Obj.region (ProverAsm.Contract.Prove.EntryImage.setupObj_in C.sub ho), hin⟩)).2, Prep.setupW_topo C.link C.sub hq,
        fun h ↦ (ro q h).2.2.2.2.1 o ho hin⟩
    writes := hcw
    reads := ⟨ro, fun ctrl h1 h2 q hq ↦ ro q (hls.ro ctrl h1 h2 q hq)⟩
    room := ⟨Nat.le_refl _, R.worker, R.launch.room⟩ }

/-- The frame is on the call's stack. -/
theorem frameFit_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) : Pool.FinishCall.FrameFit ((ec).S + walkFrame) (ec).R ∧ (ec).R.toNat % 16 = 0 := by
  obtain ⟨hS, -⟩ := E.lib R
  obtain ⟨h1, h2, -⟩ := hS.rt.1
  have ha : (rspOf (ec).m0).toNat % 16 = 8 := hS.align
  have h1 : (ec).S + (2448 + walkFrame) ≤ (rspOf (ec).m0).toNat := h1
  have e : (ec).R.toNat = (rspOf (ec).m0).toNat - 2440 := by
    show (rspOf (ec).m0 - 2440#64).toNat = _
    rw [BitVec.toNat_sub]
    have := (rspOf (ec).m0).isLt
    simp only [BitVec.toNat_ofNat]
    omega
  exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- **The conditions on the system hold for the runs from the launch**, where the heap is full. -/
theorem system_of (R : Real c tls off Sw) (E : EntryOf c σ0 xb d0) (H : LaunchOf ec σ d) (S : Cold ec I off line σ (blV ++ (ownV ++ [])) d) (K : KickCode) (hf : ProverAsm.Witness.StopRun.Full d)
    (low : ∀ p, (d.get? p).isSome → p.toNat < 2 ^ 32) : SetupSystem (machine ec 2006 d) := by
  obtain ⟨B, hB⟩ := R.rt
  have hr : c.rt.budget = B := hB ▸ rfl
  obtain ⟨h1, h2⟩ := frameFit_of R E
  have hs : (ec).S + walkFrame = B + 6688 + 2688 := by
    show c.S + walkFrame = _
    rw [R.stack, hr]
  exact launch_system (c := ec) K (E.lib R).2.placed hB R.threads S.site h1 h2 (by rw [hs]; exact Nat.le_trans (by decide) (Nat.le_add_left _ _)) S.clear (fr H 64 _ rfl (by decide) rfl) R.noLib R.refuses hf low S.ids rfl rfl (E.lib R).1.df rfl R.base

end

/-! ## The premises -/

/-- **All premises of the clause of `P06EventsFixed` from the launch to the join hold together in a process with no pool**, with two threads in `TOPOLOGY`: the outer premises, those of the launch, and the
conditions of the two setups (`SetupConditions`). -/
theorem cold_met : ∃ (_ : Host) (rt : Runtime) (libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat),
    (RuntimeContracts rt libcStack workerStack tls cell off ∧ EventsLinked pinnedFns off ∧ ProverX64V3Clmul.DispKit.LibDf rt libcStack tls off) ∧
    ∃ (c : SegRun.Top.Ctx) (kw : Nat) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
      (st : MachineState) (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (I : Image) (line : BitVec 64 × Nat) (Sd kl : Nat), (c.threads = 2 ∧ gs.length = 2 ∧ PoolUninit st.data.dmem) ∧
      c.rt = rt ∧ c.σ0.tls 0 = tls ∧ NativeRustcX64.Placed SegmentsRun.code c.k ∧ NativeRustcX64.Placed ExecuteRunClosure0.code kw ∧ CallFacts c ∧ (∃ W, c.E = ExecOnce.topoEnv W) ∧ ShortTexts c ∧ EventsRoom c.plan ∧
      LaunchSeed c s t yp p n es bl own σ tb ob st ∧ RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem libcStack workerStack tls off ∧ SetupConditions rt tls off kl StartRefused st := by
  obtain ⟨_, c, tls, off, Sw, I, line, kl, R, h1, S0, cw, low, parts, K⟩ := cold_real
  obtain ⟨σ0, xb, d0, E, S1, n1⟩ := entry_of R (cold_carried R.layout) S0
  obtain ⟨σ, d, H, S, hf, -, n2⟩ := launch_of R E (cold_carried (E.lib R).2.layout) (E.ok.cold S1) true fun _ ↦ (congrFun E.ok.so.threads.1 1).trans h1
  obtain ⟨kw, hkw⟩ := R.launch.closure
  have hb : Pass.bs 22 (SegRun.Top.Ctx.threads (call2 c σ0 d0)) = ProverAsm.Model.Segments.bounds 22 (segmentCount 22 2) := (ec_bs R).trans bounds_eq.symm
  exact ⟨_, _, c.rt.budget, Sw, tls, _, off, ⟨R.runtime, R.linked, R.df⟩, call2 c σ0 d0, kw, St 0, St 0, St 5, pred, 22, ems 5, blV, ownV ++ [], σ, _, machine (call2 c σ0 d0) 2006 d, obA, _, [outK 5, outK 13], I, line, _, kl,
    ⟨R.threads, rfl, S.site.cold.once⟩, rfl, (congrFun E.ok.so.threads.1 0).trans R.tls0, (E.lib R).2.placed, hkw, callFacts R E, ⟨_, rfl⟩, loop_short, loop_room, launched R E H, hb ▸ segs_run,
    coldLaunch_of R E H S cw fun q ↦ line_off E S1, ⟨system_of R E H S K (hf rfl) fun p hp ↦ low p (n1 p (n2 p hp)), parts⟩⟩

/-- **So the clause speaks of a run in a process with no pool**: from this launch the pool is set up and the dispatch comes to its join or to a refused allocation, or the run stops at a refused allocation or at an end of a setup that has a name. -/
theorem cold_goes : ∃ (_ : Host) (rt : Runtime) (tls : BitVec 64) (off kl : Nat) (c : SegRun.Top.Ctx) (launch : MachineState), c.threads = 2 ∧ PoolUninit launch.data.dmem ∧ c.At 2006 launch ∧
    Eventually (step1 Host.exe) (fun warm ↦ (AllocationAbort warm ∨ NamedSetupStop rt tls off kl StartRefused launch warm) ∨
      c.At 2028 warm ∧ Eventually (step1 Host.exe) (fun st ↦ AllocationAbort st ∨ c.At 2131 st) warm) launch := by
  obtain ⟨_, rt, lS, wS, tls, cell, off, ⟨h1, h2, h3⟩, c, kw, s, t, yp, p, n, es, bl, own, σ, tb, st, ob, s', gs, I, line, Sd, kl, hT, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := cold_met
  exact ⟨_, rt, tls, off, kl, c, st, hT.1, hT.2.2, a9.1.at', (((p06_eventsFixed h1 h2 h3).2.2 c kw s t yp p n es bl own σ tb st ob s' gs a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).2 I line Sd kl a11 a12).mono
    fun _ h ↦ h.imp_right fun ⟨_, _, h, h'⟩ ↦ ⟨h.2.1, h'.mono fun _ h ↦ h.imp_right fun ⟨_, _, _, _, h⟩ ↦ h.1.ran.base.at'⟩⟩

#guard_axioms cold_met
#guard_axioms cold_goes

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
