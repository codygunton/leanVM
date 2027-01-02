module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Join
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdStart
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.FreshLib
import ProverAsm.Heavy

/-!
# The dispatch that sets the pool up, in the context after the setup (x86-64)

`launch_joined_start`: `launch_joined_cold` for the context that the later parts use (`coldCtx`): it starts at the end of the setup, and its environment writes the
pool's own bytes only. `LIn.fresh`: the launch's facts there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableLabel)
open ProverX64V3Clmul.Execute.ExecOnce (topoEnv segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (outBytes workerFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {W : BitVec 64 → Prop}

/-- What the passes take from the entry has the launch's part. -/
theorem Orig.of_entry (h : EntryPre c) : Orig c := ⟨h.planWF, h.readsGot, h.roReads, h.segRo, h.segPools, h.table.1⟩

/-- **A byte of the program's at the entry**, in none of the caller's blocks, is so at a later point of the call. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Sofar.stay {lv : List Region} {d : DataMem} {q : BitVec 64} (so : Sofar c σ lv tb d) (h1 : ¬ c.σ0.own q)
    (h2 : ¬ InRegions c.bl0 q) (h3 : (c.m0.dmem.get? q).isSome) : ¬ σ.own q ∧ ¬ InRegions lv q ∧ (d.get? q).isSome :=
  ⟨fun ho ↦ (so.own q ho).elim h1 fun h ↦ h.elim (not_none h3) h2, fun ⟨_, hb, hin⟩ ↦ so.lv_not_entry hb h1 h2 h3 hin, so.kept q (fun h ↦ h.elim h1 h2) h3⟩

/-- **The launch's facts in the context that starts there.** -/
theorem LIn.fresh (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hpre : EntryPre (c.fresh σ (bl ++ own) tb st.data.dmem W))
    (so : Sofar (c.fresh σ (bl ++ own) tb st.data.dmem W) σ (bl ++ own) tb st.data.dmem) :
    LIn (c.fresh σ (bl ++ own) tb st.data.dmem W) s t yp p n es' bl own σ tb ob pg r st := by
  have hN := L.now
  obtain ⟨MK, hO, hPg, h, buf, hH, e⟩ := L.keep
  have E1 : RunEnv (c.fresh σ (bl ++ own) tb st.data.dmem W) σ tb st.data.dmem := have h := MK.env.1
    ⟨h.shared, h.readsOk, h.jt, h.wconsts, h.roTable, h.constsTable, h.ro, h.consts, h.table, h.errConsts, h.runRo, h.kitSafe⟩
  have E2 : ArgsEnv (c.fresh σ (bl ++ own) tb st.data.dmem W) σ st.data.dmem := have h := MK.env.2
    ⟨h.table, h.tableWords, h.consts, h.groupPool⟩
  refine ⟨L.layout.fresh so (fun _ ↦ L.sofar.stay) L.sofar.hole, .of_entry hpre, ⟨⟨L.launch.base.at', L.launch.base.df, L.launch.base.saved.toFresh, so⟩, ?_, ?_, ?_, L.launch.segs, ⟨E1, E2⟩, L.launch.wenv⟩,
    ⟨hN.inv, hN.table, hN.tableOwn, hN.tablePw, hN.segs2, hN.env, hN.parLo, hN.copy, hN.pgs, hN.countsLen, hN.streamsLen⟩,
    ⟨⟨⟨E1, E2⟩, MK.fit, MK.out, MK.pred, MK.bounds, MK.segs, MK.outVec, MK.table, MK.roTable, MK.disj, MK.objs⟩, hO, hPg, h, buf,
      ⟨hH.table, hH.pages, hH.cursors, hH.steps, hH.args, hH.bounds, hH.flag, hH.len, hH.mem, hH.nodup, hH.off⟩, e⟩, L.pages, L.segs, L.table, L.ow⟩
  · obtain ⟨v, hv, e⟩ := L.launch.pass
    exact ⟨v, ⟨hv.walk, hv.prep, hv.cont⟩, e⟩
  · obtain ⟨hg, h⟩ := L.launch.passE
    exact ⟨⟨hg.counts, hg.cnts, hg.marks, hg.inv, hg.streams, hg.ins⟩, h⟩
  · obtain ⟨it, h⟩ := L.launch.slots
    -- the plan's header is as at the entry: shared reads
    obtain ⟨ph, hsh, -⟩ := L.launch.env.1.shared
    have pw : ∀ o, 8 ≤ o → o + 8 ≤ 80 → wordOf st.data.dmem (c.pl + BitVec.ofNat 64 o) 8 = wordOf c.m0.dmem (c.pl + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦
      wordOf_congr fun i hi ↦ by
        have hr := (c.K.shared_hdr _ _ _ _ _ hsh).2 (o - 8 + i) (by omega)
        have e : c.pl + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.pl + 8#64 + BitVec.ofNat 64 (o - 8 + i) := by
          rw [show 8#64 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show o + i = 8 + (o - 8 + i) by omega]
        rw [e]
        exact (L.sofar.image _ (.inr (.inl hr))).2.2
    have keep : ∀ {a : BitVec 64} o, 8 ≤ o → o + 8 ≤ 80 → WordAt st.data.dmem a 8 (wordOf c.m0.dmem (c.pl + BitVec.ofNat 64 o) 8) →
        WordAt st.data.dmem a 8 (wordOf st.data.dmem (c.pl + BitVec.ofNat 64 o) 8) := fun o h1 h2 hw ↦ by rwa [pw o h1 h2]
    exact ⟨it, h.ma, h.ra, h.la, h.res, h.pl, keep 8 (by decide) (by decide) h.plan8, keep 16 (by decide) (by decide) h.plan16, keep 40 (by decide) (by decide) h.plan40,
      keep 32 (by decide) (by decide) h.plan32, h.links, h.g, h.prog, h.counts, h.rows, h.inTask, h.zero, h.mask, h.anon⟩

/-- **`launch_joined_start_at` with the setup's call and return named**: the pool `P` at the lock is the one that this call made. -/
theorem launch_joined_start_at_call {Stp J : MachineState → Prop} {W : BitVec 64 → Prop} {I : Image} {off Si Sd : Nat} {line : BitVec 64 × Nat} (hJ : StopsOk J)
    (hr : ∀ {P σ1 d1}, ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem d1 → ClaimRuns J (coldCtx c P σ1 (coldLines line) (bl ++ own) tb d1) S)
    (hcnt : CountsBy s) (hR : RoOff c) (hpre : EntryPre c) (hE : c.E = topoEnv W)
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    {Wp : BitVec 64 → Prop} (hinit : PoolInitOf Wp Stp c.rt Si (c.σ0.tls 0) off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem)
    (held : ColdHeld c σ (c.σ0.tls 0) line tb (bl ++ own) st.data.dmem) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ (c.σ0.tls 0) line st.data.dmem q)
    (hit : WordAt st.data.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (c.σ0.tls 0 + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites (c.σ0.tls 0) c.threads q ∨ InRange (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (c.σ0.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hoff : ScratchDtpoff off) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hSd : Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) :
    NamedCall (fun s ↦ s.pc = Kraken.label! poolInitLabel) Stp (fun s e (g : RtState × BitVec 64 × BitVec 64) ↦ SegSetupAt I c.rt Si σ g.1 (c.σ0.tls 0) off line c.threads g.2.1 g.2.2 s e)
      (fun o warm ↦ ∃ s' e σ1 p' wp, o = some (s', e, (σ1, p', wp)) ∧ Wp p' ∧ ∃ P, P.p = p' ∧ P.wp = wp ∧ c.At 2028 warm ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
        Eventually (step1 Host.exe) (fun st' ↦ J st' ∨
          JoinedAt (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es' bl own ob st.data.dmem st') warm) st := by
  have hw : ∀ {q}, c.E.writes c.m0 q → W q := fun h ↦ by rwa [hE] at h
  refine (launch_setup_call hp L hinit hSi C held hsd hgr hit hwit hW hEl hok).mono fun _ st1 ⟨s', e, σ1, p', wp, ho, hWp, pn, h⟩ ↦ ?_
  have K : ColdStart I c (coldPlace σ1 (c.σ0.tls 0) p' wp off Sd) σ σ1 off line (bl ++ own) tb st.data.dmem st1.data.dmem :=
    .of_setup L.sofar C h.stack h.step h.home h.main h.std h.random h.launch.launch.base.saved h.fresh h.src h.scr held hR hpre L.layout.objs_pos hE hoff
      L.launch.env.1.shared
      (fun q hq ↦ hw (hq.elim (fun hq ↦ (hW q hq).1) fun hq ↦ hq.elim (fun hq ↦ (hW q (.inr hq)).1) (hEl q)))
      fun q hq ↦ ⟨(hW q hq).2.1, by
        have h1 := (hW q hq).2.2.1
        rw [hE] at h1
        exact h1⟩
  refine ⟨s', e, σ1, p', wp, ho, hWp, _, rfl, rfl, h.at', K, ?_⟩
  exact (lock_joined_at (c := coldCtx c (coldPlace σ1 (c.σ0.tls 0) p' wp off Sd) σ1 (coldLines line) (bl ++ own) tb st1.data.dmem) (P := coldPlace σ1 (c.σ0.tls 0) p' wp off Sd)
    (l := coldLines line) hJ (hr K) (.inl hp) (h.launch.fresh K.entry K.start) hcnt K.pool K.held.wr (fun _ ↦ ⟨K.held.fit, K.held.named⟩) h.wit hSd hbud hdr (fun q hq ↦ ro_quiet K.start K.pool K.held rfl (K.roOff hR) hq)
    (fun ctrl h1 h2 q hq ↦ (h.quiet q (h.empty ctrl h1 h2 q hq)).1) (fun q hq ↦ K.pool.ctx.stat (.inl (.inl hq))) (h.rbx.trans hbx) h.at'.1).mono
    fun _ h1 ↦ h1.imp_right (·.from fun hl ↦ hl.kept h.links)

/-- **`launch_joined_start` for each stop set `J`** of the claims (`hr`). -/
theorem launch_joined_start_at {Stp J : MachineState → Prop} {W : BitVec 64 → Prop} {I : Image} {off Si Sd : Nat} {line : BitVec 64 × Nat} (hJ : StopsOk J)
    (hr : ∀ {P σ1 d1}, ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem d1 → ClaimRuns J (coldCtx c P σ1 (coldLines line) (bl ++ own) tb d1) S)
    (hcnt : CountsBy s) (hR : RoOff c) (hpre : EntryPre c) (hE : c.E = topoEnv W)
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st)
    (hinit : PoolInitIn Stp c.rt Si (c.σ0.tls 0) off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem)
    (held : ColdHeld c σ (c.σ0.tls 0) line tb (bl ++ own) st.data.dmem) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ (c.σ0.tls 0) line st.data.dmem q)
    (hit : WordAt st.data.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (c.σ0.tls 0 + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites (c.σ0.tls 0) c.threads q ∨ InRange (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (c.σ0.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hoff : ScratchDtpoff off) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hSd : Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun warm ↦ Stp warm ∨ ∃ P σ1, c.At 2028 warm ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
      Eventually (step1 Host.exe) (fun st' ↦ J st' ∨
        JoinedAt (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es' bl own ob st.data.dmem st') warm) st :=
  (launch_joined_start_at_call hJ hr hcnt hR hpre hE hp L hinit.of_true hSi C held hsd hgr hit hwit hW hEl hoff hok hSd hbud hdr hbx).eventually (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl) fun _ _ _ _ _ ⟨_, _, σ1, _, _, _, _, P, _, _, h⟩ ↦ .inr ⟨P, σ1, h⟩

/-- **The segments' dispatch in a process with no pool, to the join in the context after the setup.** `hR`: the call's read-only bytes; `hE`: the environment is
`execute_once`'s; `hcal`: the callees of a claim, for that one context. -/
theorem launch_joined_start {Stp : MachineState → Prop} {ks : Nat} {W : BitVec 64 → Prop} (hps : Placed ExecuteRunClosure0.code ks) (hcnt : CountsBy s) (hR : RoOff c) (hpre : EntryPre c) (hE : c.E = topoEnv W)
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k)
    (L : LIn c s t yp p n es' bl own σ tb ob pg r st) {I : Image} {off Si Sd : Nat} {line : BitVec 64 × Nat}
    (hinit : PoolInitIn Stp c.rt Si (c.σ0.tls 0) off) (hSi : Si ≤ c.S + WalkMem.walkFrame) (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem)
    (held : ColdHeld c σ (c.σ0.tls 0) line tb (bl ++ own) st.data.dmem) (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame)
    (hgr : ∀ ctrl : BitVec 64, WordAt st.data.dmem (c.ma + 696#64) 8 ctrl.toNat → WordAt st.data.dmem (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → Plain c σ (c.σ0.tls 0) line st.data.dmem q)
    (hit : WordAt st.data.dmem (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt st.data.dmem (c.R + 64#64) 8 (c.σ0.tls 0 + addrOf inTaskDtpoffLabel).toNat)
    (hW : ∀ q, PoolWrites (c.σ0.tls 0) c.threads q ∨ InRange (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ Top.RoByte c q)
    (hEl : ∀ q, StartStatic q ∨ InRange (c.σ0.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hoff : ScratchDtpoff off) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hSd : Sd = S + workerFrame) (hbud : c.rt.budget ≤ S) (hdr : DrainSpecMachine c.rt Sd (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)) (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hcal : ∀ {P σ1 d1}, ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem d1 → ClaimCallees (coldCtx c P σ1 (coldLines line) (bl ++ own) tb d1) S) :
    Eventually (step1 Host.exe) (fun warm ↦ Stp warm ∨ ∃ P σ1, c.At 2028 warm ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb st.data.dmem warm.data.dmem ∧
      Eventually (step1 Host.exe) (fun st' ↦ JoinStop st' ∨
        JoinedAt (coldCtx c P σ1 (coldLines line) (bl ++ own) tb warm.data.dmem) s t yp p n es' bl own ob st.data.dmem st') warm) st :=
  launch_joined_start_at joinStop_ok (fun {P σ1 d1} K ↦ claimRuns_join (c := coldCtx c P σ1 (coldLines line) (bl ++ own) tb d1) hps hbud hal (hcal K)) hcnt hR hpre hE hp L hinit hSi C held hsd hgr hit hwit hW hEl hoff hok hSd hbud hdr hbx

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_start_at_call
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_start_at
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_joined_start
