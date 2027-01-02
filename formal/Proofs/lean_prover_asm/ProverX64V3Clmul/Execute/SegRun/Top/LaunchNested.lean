module

public import ProverX64V3Clmul.Execute.SegRun.Top.SeedWords
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoinEntry
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Seed
import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Other
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# A pass from its head to the join, each stretch from a state with given values (x86-64)

- **`head_launched`**: from the loop's head (44) to the launch of the workers (2006): there are blocks, a runtime and an outputs' array with `LaunchSeed`, and the pool is as `PoolAt` says;
- **`LaunchSeed.joined`**: from a launch with GIVEN blocks, runtime and array. With the pool set up: to the join (2131), with `JoinedEvents` for the same array. With no pool: first to the setup's end (2028), which names the runtime `σ1` and the new blocks `pn`; and FROM THAT STATE, with these two, to the join of `c.rebase σ1 pn`;
- `warm_from`: the walk of its first case;
- `head_joined`: the two in one.

Each is about all executions from its first state. So the values named at one place are the same for all that follows, which a statement about one execution at a time does not say.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs Walk prep reach segMachine segmentCount execDriver execInterp)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

/-- **From a launch to the join, up to a stop of a claim (`Claim`) or of the pool's setup (`Setup`)**, for the array `ob` and the model's segments `gs`. -/
@[expose] public def JoinsFrom [Host] (Claim Setup : MachineState → Prop) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (σ : RtState) (ob : BitVec 64) (gs : List SegOut) (st : MachineState) : Prop :=
  let joined := fun (c' : Ctx) (st' : MachineState) ↦ Claim st' ∨ ∃ bl' own' σ' tb', JoinedEvents c' s t yp p n es bl' own' σ' tb' ob gs st'
  Eventually (step1 Host.exe) (joined c) st ∨
    Eventually (step1 Host.exe) (fun warm ↦ Setup warm ∨ ∃ σ1 pn, ColdSetupAt c σ σ1 pn st warm ∧ Eventually (step1 Host.exe) (joined (c.rebase σ1 pn)) warm) st

public section

variable [Host] {J Setup : MachineState → Prop} {c : Ctx} {s s' t v yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat} {tls cell : BitVec 64} {es : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {gs : List SegOut} {st : MachineState}

/-- **What the segments' run needs of a launch**, from the words there. -/
theorem LaunchSeed.lin (h : LaunchSeed c s t yp p n es bl own σ tb ob st) (hL : Layout c) (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) :
    ∃ pg r, Prep.LIn c s t yp p n es bl own σ tb ob pg r st := by
  obtain ⟨hb, hpass, hPE, -, hMK, hO, ⟨it, hs, -⟩, -, -, -, -, -, ⟨bp, h112, hwe, -⟩, -, hpar, hH, hM⟩ := h
  exact Prep.LIn.of_seed hL h0 hb hpass hPE hMK hO ⟨it, hs⟩ ⟨bp, h112, hwe⟩ hpar hH hM

/-- With no pool, the site is at the caller's `off` (`SCRATCH`'s place), and the call may write all that the setup and the dispatch write. -/
theorem cold_at_off {I : Image} {off' : Nat} {line : BitVec 64 × Nat} (L0 : CallLib c tls cell off Sd) (C : ColdSite I c σ (c.σ0.tls 0) off' line st.data.dmem) (hl : ColdWrites c off' line) :
    ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem ∧ ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q :=
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 off' := L0.finish.scr.trans C.cold.loader.scratch.symm
  ⟨C.withOff ho, fun q hq ↦ hl q (hq.imp_right (Or.imp_right (Or.imp_left fun h ↦ scratchCell_off ho (c.σ0.tls 0) ▸ h)))⟩

/-- **From a launch with given values and the pool set up to the join**: the pool's place with the claims' stack, and the walk, `Prep.launch_joined_at`'s. -/
theorem warm_from {J : MachineState → Prop} {pg : Nat → BitVec 64} {r : Prep.Fx} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} (hJ : StopsOk J) (hcl : Prep.ClaimRuns J c S) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (h0 : P.tbs 0 = c.σ0.tls 0) (hh : PoolHeld c P σ l st.data.dmem) (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * segmentCount n c.threads)) :
    (∃ P l, PoolSite c P σ l tb (bl ++ own) st.data.dmem ∧ PoolHeld c P σ l st.data.dmem ∧ P.tbs 0 = c.σ0.tls 0 ∧ P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel ∧
      P.off = off ∧ P.Sd = S + workerFrame) ∧ (2 ≤ c.threads → ¬ PoolUninit st.data.dmem) ∧
    Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ EventsJoined c s t yp p n es ob st') st := by
  have hls := hP.links L0.finish.reads
  have so := L.sofar
  obtain ⟨W, hE⟩ := F.env
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := L0.finish.scr.trans hh.fit.symm
  have hcell : P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel := by
    have h1 : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
    rw [h1, h0]
  have A' : PoolSite c { P with Sd := S + workerFrame, off := off } σ l tb (bl ++ own) st.data.dmem := A.withPlace F.room ho
  have hh' : PoolHeld c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem := hh.withPlace ho
  have hit : (site c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem).it = itOf c := congrArg (· + addrOf inTaskDtpoffLabel) h0
  have AS : AtSite c { P with Sd := S + workerFrame, off := off } σ l tb (bl ++ own) st.data.dmem := ⟨A', hit ▸ hP.inTask, hit ▸ hP.clear L0.finish.reads⟩
  have hdr : DrainSpecMachine c.rt (S + workerFrame) P.cell off := by
    rw [hcell]
    exact F.drain
  have ro : ∀ q, RoByte c q → QuietRo (site c { P with Sd := S + workerFrame, off := off } σ l st.data.dmem) q := fun q hq ↦ ro_quiet so A' hh' h0 L0.finish.ro hq
  refine ⟨⟨_, l, A', hh', h0, hcell, rfl, rfl⟩, fun h2 ↦ ready_not_uninit A'.ready h2, ?_⟩
  refine (Prep.launch_joined_at hJ hcl L0.join.lib.placed L hs.counts AS hh'.wr (fun _ ↦ ⟨hh'.fit, hh'.named⟩) rfl F.budget hdr ro (fun ctrl h1 h2 q hq ↦ (ro q (hls.ro ctrl h1 h2 q hq)).1)
    (fun q hq ↦ A'.ctx.stat (.inl (.inl ?_))) hbx).mono fun st' h ↦ h.imp_right fun h ↦ h.events hls
  rw [hE] at hq
  exact hq

/-- **From the launch (2006) with given values to the join (2131)** (see the module's docstring). `hP`: the pool at the launch. -/
theorem LaunchSeed.joined (h : LaunchSeed c s t yp p n es bl own σ tb ob st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem) (hJ : StopsOk J) (hcl : Prep.ClaimRuns J c S)
    (hcl' : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns J (c.rebase σ1 pn) S) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) : JoinsFrom J Setup c s t yp p n es σ ob gs st := by
  obtain ⟨pg, r, L⟩ := h.lin L0.join.lib.layout h0
  obtain ⟨-, -, -, -, -, -, -, hbx, -⟩ := h
  rcases hP.pool L0.finish.reads with ⟨P, l, A, e, hh⟩ | ⟨I, off', line, C, hoff, hw⟩
  · exact .inl ((warm_from hJ hcl L0 F hs L hP A e hh hbx).2.2.mono fun _ h ↦ h.imp_right (·.events hrun))
  · obtain ⟨C, hwr⟩ := cold_at_off L0 C hw
    refine .inr ((cold_from hJ hcl' L0 F hs hset L hP C hoff hwr hbx).mono fun _ h ↦ h.imp_right fun ⟨σ1, pn, h1, h2, h3, h⟩ ↦ ⟨σ1, pn, ⟨⟨_, _, L.sofar⟩, h1, h2, ?_⟩, h.mono fun _ h ↦ h.imp_right (·.events (c := c.rebase σ1 pn) hrun)⟩)
    rw [L.sofar.threads.1]
    exact h3

/-- **From the loop's head (44) to the launch (2006)**, for the pass that the model has, or a failed allocation. -/
theorem head_launched (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s) (hw : Walk (execInterp c.plan) .first s (.ok (true, t)))
    (hp : prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st' ∧
      PoolAt c σ tb (bl ++ own) st'.data.dmem) st := by
  have hL := L0.join.lib.layout
  refine (pass_ready L0.join L0.walk hs.sizes hw hp h).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨es, bl0, own0, σ0, tb, hR, hP⟩
  · exact .done _ (.inl h1)
  refine (Prep.ready_toLaunch L0.join.lib.placed hL F.own L0.merge.alloc L0.merge.memcpy F.gpow hR hP).mono fun st2 h2 ↦ h2.imp_right fun ⟨bl, own, σ, it, bp, ob, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩ ↦ ?_
  exact ⟨es, bl, own, σ, tb, ob, LaunchedAt.seed ⟨_, _, _, _, it, bp, hm, pg, hLa, hP1, hr, hF, hK, hbx, h112⟩ hL hs.counts, hP1⟩

/-- **From the loop's head (44) to the join (2131)** for the pass that the model has: at the launch the values, and from there the join with them. -/
theorem head_joined (hJ : StopsOk J) (hcl : Prep.ClaimRuns J c S) (hcl' : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns J (c.rebase σ1 pn) S) (L0 : CallLib c tls cell off Sd)
    (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0) (hw : Walk (execInterp c.plan) .first s (.ok (true, t)))
    (hp : prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 ((execDriver c.plan).prepare v (reach p n)) (some (s', gs)))
    (h : Face44 c s st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st' ∧
      JoinsFrom J Setup c s t ((execDriver c.plan).prepare v (reach p n)) p n es σ ob gs st') st :=
  (head_launched L0 F hs hw hp h).mono fun _ h ↦ h.imp_right fun ⟨es, bl, own, σ, tb, ob, h1, h2⟩ ↦ ⟨es, bl, own, σ, tb, ob, h1, h1.joined h2 hJ hcl hcl' L0 F hs hset h0 hrun⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.LaunchSeed.joined
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.head_launched
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.head_joined
