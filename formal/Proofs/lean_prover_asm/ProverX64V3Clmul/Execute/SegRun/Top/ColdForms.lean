module

public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverAsm.Heavy

/-!
# `segments::run`'s contracts with the stops in one set (x86-64)

The walks take the stops of the pool's setup as `SetupStops`. Here a set that has `ColdStop`, as a caller with one stop set has it.

- `PoolRest.of_all`: the pool's state where it is known without a fact of the environment;
- `segRun_libs_cold`, `segRun_of_libs_cold`: `segRun_libs` and `segRun_of_libs` for such a set;
- `ran_ends_ret`: `ran_ends` to the caller, with `SegRunPost`, where the model's dispatch failed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {c : Ctx}

/-- **The pool's state** from its parts, where they hold whatever the environment reads. -/
theorem PoolRest.of_all {σ : RtState} {tb : Option GPowHdr} {lv : List Region} {d : DataMem}
    (h : (∃ P l, PoolSite c P σ l tb lv d ∧ P.tbs 0 = c.σ0.tls 0 ∧ PoolHeld c P σ l d) ∨
      ∃ I off line, ColdSite I c σ (c.σ0.tls 0) off line d ∧ ColdOff I c (c.σ0.tls 0) line tb lv ∧ ColdWrites c off line)
    (hc : WordAt d (itOf c) 1 0) (hl : LinksStatic d c.ma) : PoolRest c σ tb lv d :=
  ⟨fun _ ↦ h, fun _ ↦ hc, fun _ ↦ hl, h.elim (fun ⟨_, _, h, _⟩ ↦ h.ctx.tlt) fun ⟨_, _, _, h, _⟩ ↦ h.lt⟩

/-- **`segRun_libs` with the stops in a set that has `ColdStop`.** -/
theorem segRun_libs_cold {Stop : MachineState → Prop} {tls cell : BitVec 64} {off S S0 Sd : Nat} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hne : ∀ err, ¬ c.Run' c.x0 (.error err)) (h2 : ∀ st, ColdStop st → Stop st) (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ Stop st') ⟨c.m0, Host.addrOf c.k⟩ :=
  segRun_libs L F hne (setupStops_cold h2) hpre hc hS hpool hx hx'

/-- **`segRun_of_libs` with the stops in a set that has `ColdStop`.** -/
theorem segRun_of_libs_cold {Stp : MachineState → Prop} {rt : Runtime} {S Sr off Sd Sc : Nat} {σs : RtState} {ms : MachineData}
    {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} {tb : BitVec 64} {S0 k : Nat}
    {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (hN : RunFits (ProverAsm.Model.Execute.planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (ProverX64V3Clmul.Execute.ExecOnce.seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1))
    (h2 : ∀ st, ColdStop st → Stp st) (hS : Sr ≤ S)
    (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibs rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtOnce Stp rt tb off S0 S x program σs H0 ms :=
  segRun_of_libs hp hal hroom hv hsp hN (setupStops_cold h2) hS hc hlib

/-- **`ran_ends` to the caller**: where the model's dispatch failed, `segments::run` returns with `SegRunPost`. `pin`: the fact of the outputs' array's address. The pool
(`hsi`) and the links' table (`hls`) are known at the join. -/
theorem ran_ends_ret {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (pin : BitVec 64 → Prop) (L : MergeLib c.rt (c.S + WalkMem.walkFrame))
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code c.k) (E : EntryFacts c) (hpre : Leave.EntryPre c)
    (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + WalkMem.walkFrame)) (hdc : Leave.DispatchCounts c) (h : Merge.AtRan c s t yp p n es' bl own σ tb st)
    (hlk : LinksBy s) (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → pin ob) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧ SiteAt c σ' tb' (bl' ++ own') st'.data.dmem ∧
        ∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → pin ob) ∨
      (Failed c p n yp ∧ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
        SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0 st'.data) ∨
      ProverX64V3Clmul.Runtime.FailStop (Failed c p n yp ∧ ¬ WalkMem.BareKit c.K) st') st := by
  let _ : ObPin := ⟨pin, True⟩
  refine (ran_ends L hp E hpre hdrop hdc h hlk hpin hsi hls).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨bl', own', σ', tb', hs, hA, ⟨P, l, hP, -⟩, hp', -⟩ | ⟨hf, _, _, _, _, hR, -⟩ | h1
  · exact .done _ (.inl ⟨bl', own', σ', tb', hs, hA, ⟨P, l, hP⟩, hp'⟩)
  · exact (Leave.ret_run hp E.layout hpre.table.1 hR).mono fun _ h2 ↦ .inr (.inl ⟨hf, h2⟩)
  · exact .done _ (.inr (.inr h1))

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolRest.of_all
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_libs_cold
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs_cold
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ran_ends_ret
