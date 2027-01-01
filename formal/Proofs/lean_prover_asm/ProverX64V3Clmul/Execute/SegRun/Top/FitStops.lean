module

public import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `segments::run`'s stops, with the condition under which only a failed allocation is one (x86-64)

`segRun_libs` and `segRun_of_libs` take a stop set that has each stop of a dispatch (`JoinStop`). A capacity overflow or a claim's panic is among these, and the code makes neither where the model's run
stays within what the code can do (`RunFits`).

- `CallFits`: what a call must meet for that: the run of its plan fits, its kit has few reads, and the code and the C library that the merge calls are there;
- `FitStop q`: a stop of a dispatch that is a failed allocation if `q` holds;
- **`segRun_libs_fit`**: `segRun_libs` for a stop set that has `FitStop (CallFits c)`;
- **`segRun_of_libs_fit`**: `segRun_of_libs_tight` for a stop set that has `FitStop` for the program's plan. Its calls are those with few shared reads, as `execute_once` makes them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **A stop of a dispatch, which is a failed allocation if `q` holds.** -/
def FitStop [Kraken.Labels] (q : Prop) (st : MachineState) : Prop := JoinStop st ∧ (q → AllocAbort st)

/-- **Where the call `c` of `segments::run` stops only at a failed allocation**: the model's run of its plan gives no error and has room for its events (`RunFits`); its kit reads programs whose functions and lines
have few bytes, and no long run of bytes; the code that the merge reaches is placed, and the C library meets its contracts at its own budget. -/
structure CallFits [Host] (c : Ctx) : Prop where
  run : RunFits c.plan c.x0
  kit : WalkMem.ShortKit c.K
  reads : SegWalk.NoLong c.K.reads
  merge : Merge.MergePlaced
  lib : LibSpecs c.rt c.rt.budget

end

public section

section
variable [Kraken.Labels] {q : Prop} {st : MachineState}

theorem FitStop.ofAbort (h : AllocAbort st) : FitStop q st := ⟨.inl h.1, fun _ ↦ h⟩

theorem FitStop.ofNot (hq : ¬ q) (h : JoinStop st) : FitStop q st := ⟨h, fun h' ↦ absurd h' hq⟩

end

variable [Host] {Stp : MachineState → Prop}

/-- **`segRun_libs` with its stops named**: where `CallFits c` holds, the segments stop only at a failed allocation. -/
theorem segRun_libs_fit {c : Ctx} {off S : Nat} {tls cell : BitVec 64} {S0 Sd : Nat} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (h1 : ∀ st, FitStop (CallFits c) st → Stp st) (h2 : SetupStops Stp c.rt tls off) (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ Stp st') ⟨c.m0, Host.addrOf c.k⟩ := by
  by_cases hf : CallFits c
  · let _ : WalkMem.SitesLaw := WalkMem.shortSites
    have so := Leave.Sofar.entry hpre
    have ha : ∀ st, AllocAbort st → Stp st := fun st h ↦ h1 st (.ofAbort h)
    have hN : ∀ {c'}, Calls c tls cell off Sd S c' → Prep.ClaimRuns AllocAbort c' S ∧ RunStops Stp c' := fun h ↦
      KitStops.narrow (off := off) hf.merge hf.lib hf.run ha _ _ _ _ (h.1.kit ▸ ⟨hf.kit, hf.reads⟩) h.1.rt h.1.plan h.1.start h.2.1 h.2.2
    have J : Joins (Calls c tls cell off Sd S) (fun s ↦ LoopBy s ∧ ShortBy s) Stp :=
      joins_of_at allocAbort_ok (fun _ h ↦ h) (fun h ↦ (hN h).1) (·.2.1) (·.2.2) (fun s (h : LoopBy s ∧ ShortBy s) ↦ h.1)
        (fun h K ↦ ⟨K.later h.1 so.apart (fun _ hb ↦ so.live_of_lv hb), h.2.1.cold K, h.2.2.cold K⟩) ha fun h _ ↦ (h.1.rt ▸ h2).poolEnds
    exact segRun_joins_at (·.2.1) J (fun _ h ↦ h) (fun _ ↦ bounds_keep) (fun h ↦ (hN h).2) ⟨.refl hpre.table.1, L, F⟩ hpre hc hS hpool ⟨hx, hx'⟩
  · exact segRun_libs L F (fun st h ↦ h1 st (.ofNot hf h)) h2 hpre hc hS hpool hx hx'

/-- **`segRun_libs_fit` with the ends of the call itself**: a stop of the segments (`FitStop`), or an end inside a setup that the run from this entry calls (`SetupStopIn`). -/
theorem segRun_libs_ends {c : Ctx} {off S : Nat} {tls cell : BitVec 64} {S0 Sd : Nat} (L : CallLib c tls cell off Sd) (F : LaunchLib c off S)
    (hpre : Leave.StartPre c) (hc : Contracts c.rt S0 tls cell off) (hS : S0 ≤ c.S)
    (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) (hx : LoopBy c.x0) (hx' : ShortBy c.x0) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ c', Calls c tls cell off Sd S c' ∧ AtRet c' st') ∨ FitStop (CallFits c) st' ∨
      SetupStopIn c.rt tls off ⟨c.m0, Host.addrOf c.k⟩ st') ⟨c.m0, Host.addrOf c.k⟩ :=
  eventually_tied (segRun_libs_fit L F (fun _ h ↦ .inl (.inl h)) (setupStops_abort (fun _ h _ ↦ .inl (.ofAbort h)) fun _ h ↦ .inr h) hpre hc hS hpool hx hx')

/-- **`segRun_of_libs` with its stops named**, for the calls with few shared reads: where the run of the program's plan fits, and the code and the library that the merge calls are there, the segments stop
only at a failed allocation. -/
theorem segRun_of_libs_fit [CallShape] {rt : Runtime} {S Sr off Sd Sc : Nat} {σs : RtState} {ms : MachineData}
    {KE : (BitVec 64 → Prop) → DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop} {tb : BitVec 64} {S0 k : Nat}
    {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {H0 : BitVec 64 → Prop}
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0)
    (hroom : drainFrame + 232 ≤ S + WalkMem.walkFrame) (hv : ProverAsm.Statement.ValidInput x) (hsp : ProverX64V3Clmul.Shim.StartProgram x program)
    (h1 : ∀ st, FitStop (RunFits (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) ∧
      Merge.MergePlaced ∧ LibSpecs rt rt.budget) st → Stp st)
    (h2 : SetupStops Stp rt tb off) (hS : Sr ≤ S) (hc : Contracts rt Sr tb (tb + addrOf workerIdDtpoffLabel) off)
    (hlib : OnceLibsAt FewKit rt S (tb + addrOf workerIdDtpoffLabel) off Sd Sc σs ms KE) : SegRunAtTight Stp rt tb off S0 S x program σs H0 ms := by
  by_cases hf : RunFits (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1
      (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) ∧
      Merge.MergePlaced ∧ LibSpecs rt rt.budget
  · have ha : ∀ st, AllocAbort st → Stp st := fun st h ↦ h1 st (.ofAbort h)
    exact segRun_of_libs_tight hp hal hroom hv hsp (.narrow ha) (.narrow hf.2.1 hf.2.2 hf.1 ha) (fun _ ↦ h2.poolEnds) hS hc hlib
  · have hj : ∀ st, JoinStop st → Stp st := fun st h ↦ h1 st (.ofNot hf h)
    exact segRun_of_libs_tight hp hal hroom hv hsp (.wide hj) (.wide hj) (fun _ ↦ h2.poolEnds) hS hc hlib

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_libs_fit
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_libs_ends
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_of_libs_fit
