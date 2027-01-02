import ProverX64V3Clmul.Runtime.Witness.Joint.TwoCalls
import ProverX64V3Clmul.Shim.P0910.BuildTarget
import ProverEnd.BuildOnLoaded
import ProverAsm.Heavy

/-!
# The premises of P.09 and P.10 at calls with two threads (x86-64)

**`build_premises_warm`**, **`build_premises_detected`**: all premises of `prove_build_on`, which are those of `Deployment.P09.Target.p09` (and so of `p10`, the same text) but for `LibraryAnswers` and `PassesFront`, hold together, with no premise, at one call of Prove and on one execution from it:

- at a call that finds a ready pool of two threads, whose second worker is there;
- at a call that finds no pool and two processors counted in `TOPOLOGY`, so that the setup of the pool is one for two threads.

`EntryPremises` has the premises on the code, the linked file, the library, the stacks, the state and the random bytes. The others stand beside it. The last part is the conclusion of `prove_build_on`: so no premise of it is left out.

**What they do not show.** The calls are built, not reached, on the model host with two threads (`ColdLib.host2`), where the C library is code on one thread. So `LibraryAnswers`, which asks that the library has no code in the program, does not hold there. The second thread is in the runtime's state and in the pool's memory. The program has one instruction. Which end of
`BuildOrStartEnd` the execution has is not said.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverX64V3Clmul.Runtime.Witness.Joint (offT warm_entry detected_entry)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The premises that `EntryPremises` does not have, and the conclusion. -/
private theorem build_of {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop} {Sw S Sc ke kp k ks kw : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {T : Nat → MachineState} {V : Hrk.Seen} {e : BitVec 64}
    (E : EntryPremises b wInput R M tbP offT Sw S Sc ke kp k ks kw t T e V) : ∃ (ex : Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
      ProverX64V3Clmul.Execute.SegRun.Top.SegMode.alloc.Ok wInput.adv ∧ CallRule b.m0 ∧ ReplayParts wInput.prog wInput.input wInput.adv ex (replayFactsOf hex).steps ∧
        BuildOrStartEnd .alloc C₀ b tbP offT ke M t wInput (replayFactsOf hex) V e T := by
  obtain ⟨ex, hex⟩ : ∃ ex, Exec.execute wInput.prog wInput.input wInput.adv = .ok ex := CallInput.executes
  obtain ⟨_, _, _, _, _, L⟩ := E.secs
  have hr : CallRule b.m0 := ⟨E.legal.hyp.align, E.legal.hyp.df⟩
  exact ⟨ex, hex, E.fits, hr, replayParts_of_execute hex _, prove_build_on (C₀ := C₀) (md := .alloc) E.fits E.list E.more E.prove E.execution E.once E.segments E.walk E.link L E.exec E.objects E.tables E.library E.getenv
    E.claimStack E.workerStack E.callerStack E.legal E.kept E.valid E.rate hex (replayFactsOf hex) (replayParts_of_execute hex _) E.trace E.base E.entry E.random E.mask⟩

/-- **P.09 and P.10 at a call with a ready pool of two threads.** -/
theorem build_premises_warm {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ b R M Sw S Sc ke kp k ks kw T, EntryPremises b wInput R M tbP offT Sw S Sc ke kp k ks kw none T bumpW seenE ∧
    (¬ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0) ∧ ∃ (ex : Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
      ProverX64V3Clmul.Execute.SegRun.Top.SegMode.alloc.Ok wInput.adv ∧ CallRule b.m0 ∧ ReplayParts wInput.prog wInput.input wInput.adv ex (replayFactsOf hex).steps ∧
        BuildOrStartEnd .alloc C₀ b tbP offT ke M none wInput (replayFactsOf hex) seenE bumpW T := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, E, h⟩ := warm_entry
  exact ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, E, h, build_of C₀ E⟩

/-- **P.09 and P.10 at a call that finds no pool and two processors counted.** -/
theorem build_premises_detected {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ b R M Sw S Sc ke kp k ks kw t T, EntryPremises b wInput R M tbP offT Sw S Sc ke kp k ks kw t T bumpW seenE ∧
    (PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem) ∧ ∃ (ex : Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
      ProverX64V3Clmul.Execute.SegRun.Top.SegMode.alloc.Ok wInput.adv ∧ CallRule b.m0 ∧ ReplayParts wInput.prog wInput.input wInput.adv ex (replayFactsOf hex).steps ∧
        BuildOrStartEnd .alloc C₀ b tbP offT ke M t wInput (replayFactsOf hex) seenE bumpW T := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, t, T, E, h⟩ := detected_entry
  exact ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, t, T, E, h, build_of C₀ E⟩

end ProverEnd

#guard_axioms ProverEnd.build_premises_warm
#guard_axioms ProverEnd.build_premises_detected
