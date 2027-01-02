import ProverX64V3Clmul.Runtime.Witness.Joint.ColdKeys
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverX64V3Clmul.Runtime.TraceBack
import ProverEnd.BuildOnLoaded

/-!
# The premises of P.09 and P.10 hold together on one host

`prove_build_each` is the run of P.09 and P.10 with `start`'s contract in the place of the contracts of the single calls for random bytes
(the landed P.09 and P.10 are `prove_build_on`'s text). One execution from Prove's entry comes to the build's start, and
from there to the window at 1856 (P.09) and to the join at 2009 and the packet at 2656 and 2658 (P.10), each or a stop of
the build after the cuts that it passed and before the next; or it is at no state at 118 with `BuildStart` (`BuildOrEnd`). `start`'s contract
comes from the random keys (`startEnds_of_keys`).

On `ColdLib.host2` every premise of that run holds together, the random keys among them (`cold_keys`), with one execution
from the entry (`trace_exists`). So both examples below have no premise left:

- `prove_build_each`, P.09's and P.10's run on the premises one by one;
- `prove_build_of_call`, the same with the call on a file given as one premise (`CallOnFile`).

**Limits.** These are consistency examples on a model library (`ColdCall.lean`'s text), and they show that the premises do
not exclude each other, no more:

- It is a first call: no pool, `TOPOLOGY` not detected. On this host `TOPOLOGY`'s setup stops when it is fresh, so the
  execution ends there; which case of `BuildOrEnd` it comes to is not said.
- `prove_build_on`, the text of `P09` and `P10`, is not witnessed here. `BuildTwo.lean` has its premises, for two threads.
- The forms on a loaded file (`prove_build_on_loaded`, `prove_build_on_loaded_on`, the text of `P09OnLoaded` and `P10OnLoaded`) are not witnessed:
  `host2` is no `mkX64HostExt` of a file that passes `proverFileOk`. Neither are the warm forms of `leanvm_prover_prove`
  (`prove_warm`, `prove_warm_on_loaded`): the later call's state is shown at a runtime of 64 bytes only, below the 1312 that
  the library's contracts need on this host.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace trace_exists)
open ProverX64V3Clmul.Shim.StartK (startEnds_of_keys)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverX64V3Clmul.Runtime.Witness.Joint (cold_keys)

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **P.09 and P.10 on `host2`, by `prove_build_each`**: all its premises hold together, the random keys among
them, so one execution from Prove's entry comes to the build's window and packet, or to a stop after the cuts it passed and before the next,
or to an end of `BuildOrEnd`. -/
example {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ (b : ProverX64V3Clmul.Shim.Ctx)
    (M : BitVec 64 → Prop) (cd : Nat) (ex : Execution wInput.prog)
    (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex) (r : Nat → MachineState),
    Trace r ∧ r 0 = ⟨b.m0, Host.addrOf b.k⟩ ∧
    BuildOrEnd .any C₀ b tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) cd M none wInput
      (replayFactsOf hex) r := by
  obtain ⟨b, R, M, Sw, cd, P, hrk, -, -⟩ := cold_keys (Sl := 400) (Nat.le_refl _)
  obtain ⟨_, _, k, ks, ke, W⟩ := runPlaces P.list
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  obtain ⟨ex, hex⟩ := P.halts
  obtain ⟨r, hr, h0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨b.m0, Host.addrOf b.k⟩
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibraryDf_of_stacks P.runtime P.df P.stack P.worker
  exact ⟨b, M, cd, ex, hex, r, hr, h0, prove_build_each (md := .any) (C₀ := C₀) trivial P.list P.more P.prove P.execution
    W.once W.segments W.walk P.link E P.exec P.objects B P.getenv h1 h2 h3 P.legal P.kept P.valid P.rate
    (startEnds_of_keys P.list B P.tables hrk P.legal.image) hex (replayFactsOf hex) (replayParts_of_execute hex _) hr (by rw [h0]; have h := P.base; rw [P.entry] at h; exact h) h0⟩

/-- **P.09 and P.10 on `host2`, by `prove_build_of_call`**: the call on a file (`CallOnFile`), the library's
contracts, the stacks and the random keys hold together, so the same run follows. -/
example {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ (b : ProverX64V3Clmul.Shim.Ctx)
    (M : BitVec 64 → Prop) (cd : Nat) (ex : Execution wInput.prog)
    (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex) (r : Nat → MachineState),
    Trace r ∧ r 0 = ⟨b.m0, Host.addrOf b.k⟩ ∧
    BuildOrEnd .any C₀ b tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) cd M none wInput
      (replayFactsOf hex) r := by
  obtain ⟨b, R, M, Sw, cd, P, hrk, -, -⟩ := cold_keys (Sl := 400) (Nat.le_refl _)
  obtain ⟨_, _, k, ks, ke, W⟩ := runPlaces P.list
  obtain ⟨ex, hex⟩ := P.halts
  obtain ⟨r, hr, h0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨b.m0, Host.addrOf b.k⟩
  have F : CallOnFile b wInput R tbP (tbP + addrOf workerIdDtpoffLabel)
      (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) M none :=
    ⟨P.list, P.more, P.link, P.secs, P.exec, P.objects, P.tables, P.legal, P.kept⟩
  exact ⟨b, M, cd, ex, hex, r, hr, h0, prove_build_of_call (C₀ := C₀) (md := .any) trivial ⟨P.legal.hyp.align, P.legal.hyp.df⟩
    ⟨P.prove, P.execution, W.once, W.segments, W.walk⟩ F P.runtime P.df P.getenv P.stack P.worker hrk P.valid P.rate hex
    hr (by rw [h0]; have h := P.base; rw [P.entry] at h; exact h) h0⟩

end ProverEnd
