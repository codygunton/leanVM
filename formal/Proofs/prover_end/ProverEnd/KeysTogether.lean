import ProverX64V3Clmul.Runtime.Witness.Joint.ColdKeys
import ProverX64V3Clmul.Execute.ExecOnce.RowsMasked
import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
import ProverEnd.Published

/-!
# The end theorems of a call of Prove applied on one host, the random keys among their premises

`cold_keys` (`Joint/ColdKeys.lean`) has every premise of `prove_published_of_execute` together on `ColdLib.host2` at a
first call, `RandomStateMasked` among them; the facts on the replay come from the execution (`replayFactsOf`,
`replayParts_of_execute`) and the stacks from the library's budget (`proveLibrary_of_stacks`). So both theorems apply
there with no premise left:

- `pool_at_run_masked`: its first conclusion, the pool's parts at each stack from the runtime's budget to the workers';
- `prove_published_of_execute`: the run from Prove's entry to one of the ends of `PublishedEnd`.

These are consistency examples on a model library (`ColdCall.lean`'s text): its `TOPOLOGY` setup stops when fresh, so
the run ends there. They show that the premises do not exclude each other, not that a real process meets them.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverX64V3Clmul.Runtime.Witness.Joint (cold_keys)
open Wave0.Runtime

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **`pool_at_run_masked` on `host2`**: all its premises hold, the random keys among them, so the pool has its parts at
each stack from the runtime's budget to the workers'. -/
example {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ (b : ProverX64V3Clmul.Shim.Ctx) (Sw : Nat),
    ∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tbP (tbP + addrOf workerIdDtpoffLabel)
      (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) := by
  obtain ⟨b, R, M, Sw, cd, P, hrk, -, -⟩ := cold_keys (Sl := 400) (Nat.le_refl _)
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  obtain ⟨_, hex⟩ := P.halts
  obtain ⟨_, B, h1, h2, h3⟩ := proveLibrary_of_stacks P.runtime P.df P.stack P.worker
  exact ⟨b, Sw, (pool_at_run_masked (C₀ := C₀) P.list P.more P.prove P.execution P.link E P.exec P.objects P.tables B.toDf
    P.getenv h1 h2 h3 P.legal P.kept P.valid P.rate hrk hex (replayFactsOf hex) (replayParts_of_execute hex _)).1⟩

/-- **`prove_published_of_execute` on `host2`**: all its premises hold, the random keys among them, so Prove's run from
its entry reaches one of the ends of `PublishedEnd`. -/
example {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)) : ∃ (b : ProverX64V3Clmul.Shim.Ctx)
    (M : BitVec 64 → Prop) (cd : Nat) (ex : Execution wInput.prog)
    (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tbP (tbP + addrOf workerIdDtpoffLabel)
      (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) cd (b.rt.budget + 5896) (callMem tbP M none) wInput
      (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨b, R, M, Sw, cd, P, hrk, -, -⟩ := cold_keys (Sl := 400) (Nat.le_refl _)
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  obtain ⟨ex, hex⟩ := P.halts
  exact ⟨b, M, cd, ex, hex, prove_published_of_execute (C₀ := C₀) P.list P.more P.prove P.execution P.link E P.exec
    P.objects P.tables P.runtime P.df P.getenv hrk P.stack P.worker ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P.legal P.kept P.valid P.rate hex⟩

end ProverEnd
