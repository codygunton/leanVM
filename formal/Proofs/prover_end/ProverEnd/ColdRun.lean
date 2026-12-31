module

public import ProverAsm.Witness.ColdCall
public import ProverEnd.Published

/-!
# The end theorem applied at a first call on a model host, with the contract of the random keys as its one premise

- `published_of_cold`: `prove_published_of_execute` takes `ColdPremises` (`ProverAsm/Witness/ColdCall.lean`) and `hrk`. So that list and `hrk` are all its premises.
- `cold_run`: this at the state of `cold_premises`.

**`hrk : RandomStateSpec` stays a premise, and by reading the source it asks more than the pinned code gives.** It asks a return from every state of its precondition, which does not fix the
16 bytes of the path's constant (`.LCPI1124_0`). With other bytes there, and `getrandom` marked as not available, the pinned code can panic. No theorem has a complete state for this.
So `cold_run` does not show that the end theorem has an instance. `published_of_cold_masked` and `cold_run_masked` ask the keys only of memory with those bytes (`RandomStateMasked`);
whether the model host meets that is not shown either.

The host is a model: its library is not glibc and makes no thread, and `TOPOLOGY`'s setup stops there when it is fresh. The conclusion has stops among its ends. No cold start
that succeeds is shown, and nothing is said of a real process.
-/

namespace ProverEnd

open NativeRustcX64 LeanVM.Prover ProverAsm.Runtime ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Witness.ColdCall (ColdPremises cold_premises)
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverAsm.Witness.EntryProve (tbP)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Shim.StartK (RandomStateSpec RandomStateMasked startWrites)

-- the imports have concrete instances of `Host`
set_option linter.concreteInstances false

public section

attribute [local instance high] instLabelsOfHost

/-- **The end theorem from `ColdPremises` and `hrk`**, on each host. -/
theorem published_of_cold [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (P : ColdPremises b x R M tb cell off Sw cd t)
    (hrk : RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : LeanVM.Semantics.Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  exact prove_published_of_execute P.list P.more P.prove P.execution P.link E P.exec P.objects P.tables P.runtime P.df P.getenv hrk P.stack P.worker P.legal P.kept P.valid
    P.rate hex

/-- **`published_of_cold` with the random keys for memory with the path's constant** (`RandomStateMasked`). -/
theorem published_of_cold_masked [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (P : ColdPremises b x R M tb cell off Sw cd t)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : LeanVM.Semantics.Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  exact prove_published_of_execute_masked P.list P.more P.prove P.execution P.link E P.exec P.objects P.tables P.runtime P.df P.getenv hrk P.stack P.worker P.legal P.kept
    P.valid P.rate hex

attribute [local instance high] ProverAsm.Witness.ColdLib.host2

/-- **The end theorem at the first call of `cold_premises`**, from `hrk` alone. What it does not show is in the module's text. -/
theorem cold_run {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw cd, ColdPremises b wInput R M tbP (tbP + addrOf workerIdDtpoffLabel)
      (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) Sw cd none ∧
    (RandomStateSpec b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tbP)) tbP →
      ∃ (ex : LeanVM.Semantics.Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
        ∀ {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)), Eventually (step1 Host.exe) (PublishedEnd C₀ b tbP (tbP + addrOf workerIdDtpoffLabel)
          (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) cd (b.rt.budget + 5896) (callMem tbP M none) wInput
          (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩) := by
  obtain ⟨b, R, M, Sw, cd, P, -, -⟩ := cold_premises hs
  obtain ⟨ex, hex⟩ := P.halts
  exact ⟨b, R, M, Sw, cd, P, fun hrk ↦ ⟨ex, hex, fun _ ↦ published_of_cold P hrk hex⟩⟩

/-- **`cold_run` with the random keys for memory with the path's constant** (`RandomStateMasked`). -/
theorem cold_run_masked {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw cd, ColdPremises b wInput R M tbP (tbP + addrOf workerIdDtpoffLabel)
      (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) Sw cd none ∧
    (RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tbP)) tbP →
      ∃ (ex : LeanVM.Semantics.Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
        ∀ {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)), Eventually (step1 Host.exe) (PublishedEnd C₀ b tbP (tbP + addrOf workerIdDtpoffLabel)
          (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) cd (b.rt.budget + 5896) (callMem tbP M none) wInput
          (replayFactsOf hex)) ⟨b.m0, Host.addrOf b.k⟩) := by
  obtain ⟨b, R, M, Sw, cd, P, -, -⟩ := cold_premises hs
  obtain ⟨ex, hex⟩ := P.halts
  exact ⟨b, R, M, Sw, cd, P, fun hrk ↦ ⟨ex, hex, fun _ ↦ published_of_cold_masked P hrk hex⟩⟩

end

#guard_axioms published_of_cold
#guard_axioms cold_run
#guard_axioms published_of_cold_masked
#guard_axioms cold_run_masked

end ProverEnd
