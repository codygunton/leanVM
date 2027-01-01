module

public import ProverAsm.Witness.ColdCall
public import ProverEnd.Refused

/-!
# The published run at a first call on a model host, where the system may refuse random bytes

- `published_of_cold_refused`: `prove_published_of_execute_refused` takes `ColdPremises` (`ProverAsm/Witness/ColdCall.lean`), `HrkLibc` and `PathMaskAt`. So these are all its premises. No contract of `start` or of `RandomState::new` is among them.
- `cold_run_refused`: this at the state of `cold_premises`.

**`HrkLibc` and `PathMaskAt` stay premises.** No theorem gives them for this host and this state, so `cold_run_refused` does not show that the end theorem has an instance. A correct library that gives `EINTR` twice in a row with nothing else changed does not meet `Retries`.

**Which run.** The list in `StartRefusedOn` is one of some run of the machine to the state at the end. A given execution at that state may have come another way.

The host is a model, as in `ColdRun.lean`: its library is not glibc and makes no thread, and `TOPOLOGY`'s setup stops there when it is fresh. No cold start that succeeds is shown, and nothing is said of a real process.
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
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)
open ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (RunsBy Steps)

-- the imports have concrete instances of `Host`
set_option linter.concreteInstances false

public section

attribute [local instance high] instLabelsOfHost

/-- **The published run from `ColdPremises` and the contracts of the random bytes' functions**, on each host.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem published_of_cold_refused [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd : Nat}
    (hrule : CallRule b.m0)
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (P : ColdPremises b x R M tb cell off Sw cd t)
    {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64} (hL : HrkLibc Q b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem)
    {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : LeanVM.Semantics.Execution x.prog} (hex : Exec.execute x.prog x.input x.adv = .ok ex) :
    Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tb cell off cd (b.rt.budget + 5896) (callMem tb M t) x (replayFactsOf hex) st ∨
      (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧ RunsBy Host.exe (AtCpuProve b tb cell off (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  exact prove_published_of_execute_refused P.list P.more P.prove P.execution P.link E P.exec P.objects P.runtime P.df P.getenv hL hmask P.tables P.stack P.worker hrule P.legal P.kept P.valid
    P.rate hex

attribute [local instance high] ProverAsm.Witness.ColdLib.host2

/-- **The published run at the first call of `cold_premises`**, from the contracts of the random bytes' functions and the constant's bytes. What it does not show is in the module's text. -/
theorem cold_run_refused {Sl : Nat} (hs : Sl ≤ 400) : ∃ b R M Sw cd, ColdPremises b wInput R M tbP (tbP + addrOf workerIdDtpoffLabel)
      (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) Sw cd none ∧
    ∀ {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}, HrkLibc Q b.rt.budget eno V → PathMaskAt b.m0.dmem →
      ∃ (ex : LeanVM.Semantics.Execution wInput.prog) (hex : Exec.execute wInput.prog wInput.input wInput.adv = .ok ex),
        ∀ {Block : Type} (C₀ : Callees (EntryTypes RunTrace Block)), Eventually (step1 Host.exe) (fun st ↦ PublishedEnd C₀ b tbP (tbP + addrOf workerIdDtpoffLabel)
          (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) cd (b.rt.budget + 5896) (callMem tbP M none) wInput (replayFactsOf hex) st ∨
          (∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧ StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) st) ∧
            RunsBy Host.exe (AtCpuProve b tbP (tbP + addrOf workerIdDtpoffLabel) (ProverAsm.Witness.PlaceCells.startOf ProverAsm.Witness.Place.All.cellsAt scratchDtpoffLabel) (callMem tbP M none) wInput) ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨b, R, M, Sw, cd, P, -, -⟩ := cold_premises hs
  obtain ⟨ex, hex⟩ := P.halts
  exact ⟨b, R, M, Sw, cd, P, fun hL hmask ↦ ⟨ex, hex, fun _ ↦ published_of_cold_refused ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P hL hmask hex⟩⟩

end

#guard_axioms published_of_cold_refused
#guard_axioms cold_run_refused

end ProverEnd
