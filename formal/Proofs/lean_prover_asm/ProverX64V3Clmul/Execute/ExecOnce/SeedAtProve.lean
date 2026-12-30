module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtCall
public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookupOf
public import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# The interpreter's call in `execute_once`, from `prove_published`'s premises (x86-64)

**`prove_to_seed_published`**: `prove_to_seed` with the placed code, the linked file, the library, the legal call and `start`'s contract as `prove_published` takes them. The premises on the
replay are not needed. `facts` is on the first call of `execute_once` (`FirstOnce`), not on Prove's entry: `prove_published` does not have it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Runs ColdStopIn)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {ex : Execution x.prog}

/-- **`leanvm_prover_prove` from its entry to the interpreter's call in `execute_once`**, from the premises of `prove_published` and four facts of the first call of `execute_once`. -/
theorem prove_to_seed_published
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : ProveLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    -- The statement's executor halts.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- The four facts of the first call of `execute_once`.
    (facts : ∀ program bl0 σ0 m0 σ H bl seg m, FirstOnce b tb off (S + segRunFrame + frameSize) (callMem tb M t) x program bl0 σ0 m0 σ H bl seg m →
      ∃ P, SeedFacts tb off program σ H m P) :
    Eventually (step1 Host.exe) (fun st ↦ (AtSeed b tb off S k ks ke (callMem tb M t) x st ∨ JoinStop st ∨ ColdStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨
      FinalK C₀ b tb x st) ∧ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  obtain ⟨_, hcp⟩ := K.cpuProve
  obtain ⟨_, hcw⟩ := K.executeWith
  obtain ⟨c1, -, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have b1 := B.build
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := ProverAsm.Contract.Prove.Handoff.isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := ProverAsm.Contract.Prove.Handoff.isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh B.df hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  obtain rfl := I.cellEq
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 :=
    (I.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  exact prove_to_seed (Block := Block) hp hcp hcw hcd c3 hdrop L.path hlk hxo B.contracts B.df (by omega) B.once I.hyp I.image I.hole I.ready I.safe I.mapped I.inputHole I.apart I.keys
    I.inputMapped I.live hMx hv hρ hstart hpl hks hke c1 (.of_getenv hvar hget hge hlib0.1 (by omega) hnw) h1 h2 h3 hex facts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_to_seed_published
