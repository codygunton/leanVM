module

public import ProverX64V3Clmul.Execute.ExecOnce.RowsTrace
import ProverAsm.Heavy

/-!
# The published run of Prove on each given execution of it (x86-64)

**`prove_published_trace`**: `prove_published` on one modeled execution `t'` that is given first (`Trace`). There is a place `k` where the state of `t'` is an end of `PublishedEnd`, or a return before `cpu::prove`'s call, or a stop: a failed allocation, a stop inside a setup or inside `segments::run`; or `k` is in `Refused`.

`PublishedEnd` has its ends before `prove_execution` only for a run that did not come there before. For a given execution they are said here without this.

**Not said**: that the call of `cpu::prove`, or a call behind a stop, is on `t'`: `PublishedEnd` names them by a possible run to the state.

**Open**: `StartOnTrace`, and the premises of `prove_published` but the contract of `start`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn SetupStopOf SetupsEnd setupsEnd_of eventually_runsBy)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (joinStop_ok)
open ProverX64V3Clmul.Shim.StartK (StartSpecAlloc startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.DispKit (Trace)

public section

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **`prove_published` on each execution**, where the system may refuse random bytes to `start`. -/
theorem prove_published_trace
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract on `t'`, at each state that `AtStart` allows. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R) :
    ∃ k, (PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp (t' k) ∨ ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
      ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ Refused k := by
  refine entry_on_trace hp L I ht h0 hstart (fun _ h ↦ .inr h) (fun _ h ↦ .inl (.inr (.inr (.inl h)))) fun r hr _ ↦ ?_
  refine (cpu_prove_of_started (C₀ := C₀) hl hp L hlk hxo B I hMx hρ hr).bind fun st h ↦ later_at ht h0 fun hs ↦ ?_
  rcases h with h | h
  swap
  · exact .done _ (later_end fun _ e ↦ .inl (.inr (.inl (e ▸ h))))
  refine (published_entry_of_call (Block := Block) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hcd B hge h1 h2 h3 I hv hex h hs).bind fun st h ↦ later_at ht h0 fun hs ↦ ?_
  rcases h with h | ⟨σ, _, _, m, _, _, -, -, -, h, -⟩
  · exact (published_of_entry (C₀ := C₀) .wide hl hm hcd L E B I hv hex Rp hparts h hs).mono fun _ h ↦ later_end fun _ e ↦ .inl (.inl (e ▸ h))
  · exact .done _ (later_end fun _ e ↦ .inl (.inr (.inr (h.imp (e ▸ ·) fun h ↦ ⟨σ, m, e ▸ h⟩))))

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_published_trace
