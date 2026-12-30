module

public import ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# The pool and the links on each given execution of Prove (x86-64)

`Trace t'` is one modeled execution, a state `t' k` for each number `k` of steps. `Refused` is a set of places in it: that the system refused random bytes to `start` there. `StartOnTrace t' Refused`: `start`'s contract at the call that Prove
makes, for this execution: it returns, or fails to allocate, or comes to a place in `Refused`.

- **`pool_at_run_trace`**: each execution from Prove's entry has a place `k` where the state is an end of `pool_at_run`, or which is in `Refused`;
- **`prove_links_trace`**: the same for `prove_links`. Its path `l` to the state `t' k` is some path, as there.

The proofs take `start` with what follows its return (`entry_started_cont`), so that a place of the execution inside the call is not forgotten at the return.

**Open**: `StartOnTrace`, and the premises of `pool_at_run` and `prove_links` but the contract of `start`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

public section

/-- **An execution is a run**: from each of its places to each later one. -/
theorem Trace.runs [Host] {t : Nat → MachineState} (ht : Trace t) {i j : Nat} (h : i ≤ j) : Runs Host.exe (t i) (t j) := by
  induction h with
  | refl => exact .refl _
  | @step j _ ih =>
    rcases ht j with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact ih.trans (.step id h1 h2 (.refl _))
    · exact h2 ▸ ih

end

end ProverX64V3Clmul.DispKit

namespace ProverX64V3Clmul.Execute.ExecOnce

open LeanVM LeanVM.Prover LeanVM.Semantics NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff ProverAsm.Runtime ProverAsm.Statement.Commit.X64 Wave0.Runtime
open NativeRustc.ElfWitness (FlatSec Sizes)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Later OnPath Runs SetupStopIn Trace later_of_eventually namedLeg)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List

@[expose] public section

/-- **`start`'s contract at the call that Prove makes from `b`, on the execution `t`**. `G`: a set of places with all of `Refused` and all places of a failed allocation. If `t` comes to `G` from each return of the call, then it comes to `G` from the
call. -/
def StartOnTrace [Host] (t : Nat → MachineState) (Refused : Nat → Prop) (PR : ProverAsm.Model.End.ProgramRepr) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop) : Prop :=
  ∀ G : Nat → Prop, (∀ k, Refused k → G k) → (∀ k, AllocAbort (t k) → G k) → StartCont (Later t 0 G) PR b tb x R

end

public section

section
variable [Host] {t : Nat → MachineState} {G : Nat → Prop} {s st : MachineState}

/-- A state that this execution does not have needs nothing; for one that it has, the run from its first state is known. -/
private theorem later_at (ht : Trace t) (h0 : t 0 = s) (h : Runs Host.exe s st → Eventually (step1 Host.exe) (Later t 0 G) st) : Eventually (step1 Host.exe) (Later t 0 G) st := by
  by_cases hs : ∃ i, t i = st
  · obtain ⟨i, rfl⟩ := hs
    exact h (h0 ▸ ht.runs (Nat.zero_le i))
  · exact .done _ fun i _ hi ↦ absurd ⟨i, hi⟩ hs

omit [Host] in
/-- An end at its own place. -/
theorem later_end (h : ∀ k, t k = st → G k) : Later t 0 G st := fun i _ hi ↦ ⟨i, Nat.le_refl _, h i hi⟩

end

variable [Host] {t' : Nat → MachineState} {Refused : Nat → Prop} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **The run from Prove's entry on one execution**: what follows `start`'s return is `h`. -/
theorem entry_on_trace {G : Nat → Prop} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (I : LegalCall b x R tb cell off M t)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t`. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    (hG : ∀ k, Refused k → G k) (hA : ∀ k, AllocAbort (t' k) → G k)
    (h : ∀ r, StartReturned shimRepr b tb x r → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r → Eventually (step1 Host.exe) (Later t' 0 G) r) : ∃ k, G k := by
  have := (later_of_eventually ht (entry_started_cont I.hyp I.image hp (hstart G hG hA) L.path I.hole I.ready.random I.live (fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr ↦ later_at ht h0 (h r hr))) 0 (Nat.le_refl _) h0
  exact this.imp fun _ h ↦ h.2

/-- **`pool_at_run` on each execution**, where the system may refuse random bytes to `start`: a place `k` with an end of `pool_at_run`, or in `Refused`. -/
theorem pool_at_run_trace
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `M`, `t`: what earlier calls left.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t`. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', b.rt.budget ≤ S' → S' ≤ Sw → PoolParts b.rt S' Sw tb cell off) ∧ ∃ k,
      ((∃ (mx : MachineData) (C : Callees (EntryTypes RunTrace Block)), Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ ⟨mx, Host.addrOf cd⟩ ∧ AtBuildStart C b.rt (execStack b) cd tb off x ex.memory Rp.steps mx (t' k)) ∨
        ReturnK C₀ b tb x (t' k) ∨ AllocAbort (t' k) ∨
        ∃ σ m, SetupStopIn b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (t' k) ∨ SegStopIn (publishVocab tb off σ m m.dmem) b.rt S ⟨b.m0, Host.addrOf b.k⟩ (t' k)) ∨ Refused k := by
  refine ⟨fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2, entry_on_trace hp L I ht h0 hstart (fun _ h ↦ .inr h) (fun _ h ↦ .inl (.inr (.inr (.inl h)))) fun r hr _ ↦ ?_⟩
  -- to `cpu::prove`'s call, or Prove's return
  refine (cpu_prove_of_started (C₀ := C₀) hl hp L hlk hxo B I hMx hρ hr).bind fun st h ↦ later_at ht h0 fun hs ↦ ?_
  rcases h with h | h
  swap
  · exact .done _ (later_end fun _ e ↦ .inl (.inr (.inl (e ▸ h))))
  -- to `prove_execution`'s entry, or a stop in `execute_once`
  refine (published_entry_of_call (Block := Block) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) .wide hl hm hcd B hge h1 h2 h3 I hv hex h hs).bind fun st h ↦ later_at ht h0 fun hs ↦ ?_
  rcases h with h | ⟨σ, _, _, m, _, _, -, -, -, h, -⟩
  · exact (pool_of_entry hasAlloc_cause hl hm hcd L E B I hv hex Rp hparts h hs).mono fun _ ⟨mx, C, r, h⟩ ↦ later_end fun _ e ↦ .inl (.inl ⟨mx, C, r, e ▸ h.main⟩)
  · exact .done _ (later_end fun _ e ↦ .inl (.inr (.inr (h.imp (e ▸ ·) fun h ↦ ⟨σ, m, e ▸ h⟩))))

/-- **`prove_links` on each execution**, where the system may refuse random bytes to `start`: a place `k` with an end of `prove_links` on a path to it, or in `Refused`. -/
theorem prove_links_trace
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `t'` is one execution from Prove's entry. `hstart`: `start`'s contract at the call that Prove makes, on `t`. It allows a refusal.
    (ht : Trace t') (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace t' Refused shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ∃ k, (∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l (t' k) ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
            ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
            LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ∨ Refused k := by
  refine entry_on_trace hp L I ht h0 hstart (fun _ h ↦ .inr h) (fun k h ↦ .inl ⟨[t' k], ⟨h0 ▸ ht.runs (Nat.zero_le k), .refl _⟩, .inl ⟨_, List.mem_singleton_self _, .inl h⟩⟩) fun r hr hs ↦ ?_
  refine (links_of_started (C₀ := C₀) hl hm hp hcd hpl hks hke L E hlk hxo B hge h1 h2 h3 I hMx hv hρ hex Rp hparts hr hs).mono fun _ ⟨l, h1, h2⟩ ↦ later_end fun _ e ↦ .inl ⟨l, e ▸ h1, h2.imp_left fun ⟨q, hq, h⟩ ↦ ⟨q, hq, .inr h⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_trace
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_trace
