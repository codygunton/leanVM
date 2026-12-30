module

public import ProverX64V3Clmul.Execute.ExecOnce.EachCall
import ProverAsm.Heavy

/-!
# One given execution of Prove, from a chain that begins at `start`'s return (x86-64)

`r` is one execution from Prove's entry (`Trace`): it goes on as long as the machine can step. **`met_or_random`**: if from each return of `start` the chain for each execution comes to `P`, then `r` has a place `n` where `P` holds of its own states (`Met`), or a place where
its request for random bytes has no good end (`RandomEnd`). `start`'s failed allocation must be an end of `P`.

- `RandomEnd`: the system refused the request, it asks for the same call again for ever, or the request has no return; each with its places in `r`;
- **`start_on_each`**: `r` comes to the entry of `start` with its precondition, and from there to its return with the postcondition, to a failed allocation, or to such an end.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (CanEach.met CanIn Met Names Trace Trace.met later_of_eventually)
open ProverX64V3Clmul.Shim (startLabel)
open ProverX64V3Clmul.Shim.StartK (StartBlockedAt StartEndlessAt StartPostK StartPreK StartRefusedAt startWrites)
open ProverX64V3Clmul.Runtime (AllocAbort)
open scoped List

/-- **At the place `k` of `r` a request for random bytes, in the one call of `start`, has no good end**: the system refused it (`StartRefusedAt`), or it asks for the same call again for ever (`StartEndlessAt`), or the request has no return (`StartBlockedAt`). -/
@[expose] public def RandomEnd [Host] (b : ProverX64V3Clmul.Shim.Ctx) (V : Hrk.Seen) (eno : BitVec 64) (r : Nat → MachineState) (k : Nat) : Prop :=
  StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw So : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Hrk.Seen} {eno : BitVec 64} {P : List MachineState → Prop}

omit [Host] in
/-- The last state of a list is in each longer one. -/
theorem last_mem {L D : List MachineState} {q : MachineState} (h : D ++ [q] <+ L) : q ∈ L := h.subset (List.mem_append_right _ (List.mem_singleton_self q))

omit [Host] in
/-- A named state is one of the list. -/
theorem mem_of_names {Z L : List MachineState} {q : MachineState} (h : Names Z L) (hq : q ∈ L) : q ∈ Z := by
  induction h with
  | nil => exact hq
  | cons d _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (ih h)
  | again _ ih => exact (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) ih

/-- **A given execution has a place where `P` holds of its own states, or an end of its request for random bytes.** -/
theorem met_or_random (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t)
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- A failed allocation is an end of `P`.
    (hA : ∀ L q, AllocAbort q → [⟨b.m0, Host.addrOf b.k⟩, q] <+ L → P L)
    -- The chain from each return of `start`.
    (h : ∀ s, StartReturned shimRepr b tb x s → CanIn .each ⟨b.m0, Host.addrOf b.k⟩ [⟨b.m0, Host.addrOf b.k⟩] s P) :
    (∃ n, Met r P n) ∨ ∃ k, RandomEnd b V eno r k := by
  obtain ⟨k, hk⟩ := entry_on_trace (G := fun k ↦ (∃ n, Met r P n) ∨ RandomEnd b V eno r k) hp L I hr h0 (startOnTrace_calls hl B hT0 hr hL I.image hmask) (fun _ ↦ .inr)
    (fun k hk ↦ .inl (Trace.met (Q := AllocAbort) hr hk (h0 ▸ hA))) fun s hs _ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inl (CanEach.met (i := i) (by rw [h0, hi]; exact h s hs) hr)⟩
  exact hk.imp id fun h ↦ ⟨k, h⟩

/-- **The one call of `start` in a given execution**: its entry at `a`, and at `k` its return, a failed allocation, or an end of its request for random bytes. -/
theorem start_on_each (hl : ListPlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (B : ProveLibrary b.rt b.S Sw So tb cell off) (I : LegalCall b x R tb cell off M t)
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ a m k, a ≤ k ∧ r a = ⟨m, Kraken.label! startLabel⟩ ∧ AtStart b m ∧ StartPreK b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m ∧
      (((r k).pc = retOf m ∧ rspOf (r k).data = rspOf m + 8#64 ∧ StartPostK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb b.σ₀ x m (r k).data) ∨ AllocAbort (r k) ∨ RandomEnd b V eno r k) := by
  obtain ⟨a, -, m, hm, hat, hpre, -⟩ := (to_start (PR := shimRepr) I.hyp I.image hp L.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).along_trace hr h0
  obtain ⟨k, hk, h⟩ := later_of_eventually hr (startOnTrace_calls hl B hT0 hr hL I.image hmask
    (fun k ↦ ((r k).pc = retOf m ∧ rspOf (r k).data = rspOf m + 8#64 ∧ StartPostK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb b.σ₀ x m (r k).data) ∨ AllocAbort (r k) ∨ RandomEnd b V eno r k)
    (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inr (.inl h)) m hat hpre fun s h1 h2 h3 ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, .inl (hi ▸ ⟨h1, h2, h3⟩)⟩) a (Nat.zero_le _) hm
  exact ⟨a, m, k, hk, hm, hat, hpre, h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.met_or_random
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.start_on_each
