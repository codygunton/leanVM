module

public import ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# One given execution from Prove's entry, through the call of `start` (x86-64)

`Trace t'` is one modeled execution, a state `t' k` for each number `k` of steps.

- `Trace.runs`: from each place of an execution to each later one there is a run;
- **`entry_on_trace`**: an execution from Prove's entry comes to a place in `G`, if each failed allocation is in `G` and each return of the call of `start` is followed by a place in `G`.

The proof takes `start` with what follows its return (`entry_started_cont`), so that a place of the execution inside the call is not forgotten at the return.

The contract of `start` is a premise. By reading the source, it has no end for a refused request for random bytes: coverage of a real process is not established.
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

open NativeRustcX64 ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.DispKit (Later Runs Trace later_of_eventually)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK (startWrites)

public section

/-- A state that this execution does not have needs nothing; for one that it has, the run from its first state is known. -/
theorem later_at [Host] {t : Nat → MachineState} {G : Nat → Prop} {s st : MachineState} (ht : Trace t) (h0 : t 0 = s) (h : Runs Host.exe s st → Eventually (step1 Host.exe) (Later t 0 G) st) :
    Eventually (step1 Host.exe) (Later t 0 G) st := by
  by_cases hs : ∃ i, t i = st
  · obtain ⟨i, rfl⟩ := hs
    exact h (h0 ▸ ht.runs (Nat.zero_le i))
  · exact .done _ fun i _ hi ↦ absurd ⟨i, hi⟩ hs

/-- **The run from Prove's entry on one execution**: what follows `start`'s return is `h`. -/
theorem entry_on_trace [Host] {t' : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} {G : Nat → Prop} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (L : BuildRunLink) (I : LegalCall b x R tb cell off M t)
    -- `t'` is one execution from Prove's entry.
    (ht : Trace t') (hbase : (t' 0).data.fsBase = Host.tp) (h0 : t' 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    (hA : ∀ k, AllocAbort (t' k) → G k)
    (h : ∀ r, StartReturned shimRepr b tb x r → Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ r → Eventually (step1 Host.exe) (Later t' 0 G) r) : ∃ k, G k := by
  have := (later_of_eventually ht hbase (entry_started_cont (Q := Later t' 0 G) I.hyp I.image hp (fun m hat hm hk ↦ (hstart m hat hm).bind fun r h ↦ ?_) L.path I.hole I.ready.random I.live (fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))) fun r hr ↦ later_at ht h0 (h r hr))) 0 (Nat.le_refl _) h0
  · exact this.imp fun _ h ↦ h.2
  · rcases h with h | h
    · exact hk r h.1 h.2.1 h.2.2
    · exact .done _ fun k _ hi ↦ ⟨k, Nat.le_refl _, hA k (hi ▸ h)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.DispKit.Trace.runs
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.entry_on_trace
