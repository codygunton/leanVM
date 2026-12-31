module

public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Runtime.OwnEnd
import ProverAsm.Heavy

/-!
# Where a stop of one execution stands: inside a call, or before a call (x86-64)

`r` is one execution; all is said by its places.

- **`StopInCall r E e P Q u n`**: `r` enters the callee at `e` at its place `u`, with the precondition `P g` for one ghost `g`, it is in `E` at `n`, and up to `n` it has not returned from this call with the postcondition `Q g`. So a state of `E` after the call's return is not one. `StopInCall.endsIn`: it is an end that a run
  reaches inside the call (`EndsIn`), as in `SetupStopOf`. That one speaks of a possible run to the state, this one of `r` itself;
`first_end`: a call of `r` that comes to a return or to `E` has a first of the two;
- **`NoneYet A n`**: no place up to `n` is in `A`. So a stop at `n` with `NoneYet A n` comes before each place in `A`;
- **`ProveCall r … i c`**: `start` returned at the place `i`, and at `c`, not before, `r` calls `cpu::prove` with what Prove owes there.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **A state of `E` at the place `n`, inside the call of `e` that `r` makes at `u`**: the call has not returned up to `n`. -/
def StopInCall [Kraken.Labels] {γ : Type _} (r : Nat → MachineState) (E : MachineState → Prop) (e : Int64) (P : γ → MachineData → Prop) (Q : γ → MachineData → MachineData → Prop) (u n : Nat) : Prop :=
  u ≤ n ∧ E (r n) ∧ ∃ g, Entered r e P u g ∧ ∀ j, u ≤ j → j ≤ n → ¬ Returned (Q g) (r u).data (r j)

/-- **No place up to `n` is in `A`.** -/
def NoneYet (A : Nat → Prop) (n : Nat) : Prop := ∀ j ≤ n, ¬ A j

end

public section

variable [Host] {γ : Type _} {r : Nat → MachineState} {E : MachineState → Prop} {e : Int64} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} {u n : Nat}

omit [Host] in
/-- **The first state in `S` from the place `c` on, if nothing in `A` stands up to it**; else a place in `A` with no state in `S` before it. -/
theorem first_unless {S A : Nat → Prop} {c n : Nat} (hc : c ≤ n) (hn : S n) : (∃ z, A z ∧ ∀ j, c ≤ j → j < z → ¬ S j) ∨ ∃ n, c ≤ n ∧ S n ∧ (∀ j, c ≤ j → j < n → ¬ S j) ∧ ∀ z, A z → n < z := by
  classical
  have hx : ∃ j, c ≤ j ∧ S j := ⟨n, hc, hn⟩
  by_cases hz : ∃ z, A z ∧ z ≤ Nat.find hx
  · obtain ⟨z, h1, h2⟩ := hz
    exact .inl ⟨z, h1, fun j hj hlt h ↦ Nat.find_min hx (Nat.lt_of_lt_of_le hlt h2) ⟨hj, h⟩⟩
  · exact .inr ⟨_, (Nat.find_spec hx).1, (Nat.find_spec hx).2, fun j hj hlt h ↦ Nat.find_min hx hlt ⟨hj, h⟩, fun z h1 ↦ Nat.lt_of_not_le fun h2 ↦ hz ⟨z, h1, h2⟩⟩

/-- A stop inside a call of `r` is an end that a run reaches inside the call. -/
theorem StopInCall.endsIn {s0 : MachineState} (h : StopInCall r E e P Q u n) (ht : Trace r) (h0 : Runs Host.exe s0 (r u)) : ∃ g, EndsIn E e (P g) (Q g) s0 (r n) := by
  obtain ⟨h1, h2, g, ⟨h3, h4⟩, h5⟩ := h
  have e1 : r u = ⟨(r u).data, e⟩ := by rw [← h3]
  refine ⟨g, h2, (r u).data, h4, e1 ▸ h0, e1 ▸ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  clear h2 e1 h1
  have key : ∀ d i, u ≤ i → (∀ j, u ≤ j → j ≤ i + d → ¬ Returned (Q g) (r u).data (r j)) → RunsBy Host.exe (Returned (Q g) (r u).data) (r i) (r (i + d)) := fun d ↦ by
    induction d with
    | zero => exact fun i _ _ ↦ .refl _
    | succ d ih =>
      intro i hi h
      have h' := ih (i + 1) (by omega) fun j h1 h2 ↦ h j h1 (by omega)
      rw [show i + 1 + d = i + (d + 1) by omega] at h'
      rcases ht i with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exact .step (h i hi (by omega)) h1 h2 h'
      · rwa [h2] at h'
  exact key d u (Nat.le_refl _) h5

omit [Host] in
/-- **The first end of a call of `r`**: its return, or a stop inside it. Before it there is no return and no state of `E`. -/
theorem first_end [Kraken.Labels] {g : γ} (hu : Entered r e P u g) (hx : ∃ j, u ≤ j ∧ (Returned (Q g) (r u).data (r j) ∨ E (r j))) :
    ∃ j, u ≤ j ∧ (Returned (Q g) (r u).data (r j) ∨ StopInCall r E e P Q u j) ∧ ∀ i, u ≤ i → i < j → ¬ Returned (Q g) (r u).data (r i) ∧ ¬ E (r i) := by
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hx
  have h3 : ∀ i, u ≤ i → i < Nat.find hx → ¬ Returned (Q g) (r u).data (r i) ∧ ¬ E (r i) := fun i hi hlt ↦ not_or.1 fun h ↦ Nat.find_min hx hlt ⟨hi, h⟩
  refine ⟨_, h1, ?_, h3⟩
  by_cases hr : Returned (Q g) (r u).data (r (Nat.find hx))
  · exact .inl hr
  · exact .inr ⟨h1, h2.resolve_left hr, g, hu, fun j hj hle ↦ (Nat.lt_or_eq_of_le hle).elim (fun h ↦ (h3 j hj h).1) fun h ↦ h ▸ hr⟩

end

end ProverX64V3Clmul.DispKit

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout (TablesBuilt)

@[expose] public section

/-- **Prove's call of `cpu::prove` at the place `c`**, on the program `program` in the blocks `bl` that `start` made, with the runtime at `σ`: `start` returned at `i`; `m` is the state at the entry, with the return address in Prove's code, and what the publication asks of a caller. -/
structure ProveCall [CallShape] [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) (x : Input) (i c : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop where
  order : i ≤ c
  started : StartReturned callRepr b tb x (r i)
  entry : r c = ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩
  ret : retOf m = Host.addrOf (b.k + 75)
  call : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m
  apart : ProverX64V3Clmul.Shim.ProgramApart bl m
  loaded : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m tb off
  tables : TablesBuilt m.dmem

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.DispKit.StopInCall.endsIn
#guard_axioms ProverX64V3Clmul.DispKit.first_end
