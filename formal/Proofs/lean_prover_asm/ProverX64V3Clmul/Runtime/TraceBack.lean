module

public import ProverX64V3Clmul.Runtime.Trace
public import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy

/-!
# From each execution back to `Eventually` (x86-64)

`Eventually.along_trace` goes from `Eventually` to each execution (`Trace`). Here is the way back:

- **`eventually_of_traces`**: if each execution from `s` comes to a place with `P`, by states in `On` alone, then `Eventually` has `P` from `s`, for a step that may be made only from states in `On`;
- **`eventually_iff_traces`**: with no such limit, both forms say the same;
- `trace_exists`: from each state there is an execution.

No premise is on the machine: not that a step is always possible, not that a state has finitely many next states, and no fairness. `Eventually` is inductive, and a state from which it fails has a next state from which it fails.

**What it does not give.** A statement for each execution that names a value (`∃ σ, …`) may name another one for each execution. A nested `Eventually` that names the value at the first place and then speaks of all that comes after it is more:
it needs a theorem that starts at the state of that place, with the value given, and then this lemma once more.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- An effect that surely ends has a state in each set that it surely reaches. -/
private theorem all_next {P : MachineState → Prop} {e : Effects} (h : e.All P) : ∃ s, ∀ Q : MachineState → Prop, e.All Q → Q s := by
  induction e with
  | done a => exact ⟨a, fun _ h ↦ h⟩
  | undefined _ ih =>
    obtain ⟨s, hs⟩ := ih (Kraken.NondetSupportingType.from_hash 0) (h _)
    exact ⟨s, fun Q hQ ↦ hs Q (hQ _)⟩
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

/-- **A step has a next state**, if each call of the library has an answer. -/
private theorem step_next [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {P : MachineState → Prop} {s : MachineState} (h : Host.step s P) :
    ∃ t, StepTo Host.exe s t :=
  h.elim (fun h ↦ (hlv s h.1).imp fun t ht _ hQ ↦ (hQ.resolve_right fun hx ↦ hx.1 h.1).2 t ht)
    fun h ↦ (all_next h.2).imp fun _ ht _ hQ ↦ ht _ (hQ.resolve_left fun hx ↦ h.1 hx.1).2

variable [Host] {tc : MachineState → (MachineState → Prop) → Prop} {On P : MachineState → Prop} {s : MachineState}

/-- **`Eventually` from the executions**: each execution from `s` has a place with `P`, and its states before that place are in `On`. `htc`: from a state in `On`, a step of the machine is a step of `tc`. -/
theorem eventually_of_traces (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (htc : ∀ st Q, On st → Host.step st Q → tc st Q) (h : ∀ t, Trace t → t 0 = s → ∃ j, P (t j) ∧ ∀ n < j, On (t n)) : Eventually tc P s := by
  classical
  refine Classical.byContradiction fun hs ↦ ?_
  -- each state has a next one; from a state in `On` where `Eventually` fails, one where it fails
  have next : ∀ st, ∃ st', (((∃ Q, Host.step st Q) ∧ StepTo Host.exe st st') ∨ ((¬ ∃ Q, Host.step st Q) ∧ st' = st)) ∧ (¬ Eventually tc P st → On st → ¬ Eventually tc P st') := fun st ↦ by
    by_cases hq : ∃ Q, Host.step st Q
    rotate_left
    · exact ⟨st, .inr ⟨hq, rfl⟩, fun hb _ ↦ hb⟩
    obtain ⟨Q, hQ⟩ := id hq
    by_cases hx : ∃ st', StepTo Host.exe st st' ∧ ¬ Eventually tc P st'
    · obtain ⟨st', h1, h2⟩ := hx
      exact ⟨st', .inl ⟨hq, h1⟩, fun _ _ ↦ h2⟩
    · obtain ⟨st', h1⟩ := step_next hlv hQ
      exact ⟨st', .inl ⟨hq, h1⟩, fun hb hon ↦ absurd (.step st (StepTo Host.exe st) (htc _ _ hon (stepOn_mono (fun _ h ↦ h.2.2) (stepOn_meet hQ))) fun st'' h2 ↦ Classical.byContradiction fun h3 ↦ hx ⟨st'', h2, h3⟩) hb⟩
  let f := fun st ↦ Classical.choose (next st)
  have hf := fun st ↦ Classical.choose_spec (next st)
  let t : Nat → MachineState := fun n ↦ Nat.rec s (fun _ st ↦ f st) n
  obtain ⟨j, hj, hon⟩ := h t (fun n ↦ (hf (t n)).1) rfl
  have bad : ∀ n, n ≤ j → ¬ Eventually tc P (t n) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ hs
    | succ n ih => exact fun hn ↦ (hf (t n)).2 (ih (Nat.le_of_succ_le hn)) (hon n hn)
  exact bad j (Nat.le_refl j) (.done _ hj)

/-- **`Eventually` from all executions of a thread.** A call of the library without an answer starts no execution, and `Eventually` holds there. -/
theorem eventually_of_all_traces (h : ∀ t, Trace t → t 0 = s → ∃ j, P (t j)) : Eventually (step1 Host.exe) P s := by
  classical
  refine Classical.byContradiction fun hs ↦ ?_
  have next : ∀ x : { st // ¬ Eventually (step1 Host.exe) P st }, ∃ y : { st // ¬ Eventually (step1 Host.exe) P st },
      ((∃ Q, Host.step x.1 Q) ∧ StepTo Host.exe x.1 y.1) ∨ ((¬ ∃ Q, Host.step x.1 Q) ∧ y.1 = x.1) := fun x ↦ by
    by_cases hq : ∃ Q, Host.step x.1 Q
    rotate_left
    · exact ⟨x, .inr ⟨hq, rfl⟩⟩
    obtain ⟨Q, hQ⟩ := id hq
    exact Classical.byContradiction fun hn ↦ x.2 (.step x.1 (StepTo Host.exe x.1) (fun _ ↦ stepOn_mono (fun _ h ↦ h.2.2) (stepOn_meet hQ))
      fun t ht ↦ Classical.byContradiction fun h3 ↦ hn ⟨⟨t, h3⟩, .inl ⟨hq, ht⟩⟩)
  let t : Nat → { st // ¬ Eventually (step1 Host.exe) P st } := fun n ↦ Nat.rec ⟨s, hs⟩ (fun _ x ↦ Classical.choose (next x)) n
  obtain ⟨j, hj⟩ := h (fun n ↦ (t n).1) (fun n ↦ Classical.choose_spec (next (t n))) rfl
  exact (t j).2 (.done _ hj)

/-- **From each state there is an execution.** -/
theorem trace_exists (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (s : MachineState) : ∃ t, Trace t ∧ t 0 = s := by
  classical
  have next : ∀ st, ∃ st', ((∃ Q, Host.step st Q) ∧ StepTo Host.exe st st') ∨ ((¬ ∃ Q, Host.step st Q) ∧ st' = st) := fun st ↦ by
    by_cases hq : ∃ Q, Host.step st Q
    · obtain ⟨Q, hQ⟩ := id hq
      obtain ⟨st', h⟩ := step_next hlv hQ
      exact ⟨st', .inl ⟨hq, h⟩⟩
    · exact ⟨st, .inr ⟨hq, rfl⟩⟩
  exact ⟨fun n ↦ Nat.rec s (fun _ st ↦ Classical.choose (next st)) n, fun n ↦ Classical.choose_spec (next _), rfl⟩

/-- **`Eventually P` is: each execution comes to `P`.** -/
theorem eventually_iff_traces (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (hb : s.data.fsBase = Host.tp) : Eventually (step1 Host.exe) P s ↔ ∀ t, Trace t → t 0 = s → ∃ j, P (t j) :=
  ⟨fun h _ ht h0 ↦ let ⟨j, _, hj⟩ := h.along_trace ht (h0 ▸ hb) h0; ⟨j, hj⟩,
    fun h ↦ eventually_of_traces hlv (On := fun _ ↦ True) (fun _ _ _ h _ ↦ h) fun t ht h0 ↦ let ⟨j, hj⟩ := h t ht h0; ⟨j, hj, fun _ _ ↦ trivial⟩⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.eventually_of_traces
#guard_axioms ProverX64V3Clmul.DispKit.eventually_iff_traces
#guard_axioms ProverX64V3Clmul.DispKit.trace_exists
