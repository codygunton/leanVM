module

public import ProverX64V3Clmul.Runtime.MetAt
import ProverAsm.Heavy

/-!
# A chain in one execution, with a stop only where the whole chain did not end before (x86-64)

A chain with stops says of each state after the named ones: it is there, or a stop is in its place. Such a stop is a later state, and it may come after the end of the whole chain. **`ChainEnd`** excludes this for one execution `t`:

- `whole`: the chain has no stop in it, and no state of `t` up to its end is a stop;
- `stopped`: the first stop of `t` is at the place `n`; no whole chain ended before `n`; and the chain with stops holds up to some place from `n` on.

`chain_end`: one of the two holds. The choice is classical: it takes nothing from the contracts.

**Not said**: that the stop in the chain of `stopped` is the one at `n`. The chain has steps in which the contracts allow no stop, and for these nothing is said of the states between.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The chain `P` with the stops `Stop` in the execution `t`.** `P S`: the chain where a state of `S` may stand in the place of a named one; `P₀`: the whole chain. -/
inductive ChainEnd [Host] (t : Nat → MachineState) (Stop : MachineState → Prop) (P₀ P : List MachineState → Prop) : Prop
  /-- The whole chain, and no stop up to its end. -/
  | whole {n : Nat} (chain : Met t P₀ n) (clean : ∀ i ≤ n, ¬ Stop (t i))
  /-- The first stop. No whole chain ended before it. -/
  | stopped {n k : Nat} (stop : Stop (t n)) (first : ∀ i < n, ¬ Stop (t i)) (before : ∀ i < n, ¬ Met t P₀ i) (order : n ≤ k) (chain : Met t P k)

end

public section

variable [Host] {t : Nat → MachineState} {Stop : MachineState → Prop} {P P' P₀ : List MachineState → Prop} {n : Nat}

/-- **A fact of the named states of an execution up to `n` may use that each of them is a state of it up to `n`.** -/
theorem met_le (h : Met t P n) (hP : ∀ L, (∀ q ∈ L, ∃ i ≤ n, t i = q) → P L → P' L) : Met t P' n := by
  obtain ⟨h1, M, h2, h3⟩ := h
  refine ⟨h1, M, h2, hP M (fun q hq ↦ ?_) h3⟩
  have mem : ∀ {T M : List MachineState}, Names T M → ∀ q ∈ M, q ∈ T := fun h ↦ by
    induction h with
    | nil => exact fun _ ↦ id
    | cons d _ ih => exact fun q hq ↦ (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (ih q h)
    | again _ ih => exact fun q hq ↦ (List.mem_cons.1 hq).elim (fun h ↦ h ▸ List.mem_cons_self) (ih q)
  rcases List.mem_cons.1 (mem h2 q hq) with rfl | h
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    have := List.mem_range'_1.1 hi
    exact ⟨i, by omega, e⟩

/-- **A chain in one execution is whole with no stop up to its end, or it has the first stop.** `hw`: a chain with no stop among its states is a whole one. -/
theorem chain_end (h : ∃ n, Met t P n) (hw : ∀ L, (∀ q ∈ L, ¬ Stop q) → P L → P₀ L) : ChainEnd t Stop P₀ P := by
  classical
  by_cases h0 : ∃ n, Met t P₀ n ∧ ∀ i ≤ n, ¬ Stop (t i)
  · obtain ⟨n, h1, h2⟩ := h0
    exact .whole h1 h2
  obtain ⟨k, hk⟩ := h
  have hs : ∃ i, i ≤ k ∧ Stop (t i) := by
    refine Classical.byContradiction fun hn ↦ h0 ⟨k, met_le hk fun L hL h ↦ hw L (fun q hq ↦ ?_) h, fun i hi h ↦ hn ⟨i, hi, h⟩⟩
    obtain ⟨i, hi, rfl⟩ := hL q hq
    exact fun h ↦ hn ⟨i, hi, h⟩
  have first : ∀ i < Nat.find hs, ¬ Stop (t i) := fun i hi h ↦ Nat.find_min hs hi ⟨by have := (Nat.find_spec hs).1; omega, h⟩
  exact .stopped (Nat.find_spec hs).2 first (fun i hi h ↦ h0 ⟨i, h, fun j hj ↦ first j (by omega)⟩) (Nat.find_spec hs).1 hk

/-- A weaker chain with stops. -/
theorem ChainEnd.mono (h : ChainEnd t Stop P₀ P) (hP : ∀ L, P L → P' L) : ChainEnd t Stop P₀ P' := by
  cases h with
  | whole h1 h2 => exact .whole h1 h2
  | stopped h1 h2 h3 h4 h5 => exact .stopped h1 h2 h3 h4 (met_le h5 fun L _ ↦ hP L)

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.chain_end
