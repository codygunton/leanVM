import ProverX64V3Clmul.Runtime.Threads.Pool.Dispatch

/-!
# Thread 0's phase in a window (threads, step 2)

`site_feet`'s phase `Q` for thread 0 (`site0_q`'s `hQ0`, `hQj`): from the moment `s` after the opening's store to
the entry word up to its entry of `drain` at `n 0`, and from `e₀`, where its `drain` has first ended, up to the
window's end `b`. Thread 0's drain is the dispatch's drain `0`, its only one. With that phase, three of
`site_feet`'s premises are facts of order alone:

- `phase0_q`: `site_feet`'s `hQ` (in the phase thread 0 runs no drain of the dispatch, and the phase lies in the
  window `[a, b)`);
- `phase0_in`: `site_feet`'s `h0Q` (from `s` on thread 0 is in its phase or in its `drain`);
- `phase0_out`: out of its phase and of its `drain` before `b` thread 0 is before `s`, so `site_feet`'s `hmem0` and
  `h0o` are asked only of the opening's tail and of thread 0's code before it.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64 ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk
open ProverAsm.Threads.Lift (IS)

/-- **Thread 0's phase** (`site_feet`'s `Q`): thread 0 only, from `s` up to its entry of `drain` at `n0`, and from
`e₀` (its `drain` ended) up to the window's end `b`. -/
def Phase0 (s n0 e₀ b j m : Nat) : Prop := j = 0 ∧ ((s ≤ m ∧ m < n0) ∨ (e₀ ≤ m ∧ m < b))

/-- `site0_q`'s `hQj`. -/
theorem Phase0.th {s n0 e₀ b j m : Nat} (h : Phase0 s n0 e₀ b j m) : j = 0 := h.1

/-- `site0_q`'s `hQ0`. -/
theorem phase0_zero {s n0 e₀ b m : Nat} : Phase0 s n0 e₀ b 0 m ↔ (s ≤ m ∧ m < n0) ∨ (e₀ ≤ m ∧ m < b) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {D : Nat → Prop} {th n : Nat → Nat} {X : Nat → MachineData} {a b s e₀ : Nat}

/-- **`site_feet`'s `hQ` at thread 0's phase**: there thread 0 runs no drain of the dispatch (before `n 0` none has
begun; from `e₀` its only one, drain `0`, has ended), and the phase lies in the window (`a ≤ s`, `n 0 ≤ b`). -/
theorem phase0_q (hth0 : th 0 = 0) (h0u : ∀ u, D u → th u = 0 → u = 0) (has : a ≤ s) (hsn : s ≤ n 0)
    (hnb : n 0 ≤ b) (hne : n 0 ≤ e₀) (hend : Ended r 0 (X 0) AtStop e₀) :
    ∀ j m, Phase0 s (n 0) e₀ b j m → (∀ u, th u = j → ¬ InD r D th n X AtStop b u m) ∧ a ≤ m ∧ m < b := by
  rintro j m ⟨rfl, h⟩
  have hw : a ≤ m ∧ m < b := by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  refine ⟨fun u hu hin ↦ ?_, hw⟩
  obtain rfl := h0u u hin.1 hu
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd hin.2.1 (by omega)
  · exact hin.2.2.2 e₀ hne h (by rw [hth0]; exact hend)

/-- Thread 0 in its `drain` at `m` in `[n 0, e₀)`, before `b`: its drain `0` entered, not yet ended. -/
theorem phase0_drain (hD0 : D 0) (hth0 : th 0 = 0) (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n')
    {m : Nat} (h1 : n 0 ≤ m) (h2 : m < e₀) (hmb : m < b) : InD r D th n X AtStop b 0 m :=
  ⟨hD0, h1, hmb, fun n' g1 g2 ↦ by rw [hth0]; exact hnE n' g1 (by omega)⟩

/-- From `s` on, before `b`, thread 0 is in its phase or in its `drain`. -/
theorem phase0_cover (hD0 : D 0) (hth0 : th 0 = 0)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n') {m : Nat} (hs : s ≤ m) (hmb : m < b) :
    Phase0 s (n 0) e₀ b 0 m ∨ ∃ u, th u = 0 ∧ InD r D th n X AtStop b u m := by
  by_cases h1 : m < n 0
  · exact .inl ⟨rfl, .inl ⟨hs, h1⟩⟩
  by_cases h2 : m < e₀
  · exact .inr ⟨0, hth0, phase0_drain hD0 hth0 hnE (by omega) h2 hmb⟩
  · exact .inl ⟨rfl, .inr ⟨by omega, hmb⟩⟩

/-- **`site_feet`'s `h0Q`** (`phase0_cover`). -/
theorem phase0_in (hD0 : D 0) (hth0 : th 0 = 0)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n') :
    ∀ m, s ≤ m → m < b → IS r 0 m → Phase0 s (n 0) e₀ b 0 m ∨ ∃ u, th u = 0 ∧ InD r D th n X AtStop b u m :=
  fun _ hs hmb _ ↦ phase0_cover hD0 hth0 hnE hs hmb

/-- **Out of its phase and of its `drain`, before `b`, thread 0 is before `s`** (`site_feet`'s `hmem0` and `h0o`
are asked of the opening's tail and of what precedes it only). -/
theorem phase0_out (hD0 : D 0) (hth0 : th 0 = 0)
    (hnE : ∀ n', n 0 ≤ n' → n' < e₀ → ¬ Ended r 0 (X 0) AtStop n') :
    ∀ m, m < b → (∀ u, th u = 0 → ¬ InD r D th n X AtStop b u m) → ¬ Phase0 s (n 0) e₀ b 0 m → m < s := by
  intro m hmb hno hnq
  refine Nat.lt_of_not_le fun hs ↦ ?_
  rcases phase0_cover hD0 hth0 hnE hs hmb with h | ⟨u, hu, h⟩
  · exact hnq h
  · exact hno u hu h

end

end ProverAsm.Threads.Pool
