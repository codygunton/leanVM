module

public import ProverX64V3Clmul.Runtime.BodyStep
public import ProverX64V3Clmul.Execute.ExecOnce.CallPlaces
import ProverAsm.Heavy

/-!
# Steps between the places of one execution (x86-64)

The proofs of the stretches of a function hold for any step relation. Here the relation speaks of the places of one execution `r`: a step from a state goes from each place where `r` is in it, so what a run of such steps comes to says how `r` went.

- **`PlaceStep r c G B`**: from each place `i ≥ c` with this state, `r` comes to a later place `j` with `G i j`, or to a place `u` with `G i u` and `B u`. **`along_place`**: a run of such steps is a way of `r`;
- `Seg r On e a Y i j`: `r` goes from `i` to `j` as `Own` says, and each state on the way is at an address of `On`, or `Y` holds of its address;
- `CallEnds r c e Y B`: the whole call of `e`: from its entry at the place `i`, `r` comes to its return with `Y` of each address on the way, or `B i`;
- **`stepOn_place`**, **`calls_place`**, `callEnds_place`: a function's own steps, a call by steps that `r` passes (`Passed`), and a whole call are such steps, with `Seg`;
- **`callEnds_of`**: a callee's contract gives its `CallEnds`, where `B` is a stop inside the call (`StopInCall`). `callEnds_named`: the same for stops that name the state at the call.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **A step between places of `r`** from `c` on. -/
def PlaceStep (r : Nat → MachineState) (c : Nat) (G : Nat → Nat → Prop) (B : Nat → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ∀ i, c ≤ i → r i = s → (∃ j, i ≤ j ∧ G i j ∧ P (r j)) ∨ ∃ u, i ≤ u ∧ G i u ∧ B u

/-- `Y` holds of the address of each state of `r` from `i` on and before `j`. -/
def Along (r : Nat → MachineState) (Y : Int64 → Prop) (i j : Nat) : Prop := ∀ k, i ≤ k → k < j → Y (r k).pc

/-- **The way of `r` from `i` to `j`**: `Own`, and each state on it is at an address of `On`, or `Y` holds of its address. -/
def Seg [Kraken.Labels] (r : Nat → MachineState) (On : Int64 → Prop) (e a : Int64) (Y : Int64 → Prop) (i j : Nat) : Prop := Own r On e a i j ∧ Along r (fun q ↦ On q ∨ Y q) i j

/-- **The whole call of the callee at `e`.** -/
def CallEnds [Kraken.Labels] (r : Nat → MachineState) (c : Nat) (e : Int64) (Y : Int64 → Prop) (B : Nat → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  s.pc = e ∧ ∀ i, c ≤ i → r i = s → (∃ j, i ≤ j ∧ Back (r i) (r j) ∧ Along r Y i j ∧ P (r j)) ∨ B i

/-- **`r` passes the steps of `tc`** from `c` on, and `Y` holds of the address of each state that they start from. -/
def Passed (r : Nat → MachineState) (c : Nat) (Y : Int64 → Prop) (tc : MachineState → (MachineState → Prop) → Prop) : Prop := ∀ i, c ≤ i → ∀ P, tc (r i) P → P (r (i + 1)) ∧ Y (r i).pc

end

public section

section
variable {r : Nat → MachineState} {c i j k : Nat} {Y : Int64 → Prop} {G : Nat → Nat → Prop} {B : Nat → Prop} {P : MachineState → Prop} {s : MachineState} {tc : MachineState → (MachineState → Prop) → Prop}

theorem Along.refl : Along r Y i i := fun _ h1 h2 ↦ absurd h2 (Nat.not_lt.2 h1)

theorem Along.trans (h : Along r Y i j) (h' : Along r Y j k) : Along r Y i k := fun n h1 h2 ↦ (Nat.lt_or_ge n j).elim (h n h1) fun h3 ↦ h' n h3 h2

/-- **A run of steps between places is a way of `r`.** -/
theorem along_place (h0 : ∀ i, G i i) (ht : ∀ i j k, G i j → G j k → G i k) (h : Eventually (PlaceStep r c G B) P s) (hc : c ≤ i) (hi : r i = s) : (∃ n, i ≤ n ∧ G i n ∧ P (r n)) ∨ ∃ u, i ≤ u ∧ G i u ∧ B u := by
  induction h generalizing i with
  | done s h => exact .inl ⟨i, Nat.le_refl _, h0 i, hi ▸ h⟩
  | step s mid hs _ ih =>
    rcases hs i hc hi with ⟨j, h1, h2, h3⟩ | h
    · rcases ih _ h3 (Nat.le_trans hc h1) rfl with ⟨n, h4, h5, h6⟩ | ⟨u, h4, h5, h6⟩
      · exact .inl ⟨n, Nat.le_trans h1 h4, ht _ _ _ h2 h5, h6⟩
      · exact .inr ⟨u, Nat.le_trans h1 h4, ht _ _ _ h2 h5, h6⟩
    · exact .inr h

/-- What a run of the steps of `tc` comes to, `r` comes to, with `Y` on the way. -/
theorem along_passed (hp : Passed r c Y tc) (h : Eventually tc P s) (hc : c ≤ i) (hi : r i = s) : ∃ n, i ≤ n ∧ Along r Y i n ∧ P (r n) := by
  induction h generalizing i with
  | done s h => exact ⟨i, Nat.le_refl _, .refl, hi ▸ h⟩
  | step s mid hs _ ih =>
    obtain ⟨h1, h2⟩ := hp i hc _ (hi ▸ hs)
    obtain ⟨n, h3, h4, h5⟩ := ih _ h1 (by omega) rfl
    exact ⟨n, by omega, fun k h6 h7 ↦ (Nat.eq_or_lt_of_le h6).elim (fun e ↦ e ▸ h2) fun h ↦ h4 k h h7, h5⟩

end

section
variable [Host] {r : Nat → MachineState} {c i j k : Nat} {On : Int64 → Prop} {e a : Int64} {Y : Int64 → Prop} {B : Nat → Prop} {tc : MachineState → (MachineState → Prop) → Prop}

omit [Host] in
theorem Seg.refl [Kraken.Labels] : Seg r On e a Y i i := ⟨.refl _, .refl⟩

omit [Host] in
theorem Seg.trans [Kraken.Labels] (h : Seg r On e a Y i j) (h' : Seg r On e a Y j k) : Seg r On e a Y i k := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **`along_place` for `Seg`.** -/
theorem along_seg {P : MachineState → Prop} {s : MachineState} (h : Eventually (PlaceStep r c (Seg r On e a Y) B) P s) (hc : c ≤ i) (hi : r i = s) : (∃ n, i ≤ n ∧ Seg r On e a Y i n ∧ P (r n)) ∨ ∃ u, i ≤ u ∧ Seg r On e a Y i u ∧ B u :=
  along_place (fun _ ↦ .refl) (fun _ _ _ ↦ .trans) h hc hi

/-- **A machine step from an address of `On`.** -/
theorem stepOn_place (ht : Trace r) {s : MachineState} {P : MachineState → Prop} (h : stepOn On s P) : PlaceStep r c (Seg r On e a Y) B s P := fun i _ hi ↦ by
  subst hi
  obtain ⟨-, h1⟩ := (ht i).resolve_right fun h' ↦ h'.1 ⟨_, h.2⟩
  refine .inl ⟨i + 1, by omega, ⟨.step h.1 (.refl _), fun k h2 h3 ↦ ?_⟩, h1 P h.2⟩
  obtain rfl : k = i := by omega
  exact .inl h.1

/-- **A call of `e` with return address `a` by steps of `tc`.** A stop of it in `Stp` is a stop of the way. -/
theorem calls_place {Stp : MachineState → Prop} (hp : Passed r c Y tc) (hB : ∀ i n, i ≤ n → Stp (r n) → B i) : CallsBy tc (PlaceStep r c (Seg r On e a Y) B) e a Stp := fun T hT s P he ha h ↦
  .step _ (fun q ↦ (q.pc = retOf s.data ∧ rspOf q.data = rspOf s.data + 8#64 ∧ P q) ∨ T q) (fun i hc hi ↦ by
    subst hi
    obtain ⟨n, h1, h2, h3⟩ := along_passed hp h hc rfl
    rcases h3 with h3 | h3
    · have hb : Back (r i) (r n) := ⟨h3.1, h3.2.1⟩
      have hne : i ≠ n := fun e ↦ hb.ne (e ▸ rfl)
      exact .inl ⟨n, h1, ⟨.call (by omega) he ha hb (.refl _), fun k h4 h5 ↦ .inr (h2 k h4 h5)⟩, .inl h3⟩
    · exact .inr ⟨i, Nat.le_refl _, .refl, hB i n h1 (hT _ h3)⟩) fun _ h ↦ .done _ h

/-- **A whole call of `e` with return address `a`** is one step. `hne`: the return address is not the entry. -/
theorem callEnds_place (hne : a ≠ e) : CallsBy (CallEnds r c e Y B) (PlaceStep r c (Seg r On e a Y) B) e a fun _ ↦ False := fun T hT s P he ha h ↦ by
  cases h with
  | done _ h => exact .done _ h
  | step _ mid hs hm =>
    refine .step _ (fun q ↦ (q.pc = retOf s.data ∧ rspOf q.data = rspOf s.data + 8#64 ∧ P q) ∨ T q) (fun i hc hi ↦ ?_) fun _ h ↦ .done _ h
    rcases hs.2 i hc hi with ⟨j, h1, hb, h2, h3⟩ | h
    · subst hi
      have hij : i ≠ j := fun e ↦ hb.ne (e ▸ rfl)
      refine .inl ⟨j, h1, ⟨.call (by omega) he ha hb (.refl _), fun k h4 h5 ↦ .inr (h2 k h4 h5)⟩, ?_⟩
      cases hm _ h3 with
      | done _ h => exact h
      | step _ _ hs' _ => exact absurd (ha.symm.trans (hb.1.symm.trans hs'.1)) hne
    · exact .inr ⟨i, Nat.le_refl _, .refl, h⟩

/-- **A callee's contract with stops in `E` gives its whole call**: the return, or a stop inside it. -/
theorem callEnds_of {γ : Type _} {E : MachineState → Prop} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} (hp : Passed r c Y tc) {g : γ} (h : ReturnsBy tc E e (P g) (Q g)) :
    ReturnsBy (CallEnds r c e Y fun u ↦ ∃ n, StopInCall r E e P Q u n ∧ Along r Y u n) (fun _ ↦ False) e (P g) (Q g) := fun m hm ↦ by
  refine .step _ (fun q ↦ (q.pc = retOf m ∧ rspOf q.data = rspOf m + 8#64 ∧ Q g m q.data) ∨ False) ⟨rfl, fun i hc hi ↦ ?_⟩ fun _ h ↦ .done _ h
  obtain ⟨n, h1, h2, h3⟩ := along_passed hp (h m hm) hc hi
  have hent : Entered r e P i g := by rw [Entered, hi]; exact ⟨rfl, hm⟩
  obtain ⟨j, h4, h5, h6⟩ := first_end (E := E) (Q := Q) hent ⟨n, h1, by rw [hi]; exact h3⟩
  have hjn : j ≤ n := Nat.not_lt.1 fun hlt ↦ by
    have := h6 n h1 hlt
    rw [hi] at this
    exact h3.elim this.1 this.2
  have hy : Along r Y i j := fun k h7 h8 ↦ h2 k h7 (Nat.lt_of_lt_of_le h8 hjn)
  rcases h5 with h5 | h5
  · rw [hi] at h5
    exact .inl ⟨j, h4, by rw [hi]; exact ⟨h5.1, h5.2.1⟩, hy, .inl h5⟩
  · exact .inr ⟨j, h5, hy⟩

/-- **`callEnds_of` for stops `G m` that depend on the state `m` at the call**: `B` says also that the stop is one of `G` for the state of `r` at its call. -/
theorem callEnds_named {γ : Type _} {E : MachineState → Prop} {G : MachineData → MachineState → Prop} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} (hp : Passed r c Y tc) (hG : ∀ m q, G m q → E q) {g : γ}
    (h : ∀ m, P g m → Eventually tc (fun q ↦ (q.pc = retOf m ∧ rspOf q.data = rspOf m + 8#64 ∧ Q g m q.data) ∨ G m q) ⟨m, e⟩) :
    ReturnsBy (CallEnds r c e Y fun u ↦ ∃ n, (StopInCall r E e P Q u n ∧ G (r u).data (r n)) ∧ Along r Y u n) (fun _ ↦ False) e (P g) (Q g) := fun m hm ↦ by
  refine .step _ (fun q ↦ (q.pc = retOf m ∧ rspOf q.data = rspOf m + 8#64 ∧ Q g m q.data) ∨ False) ⟨rfl, fun i hc hi ↦ ?_⟩ fun _ h ↦ .done _ h
  obtain ⟨n, h1, h2, h3⟩ := along_passed hp (h m hm) hc hi
  have hent : Entered r e P i g := by rw [Entered, hi]; exact ⟨rfl, hm⟩
  obtain ⟨j, h4, h5, h6⟩ := first_end (E := G m) (Q := Q) hent ⟨n, h1, by rw [hi]; exact h3⟩
  have hjn : j ≤ n := Nat.not_lt.1 fun hlt ↦ by
    have := h6 n h1 hlt
    rw [hi] at this
    exact h3.elim this.1 this.2
  have hy : Along r Y i j := fun k h7 h8 ↦ h2 k h7 (Nat.lt_of_lt_of_le h8 hjn)
  rcases h5 with h5 | h5
  · rw [hi] at h5
    exact .inl ⟨j, h4, by rw [hi]; exact ⟨h5.1, h5.2.1⟩, hy, .inl h5⟩
  · exact .inr ⟨j, ⟨⟨h5.1, hG _ _ h5.2.1, h5.2.2⟩, by rw [hi]; exact h5.2.1⟩, hy⟩

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.along_place
#guard_axioms ProverX64V3Clmul.DispKit.calls_place
#guard_axioms ProverX64V3Clmul.DispKit.callEnds_of
#guard_axioms ProverX64V3Clmul.DispKit.callEnds_named
