module

public import ProverAsm.Runtime.X64.MaskedStepIn
public import ProverAsm.Runtime.X64.RustAllocLib
import ProverAsm.Heavy

/-!
# The second host of a run, and the cause of a failure

The theorems on the prover's code hold for every host. A contract of the C library says that `malloc` can answer null, so a theorem that allows a failure does not say that a request
was refused. It follows from the same theorem at a second host.

- `Host.second B no why`: the program of the first host with data at the addresses `B`, and its library without the answers `no`. `why` is what a null answer proves there.
- `Exec r`: `r` is an execution beside the library. `Exec.second`: an execution that comes to `B` first at its place `j`, and has no answer in `no` before `j`, is one of the second host, in
  which it stands still from `j` on.
- `ends_at_first`: a function that ends at the addresses `B`, ends at the first place of the execution there.
- **`ends_with_cause`**: a function that ends at the addresses `B` in success, or in a failure that only a null answer allows, ends in success, or has a null answer on the way.

An answer is not asked for: in a state where the first library has only null answers, the second has none. An execution is at no such state.
-/

namespace NativeRustcX64

open Kraken (Labels)
open ProverAsm.Runtime

@[expose] public section

/-- **The second host**: data at the addresses `B`, the library without the answers `no`, and `why` for what a null answer proves. -/
@[instance_reducible] noncomputable def _root_.Host.second (K : Host) (B : Int64 → Prop) (no : MachineState → MachineState → Prop) (why : Prop) : Host :=
  { K.mask (@AtBad K B) with
    library :=
      { entry := K.library.entry
        ans := fun s t ↦ K.library.ans s t ∧ ¬ no s t
        off := fun k d hd hz he ↦ by
          rw [show (K.mask (@AtBad K B)).prog[k]? = _ from @maskProg_getElem? K (@AtBad K B) _ k] at hd
          obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
          unfold maskAt
          split
          · trivial
          · rw [show (K.mask (@AtBad K B)).layout.size k = _ from @mask_size K (@AtBad K B) _ k] at hz
            exact K.library.off k d' hd' hz ((@mask_addr K (@AtBad K B) _ k).symm ▸ he) }
    refuses := why }

/-- **`r` is an execution beside the library.** At an entry of the library its next state is one of the answers, elsewhere one of the results of the machine's step. Where the machine cannot go on, this
says nothing of the next state. -/
def Exec [Host] (r : Nat → MachineState) : Prop := ∀ i, ∀ Q : MachineState → Prop, Host.step (r i) Q → Q (r (i + 1))

/-- **Each answer to a call entered at `entry`** is a return with `Q`. This is what a contract of an abstract library says: no step of the program is in it. -/
def Answers [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → ∀ t, Host.library.ans ⟨m, entry⟩ t → t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data

/-- From a place of `r` from `i` on, `r` comes to a place with `G`. -/
def Comes (r : Nat → MachineState) (i : Nat) (G : Nat → Prop) (st : MachineState) : Prop := ∀ a, i ≤ a → r a = st → ∃ b, i ≤ b ∧ G b

end

public section

/-- A contract on the answers is a contract of the call, in one step. -/
theorem Answers.spec [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : Host.library.entry entry) (h : Answers entry P Q) : Host.library.Spec entry P Q := fun m hm ↦
  .step _ (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data) (.inl ⟨he, h m hm⟩) fun _ ht ↦ .done _ ht

/-- **An execution comes to a state of each set that the machine surely reaches.** It passes no state without an answer, as it has a next state there. -/
theorem Exec.meets [Host] {r : Nat → MachineState} (hr : Exec r) {P : MachineState → Prop} {s : MachineState} (h : Eventually Host.step P s) : ∀ a, r a = s → ∃ b, a ≤ b ∧ P (r b) := by
  induction h with
  | done s h => exact fun a ha ↦ ⟨a, Nat.le_refl _, ha ▸ h⟩
  | step s mid hs _ ih =>
    intro a ha
    subst ha
    obtain ⟨b, h1, h2⟩ := ih _ (hr a mid hs) (a + 1) rfl
    exact ⟨b, by omega, h2⟩

section
variable {K : Host} {B : Int64 → Prop} {no : MachineState → MachineState → Prop} {why : Prop}

/-- The labels are the same. -/
theorem second_labels : @instLabelsOfHost (K.second B no why) = @instLabelsOfHost K := mask_inst

/-- The addresses are the same. -/
theorem second_addrOf (k : Nat) : @Host.addrOf (K.second B no why) k = @Host.addrOf K k := mask_addrOf k

/-- The machine's step is that of the masked program. -/
theorem second_exe : @Host.exe (K.second B no why) = @Host.exe (K.mask (@AtBad K B)) := rfl

/-- **Code with no directive at `B`** is in the second host's program. -/
theorem second_placed {F : List Directive} {k : Nat} (h : @Placed K F k) (hB : ∀ i < F.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + i) → ¬ B (@Host.addrOf K (k + i))) : @Placed (K.second B no why) F k :=
  h.mask hB

/-- **At an address of `B` the second host's machine stands still, or cannot go on.** -/
theorem second_still {u : MachineState} (h : B u.pc) {Q : MachineState → Prop} (hQ : step1 (@Host.exe (K.mask (@AtBad K B))) u Q) : Q u := by
  obtain ⟨m, a⟩ := u
  by_cases hk : ∃ i, i < (@Host.prog K).length ∧ @Host.addrOf K i = a ∧ 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) i
  · obtain ⟨i, hl, rfl, hz⟩ := hk
    exact absurd hQ (mask_stuck hl hz h)
  · refine (@step_none (K.mask (@AtBad K B)) a (fun i hl ha ↦ ?_) m Q).1 hQ
    rw [show (K.mask (@AtBad K B)).layout.size i = _ from mask_size i]
    exact Nat.eq_zero_of_not_pos fun hz ↦ hk ⟨i, lt_of_lt_of_eq hl maskProg_length, (mask_addrOf i).symm.trans ha, hz⟩

/-- **A step of the second host off `B`, with an answer that is not taken away**, holds for the next state of the execution. -/
theorem Exec.second_step {r : Nat → MachineState} (hr : @Exec K r) {a : Nat} (hB : ¬ B (r a).pc) (hno : (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) {Q : MachineState → Prop}
    (h : @Host.step (K.second B no why) (r a) Q) : Q (r (a + 1)) := by
  rcases h with ⟨he, h⟩ | ⟨he, h⟩
  · exact h _ ⟨hr a _ (.inl ⟨he, fun _ ht ↦ ht⟩), hno he⟩
  · refine hr a Q (.inr ⟨he, ?_⟩)
    have h : step1 (@Host.exe (K.mask (@AtBad K B))) (r a) Q := h
    unfold step1 at h ⊢
    rwa [@step_mask_eq K (@AtBad K B) _ _ fun k _ hk _ hm ↦ hB (hk ▸ hm)] at h

/-- **The execution up to its first place `j` at `B` is one of the second host**, which stands still there. -/
theorem Exec.second {r : Nat → MachineState} (hr : @Exec K r) (hE : ∀ a, B a → ¬ (@Host.library K).entry a) {i j : Nat} (hB : B (r j).pc) (hf : ∀ a, i ≤ a → a < j → ¬ B (r a).pc)
    (hno : ∀ a, i ≤ a → a < j → (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) : @Exec (K.second B no why) fun n ↦ r (min (i + n) j) := by
  intro n Q h
  dsimp only at h ⊢
  by_cases hn : i + n < j
  · rw [Nat.min_eq_left hn.le] at h
    rw [Nat.min_eq_left (by omega), ← Nat.add_assoc]
    exact hr.second_step (hf _ (Nat.le_add_right _ _) hn) (hno _ (Nat.le_add_right _ _) hn) h
  · rw [Nat.min_eq_right (by omega)] at h ⊢
    rcases h with ⟨he, -⟩ | ⟨-, h⟩
    · exact absurd he (hE _ hB)
    · exact second_still hB h

/-- **An execution that never comes to `B`** is one of the second host, if no answer is taken away. -/
theorem Exec.second_off {r : Nat → MachineState} (hr : @Exec K r) {i : Nat} (hf : ∀ a, i ≤ a → ¬ B (r a).pc) (hno : ∀ a, i ≤ a → (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) :
    @Exec (K.second B no why) fun n ↦ r (i + n) := fun _ _ h ↦ hr.second_step (hf _ (Nat.le_add_right _ _)) (hno _ (Nat.le_add_right _ _)) h

/-- **The contracts go over**: each answer of the second library is one of the first, and not in `no`. -/
theorem Answers.second {entry : Int64} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop} (h : @Answers K entry P Q)
    (hQ : ∀ m t, P m → ¬ no ⟨m, entry⟩ t → t.pc = retOf m → rspOf t.data = rspOf m + 8#64 → Q m t.data → Q' m t.data) : @Answers (K.second B no why) entry P Q' := fun m hm t ht ↦
  have ⟨h1, h2, h3⟩ := h m hm t ht.1
  ⟨h1, h2, hQ m t hm ht.2 h1 h2 h3⟩

/-- **The first arrival.** A function that ends at the addresses `B`, by its theorem at the program with data there, ends at the first place of `r` at `B`; or `r` comes to a place with `G`. -/
theorem ends_at_first {r : Nat → MachineState} (hr : @Exec K r) (hE : ∀ a, B a → ¬ (@Host.library K).entry a) {i : Nat} {Z : MachineState → Prop} {G : Nat → Prop} (hZ : ∀ st, Z st → B st.pc) {no why}
    (hno : ∀ j, (∀ a, i ≤ a → a < j → ¬ B (r a).pc) → ∀ a, i ≤ a → a < j → (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1)))
    (t : Eventually (@Host.step (K.second B no why)) (fun st ↦ Z st ∨ Comes r i G st) (r i)) : (∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ B (r a).pc) ∧ Z (r j)) ∨ ∃ j, i ≤ j ∧ G j := by
  by_cases hex : ∃ j, i ≤ j ∧ B (r j).pc
  swap
  · have hf : ∀ a, i ≤ a → ¬ B (r a).pc := fun a h h' ↦ hex ⟨a, h, h'⟩
    obtain ⟨n, -, h⟩ := @Exec.meets (K.second B no why) _ (hr.second_off (no := no) (why := why) hf fun a h ↦ hno (a + 1) (fun b h _ ↦ hf b h) a h (Nat.lt_succ_self a)) _ _ t 0 rfl
    exact h.elim (fun h ↦ absurd (hZ _ h) (hf _ (Nat.le_add_right _ _))) fun h ↦ .inr (h _ (Nat.le_add_right _ _) rfl)
  classical
  have hj := Nat.find_spec hex
  have hmin : ∀ a, i ≤ a → a < Nat.find hex → ¬ B (r a).pc := fun a h1 h2 h3 ↦ Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = j at hj hmin
  obtain ⟨hij, hB⟩ := hj
  obtain ⟨n, -, h⟩ := @Exec.meets (K.second B no why) _ (hr.second (no := no) (why := why) hE hB hmin (hno j hmin)) _ _ t 0 (by rw [Nat.add_zero, Nat.min_eq_left hij])
  rcases h with h | h
  · refine .inl ⟨j, hij, hmin, ?_⟩
    by_cases hn : i + n < j
    · rw [Nat.min_eq_left hn.le] at h
      exact absurd (hZ _ h) (hmin _ (Nat.le_add_right _ _) hn)
    · rwa [Nat.min_eq_right (by omega)] at h
  · exact .inr (h _ (by omega) rfl)

/-- **The cause of a failure.** `t1`: with data at the addresses `B`, where the function ends, it ends in success (`Ok`) or in a failure (`Fail`), or `r` comes to a place with `G`. `t2`: the same
theorem where no answer in `no` is given; there is no failure. Then in the execution `r` from its place `i`: the function ends in success; or it ends in a failure, and on the way the library gave an
answer in `no`; or `r` comes to a place with `G`. The place `j` is the first one at `B`. -/
theorem ends_with_cause {r : Nat → MachineState} (hr : @Exec K r) (hE : ∀ a, B a → ¬ (@Host.library K).entry a) {i : Nat} {Ok Fail : MachineState → Prop} {G : Nat → Prop} (hok : ∀ st, Ok st → B st.pc)
    (hfail : ∀ st, Fail st → B st.pc) {why : Prop} (t1 : Eventually (@Host.step (K.second B (fun _ _ ↦ False) why)) (fun st ↦ Ok st ∨ Fail st ∨ Comes r i G st) (r i))
    (t2 : Eventually (@Host.step (K.second B no False)) (fun st ↦ Ok st ∨ Comes r i G st) (r i)) :
    (∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ B (r a).pc) ∧ (Ok (r j) ∨ Fail (r j) ∧ ∃ a, i ≤ a ∧ a < j ∧ (@Host.library K).entry (r a).pc ∧ no (r a) (r (a + 1)))) ∨ ∃ j, i ≤ j ∧ G j := by
  have t1' := eventually_weaken _ _ (fun st ↦ (Ok st ∨ Fail st) ∨ Comes r i G st) _ (fun _ h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) .inr) t1
  rcases ends_at_first hr hE (fun _ h ↦ h.elim (hok _) (hfail _)) (fun _ _ _ _ _ _ h ↦ h) t1' with ⟨j, hij, hmin, h⟩ | h
  swap
  · exact .inr h
  by_cases hn : ∃ a, i ≤ a ∧ a < j ∧ (@Host.library K).entry (r a).pc ∧ no (r a) (r (a + 1))
  · exact .inl ⟨j, hij, hmin, h.imp id fun h ↦ ⟨h, hn⟩⟩
  have hB := h.elim (hok _) (hfail _)
  rcases ends_at_first hr hE hok (fun j' hmin' a h1 h2 h3 h4 ↦ hn ⟨a, h1, Nat.lt_of_lt_of_le h2 (Nat.le_of_not_lt fun h ↦ hmin' j hij h hB), h3, h4⟩) t2 with ⟨j', hij', hmin', h'⟩ | h
  · exact .inl ⟨j', hij', hmin', .inl h'⟩
  · exact .inr h

end

end

#guard_axioms Exec.second
#guard_axioms Exec.second_off
#guard_axioms ends_at_first
#guard_axioms ends_with_cause

end NativeRustcX64
