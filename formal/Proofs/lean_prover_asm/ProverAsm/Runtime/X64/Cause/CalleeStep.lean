module

public import ProverAsm.Runtime.X64.Cause.Function
import ProverAsm.Heavy

/-!
# A callee as one step, with what an execution does as its answers

A theorem on a function takes a callee by its contract: the callee comes back, or stops in some set of states. The set does not say that the execution `r` at hand is in the callee there. This
construction gives the place.

- `Host.over F r i E`: the program with data at the callees' entries `F`, and each of these callees as a step of the library. From a place `a` of `r` from `i` on, its answer is the first state of `r` after
  `a` at an address of `E (r a)`, where the call ends. Where there is none, it is the next state.
- `Exec.over`: `r` with each such call as one step is an execution there (`hop`).
- `over_meets`: the callee's contract holds there, and a stop is one of `r`, with the place of its call (`StopsIn`).
- **`stop_in_call`**, `function_stops_in_call`: so the function's theorem gives: `r` comes to its return, or to a stop inside a callee that `r` itself has entered and not left.
-/

namespace ProverAsm.Runtime.Cause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.LibStep (Back)
open Kraken (Labels)

@[expose] public section

/-- **`b` is the first place of `r` after `a` where the call entered at `a` ends**: at an address of `E (r a)`. -/
def FirstEnd (r : Nat → MachineState) (E : MachineState → Int64 → Prop) (a b : Nat) : Prop := a < b ∧ E (r a) (r b).pc ∧ ∀ c, a < c → c < b → ¬ E (r a) (r c).pc

/-- **What `r` does from its place `a` in one step over a call**: to the first end of the call, or to the next state if the call has no end. -/
def Hop (r : Nat → MachineState) (E : MachineState → Int64 → Prop) (a b : Nat) : Prop := FirstEnd r E a b ∨ (¬ ∃ b, FirstEnd r E a b) ∧ b = a + 1

/-- **The program with the callees at `F` as steps**, whose answers are what `r` does from its places from `i` on. -/
@[instance_reducible] noncomputable def _root_.Host.over (K : Host) (F : Int64 → Prop) (r : Nat → MachineState) (i : Nat) (E : MachineState → Int64 → Prop) : Host :=
  { K.mask (@AtBad K F) with
    library :=
      { entry := fun a ↦ K.library.entry a ∨ F a
        ans := fun s t ↦ (K.library.entry s.pc ∧ K.library.ans s t) ∨ (¬ K.library.entry s.pc ∧ ∃ a b, i ≤ a ∧ r a = s ∧ Hop r E a b ∧ r b = t)
        off := fun k d hd hz he ↦ by
          rw [show (K.mask (@AtBad K F)).prog[k]? = _ from @maskProg_getElem? K (@AtBad K F) _ k] at hd
          obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
          rw [show (K.mask (@AtBad K F)).layout.size k = _ from @mask_size K (@AtBad K F) _ k] at hz
          have e : ((K.mask (@AtBad K F)).layout.apply (K.mask (@AtBad K F)).prog).addrOf k = @Host.addrOf K k := @mask_addr K (@AtBad K F) _ k
          rw [e] at he
          unfold maskAt
          split
          · trivial
          · next h => exact he.elim (fun he ↦ K.library.off k d' hd' hz he) fun he ↦ absurd ⟨he, hz⟩ h }
    refuses := K.refuses }

/-- **The execution `r` stops in a callee**: it entered one of `F` at its place `a`, it has not come to the return address since, and its place `b` is a stop. -/
def StopsIn (F : Int64 → Prop) (r : Nat → MachineState) (i : Nat) (Stop : MachineState → Prop) (b : Nat) : Prop :=
  ∃ a, i ≤ a ∧ a < b ∧ F (r a).pc ∧ Stop (r b) ∧ ∀ c, a < c → c ≤ b → (r c).pc ≠ retOf (r a).data

/-- A step of `r` in which a call of `F` is one step. -/
noncomputable def next (F : Int64 → Prop) (r : Nat → MachineState) (E : MachineState → Int64 → Prop) (a : Nat) : Nat :=
  open Classical in if h : F (r a).pc ∧ ∃ b, FirstEnd r E a b then h.2.choose else a + 1

/-- The places that `r` passes from `i` on, with each call of `F` as one step. -/
noncomputable def hop (F : Int64 → Prop) (r : Nat → MachineState) (E : MachineState → Int64 → Prop) (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => next F r E (hop F r E i n)

end

public section

section
variable {K : Host} {F : Int64 → Prop} {r : Nat → MachineState} {i : Nat} {E : MachineState → Int64 → Prop}

/-- The labels are the same. -/
theorem over_labels : @instLabelsOfHost (K.over F r i E) = @instLabelsOfHost K := mask_inst

/-- The addresses are the same. -/
theorem over_addrOf (k : Nat) : @Host.addrOf (K.over F r i E) k = @Host.addrOf K k := mask_addrOf k

/-- **Code with no directive at a callee's entry** is in the program. -/
theorem over_placed {L : List Directive} {k : Nat} (h : @NativeRustcX64.Placed K L k) (hF : ∀ n < L.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + n) → ¬ F (@Host.addrOf K (k + n))) :
    @NativeRustcX64.Placed (K.over F r i E) L k := h.mask hF

theorem next_lt (a : Nat) : a < next F r E a := by
  unfold next
  split
  · next h => exact h.2.choose_spec.1
  · exact Nat.lt_succ_self a

theorem next_hop {a : Nat} (h : F (r a).pc) : Hop r E a (next F r E a) := by
  unfold next
  split
  · next h => exact .inl h.2.choose_spec
  · next h' => exact .inr ⟨fun h2 ↦ h' ⟨h, h2⟩, rfl⟩

theorem next_off {a : Nat} (h : ¬ F (r a).pc) : next F r E a = a + 1 := by
  unfold next
  rw [dite_eq_right fun h' ↦ h h'.1]

theorem hop_le (n : Nat) : i ≤ hop F r E i n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (next_lt _).le

/-- **`r` with each call of `F` as one step** is an execution of the program with these callees as steps. -/
theorem Exec.over (hr : @Exec K r) (hF : ∀ a, F a → ¬ (@Host.library K).entry a) : @Exec (K.over F r i E) fun n ↦ r (hop F r E i n) := by
  intro n Q h
  show Q (r (next F r E (hop F r E i n)))
  have hle : i ≤ hop F r E i n := hop_le n
  dsimp only at h
  generalize hop F r E i n = a at h hle
  by_cases hf : F (r a).pc
  · rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h _ (.inr ⟨hF _ hf, a, _, hle, rfl, next_hop hf, rfl⟩)
    · exact absurd (.inr hf) h
  · rw [next_off hf]
    rcases h with ⟨he, h⟩ | ⟨he, h⟩
    · have he : (@Host.library K).entry (r a).pc := he.resolve_right hf
      exact h _ (.inl ⟨he, hr a _ (.inl ⟨he, fun _ ht ↦ ht⟩)⟩)
    · refine hr a Q (.inr ⟨fun h' ↦ he (.inl h'), ?_⟩)
      have h : step1 (@Host.exe (K.mask (@AtBad K F))) (r a) Q := h
      unfold step1 at h ⊢
      rwa [@step_mask_eq K (@AtBad K F) _ _ fun k _ hk _ hm ↦ hf (hk ▸ hm)] at h

/-- **The library's contracts go over.** -/
theorem _root_.NativeRustcX64.Answers.over {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : (@Host.library K).entry entry) (h : @Answers K entry P Q) : @Answers (K.over F r i E) entry P Q :=
  fun m hm t ht ↦ ht.elim (fun ht ↦ h m hm t ht.2) fun ht ↦ absurd he ht.1

/-- The four contracts go over. -/
theorem Library.over {rt : Runtime} {S : Nat} (h : @Library K rt S) : @Library (K.over F r i E) rt S := by
  obtain ⟨h0, ha, h1, h2, h3, h4⟩ := h
  refine @Library.mk (K.over F r i E) rt S ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [over_labels]
  · exact fun l hl ↦ .inl (h0 l hl)
  · exact ha
  · exact fun σ ↦ (h1 σ).over (h0 _ (by simp))
  · exact fun σ ↦ (h2 σ).over (h0 _ (by simp))
  · exact fun σ n ↦ (h3 σ n).over (h0 _ (by simp))
  · exact fun σ ↦ (h4 σ).over (h0 _ (by simp))

/-- **The callee's contract at that program.** `hc`: in `r` each call of `f` with `P`, from its place `i` on, has a first end, which is its return with `Q` or a stop. Then `f` comes back with `Q`, or to a state
in which `r` itself stops in the callee. -/
theorem over_meets {f : Int64} (hf : F f) (hK : ¬ (@Host.library K).entry f) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {Stop : MachineState → Prop} (hret : ∀ s, E s (retOf s.data))
    (hc : ∀ a, i ≤ a → (r a).pc = f → P (r a).data → ∃ b, FirstEnd r E a b ∧ ((Back (r a) (r b) ∧ Q (r a).data (r b).data) ∨ (Stop (r b) ∧ (r b).pc ≠ retOf (r a).data))) :
    ∀ m, P m → Eventually (@Host.step (K.over F r i E)) (fun t ↦ (Back ⟨m, f⟩ t ∧ Q m t.data) ∨ ∃ b, i ≤ b ∧ r b = t ∧ StopsIn F r i Stop b) ⟨m, f⟩ := by
  intro m hm
  refine .step _ (fun t ↦ (Back ⟨m, f⟩ t ∧ Q m t.data) ∨ ∃ b, i ≤ b ∧ r b = t ∧ StopsIn F r i Stop b) (.inl ⟨.inr hf, fun t ht ↦ ?_⟩) fun _ ht ↦ .done _ ht
  obtain ⟨a, b, hia, ha, hop, rfl⟩ := (ht.resolve_left fun h ↦ hK h.1).2
  obtain ⟨b', h1, h2⟩ := hc a hia (by rw [ha]) (by rw [ha]; exact hm)
  have hb : FirstEnd r E a b := hop.resolve_right fun h ↦ h.1 ⟨b', h1⟩
  obtain rfl : b = b' := by
    rcases Nat.lt_trichotomy b b' with h | h | h
    · exact absurd hb.2.1 (h1.2.2 b hb.1 h)
    · exact h
    · exact absurd h1.2.1 (hb.2.2 b' h1.1 h)
  rcases h2 with h2 | ⟨h2, h3⟩
  · rw [ha] at h2
    exact .inl h2
  · refine .inr ⟨b, by have := hb.1; omega, rfl, a, hia, hb.1, by rw [ha]; exact hf, h2, fun c h4 h5 h6 ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le h5 with h5 | rfl
    · exact hb.2.2 c h4 h5 (h6 ▸ hret _)
    · exact h3 h6

/-- **A stop inside a callee is one of the execution itself.** `T`: the function's theorem at the program with the callees as steps, which takes them by contract alone. `D`: the other states where it ends. Then
`r` comes to a state of `D`, or it stops in a callee that it has entered and not left. -/
theorem stop_in_call (hr : @Exec K r) (hF : ∀ a, F a → ¬ (@Host.library K).entry a) {D Stop : MachineState → Prop} (T : Eventually (@Host.step (K.over F r i E)) (fun t ↦ D t ∨ ∃ b, i ≤ b ∧ r b = t ∧ StopsIn F r i Stop b) (r i)) :
    ∃ j, i ≤ j ∧ (D (r j) ∨ StopsIn F r i Stop j) := by
  obtain ⟨n, -, h⟩ := @Exec.meets (K.over F r i E) _ (Exec.over hr hF) _ _ T 0 rfl
  rcases h with h | ⟨b, h1, -, h2⟩
  · exact ⟨_, hop_le n, .inl h⟩
  · exact ⟨b, h1, .inr h2⟩

/-- **A function with callees that can stop, in one execution.** The callees are `f x`, with the contracts `P x`, `Q x`.

- `T`: the function's theorem at the program with the callees as steps. It takes them by contract: each comes back with `Q x`, or ends in `Z`. The function then comes to a state of `D`, or of `Z`.
- `Tf`: each callee's own theorem, where `r` calls it: it comes back with `Q x`, or to a state of `Stop`, or `r` comes to a place with `G`. It is read at the program with data at the return address of this call and at
  the stops' addresses `S`.

Then `r` comes to a state of `D`; or it stops in a callee that it has entered itself and not left (`StopsIn`); or it comes to a place with `G`. The first theorem speaks of no execution. -/
theorem function_stops_in_call {ι : Type} {f : ι → Int64} {P : ι → MachineData → Prop} {Q : ι → MachineData → MachineData → Prop} {S : Int64 → Prop} {D Stop : MachineState → Prop} {G : Nat → Prop} (hr : @Exec K r)
    (hK : ∀ x, ¬ (@Host.library K).entry (f x)) (hS : ∀ a, S a → ¬ (@Host.library K).entry a) (hStop : ∀ t, Stop t → S t.pc) (hf : ∀ x, ¬ S (f x))
    (hret : ∀ a x, i ≤ a → (r a).pc = f x → P x (r a).data → ¬ (@Host.library K).entry (retOf (r a).data) ∧ retOf (r a).data ≠ f x ∧ ¬ S (retOf (r a).data))
    (T : ∀ Z : MachineState → Prop, (∀ x m, P x m → Eventually (@Host.step (K.over (fun a ↦ ∃ x, a = f x) r i fun s a ↦ a = retOf s.data ∨ S a)) (fun t ↦ (Back ⟨m, f x⟩ t ∧ Q x m t.data) ∨ Z t) ⟨m, f x⟩) →
      Eventually (@Host.step (K.over (fun a ↦ ∃ x, a = f x) r i fun s a ↦ a = retOf s.data ∨ S a)) (fun t ↦ (D t ∨ Comes r i G t) ∨ Z t) (r i))
    (Tf : ∀ a x, i ≤ a → (r a).pc = f x → P x (r a).data →
      Eventually (@Host.step (K.second (fun y ↦ y = retOf (r a).data ∨ S y) (fun _ _ ↦ False) (@Host.refuses K))) (fun t ↦ (Back (r a) t ∧ Q x (r a).data t.data) ∨ Stop t ∨ Comes r i G t) (r a)) :
    (∃ j, i ≤ j ∧ (D (r j) ∨ StopsIn (fun a ↦ ∃ x, a = f x) r i Stop j)) ∨ ∃ j, i ≤ j ∧ G j := by
  by_cases hG : ∃ j, i ≤ j ∧ G j
  · exact .inr hG
  have hF : ∀ a, (∃ x, a = f x) → ¬ (@Host.library K).entry a := fun a ⟨x, h⟩ ↦ h ▸ hK x
  refine .inl ?_
  have hc : ∀ x a, i ≤ a → (r a).pc = f x → P x (r a).data → ∃ b, FirstEnd r (fun s a ↦ a = retOf s.data ∨ S a) a b ∧ ((Back (r a) (r b) ∧ Q x (r a).data (r b).data) ∨ (Stop (r b) ∧ (r b).pc ≠ retOf (r a).data)) := by
    intro x a ha hpc hP
    obtain ⟨h1, h2, h3⟩ := hret a x ha hpc hP
    obtain ⟨j, hj, hmin, h⟩ := (ends_at_first (Z := fun t ↦ (Back (r a) t ∧ Q x (r a).data t.data) ∨ Stop t) (G := G) hr (i := a) (fun y hy ↦ hy.elim (fun h ↦ h ▸ h1) (hS y)) (fun _ h ↦ h.elim (fun h ↦ .inl h.1.1) fun h ↦ .inr (hStop _ h))
      (fun _ _ _ _ _ _ h ↦ h) (eventually_weaken _ _ _ _ (fun t h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr fun b hb e ↦ absurd (h b (by omega) e) hG) (Tf a x ha hpc hP))).resolve_right
      fun ⟨j, hj, h⟩ ↦ hG ⟨j, by omega, h⟩
    have hne : ¬ ((r a).pc = retOf (r a).data ∨ S (r a).pc) := by
      rw [hpc]
      exact fun h ↦ h.elim (fun h ↦ h2 h.symm) (hf x)
    have hend : (r j).pc = retOf (r a).data ∨ S (r j).pc := h.elim (fun h ↦ .inl h.1.1) fun h ↦ .inr (hStop _ h)
    refine ⟨j, ⟨Nat.lt_of_le_of_ne hj ?_, hend, fun c h4 h5 ↦ hmin c h4.le h5⟩, h.imp id fun h ↦ ⟨h, fun e ↦ h3 (e ▸ hStop _ h)⟩⟩
    rintro rfl
    exact hne hend
  obtain ⟨j, h1, h⟩ := stop_in_call (D := fun t ↦ D t ∨ Comes r i G t) (Stop := Stop) hr hF (T _ fun x m hm ↦ over_meets ⟨x, rfl⟩ (hK x) (fun _ ↦ .inl rfl) (hc x) m hm)
  exact ⟨j, h1, h.elim (fun h ↦ h.elim .inl fun h ↦ absurd (h j h1 rfl) hG) .inr⟩

end

end

end ProverAsm.Runtime.Cause

#guard_axioms ProverAsm.Runtime.Cause.over_meets
#guard_axioms ProverAsm.Runtime.Cause.stop_in_call
#guard_axioms ProverAsm.Runtime.Cause.function_stops_in_call
