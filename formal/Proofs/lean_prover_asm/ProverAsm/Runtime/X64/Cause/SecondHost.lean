module

public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Runtime.TraceOff
import ProverAsm.Heavy

/-!
# The host of one execution, and the cause of a failure

The theorems on the prover's code hold for every host. `Host.refuses` is one proposition for the whole host, and a library that meets its contracts refuses some request, so on a given host it says nothing of a given execution.
The cause comes from the same theorem at another host, made from the execution `r`.

- `Host.second B no why`: the program of the first host with data at the addresses `B`, its library without the answers `no`, and `why` for `Host.refuses`.
- `Trace.second`: an execution that stands still from its first place at `B` on (`Trace.haltAt`), and has no answer in `no`, is one of the second host.
- **`ends_with_cause`**: a function that ends at the addresses `B`, in success, or in a failure for which each host gives `Host.refuses`. In each execution it ends at the first place at `B`, in success, or in a failure with an answer in `no` on the way.

An answer is not asked for. In a state where the first library has only answers in `no`, the second has none. Then each set is surely reached from there (`Eventually`), so each contract holds there. The execution is at no such state.
So no contract, and no theorem that is used here, may ask that the library answers (`HostLib.Live`).
-/

namespace NativeRustcX64

open Kraken (Labels)
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The second host**: data at the addresses `B`, the library without the answers `no`, and `why` for what a null answer proves.

What `why` has to be, for a function that dispatches to the thread pool: "a request for memory on this execution got none, **or one of a claim in a dispatch of this execution**" (`Cause.Failed`, `Cause.NoMemoryOr`). The stop of a dispatch
(`DrainStop`) names a fact `short` on the claims' requests with `short → Host.refuses`, so here `short` must give `why`. The end statement has the same two cases. -/
@[instance_reducible] noncomputable def _root_.Host.second (K : Host) (B : Int64 → Prop) (no : MachineState → MachineState → Prop) (why : Prop) : Host :=
  { K.mask (@AtBad K B) with
    library :=
      { (K.mask (@AtBad K B)).library with
        ans := fun s t ↦ K.library.ans s t ∧ ¬ no s t
        fs := fun s t h ↦ K.library.fs s t h.1 }
    refuses := why }

/-- **Each answer to a call entered at `entry`**, in the thread of `Host.tp`, is the call's return with `Q`. This is a contract on the library's answers alone: no step of the program is in it. `Spec` says less: after the answer the program may run on before `Q` holds. -/
def Answers [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → m.fsBase = Host.tp → ∀ t, Host.library.ans ⟨m, entry⟩ t → t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data

/-- **An answer in `no` between the places `i` and `j`** of the execution. -/
def Gave [Host] (no : MachineState → MachineState → Prop) (r : Nat → MachineState) (i j : Nat) : Prop := ∃ a, i ≤ a ∧ a < j ∧ Host.library.entry (r a).pc ∧ no (r a) (r (a + 1))

end

public section

/-- A contract on the answers is a contract of the call. -/
theorem Answers.spec [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (he : Host.library.entry entry) (h : Answers entry P Q) : Spec entry P Q := fun m hm ↦
  .step _ (fun t ↦ t.pc = retOf m ∧ rspOf t.data = rspOf m + 8#64 ∧ Q m t.data) (fun hb ↦ .inl ⟨he, h m hm hb⟩) fun _ ht ↦ .done _ ht

section
variable {K : Host} {B : Int64 → Prop} {no : MachineState → MachineState → Prop} {why : Prop}

/-- The labels are the same. -/
theorem second_labels : @instLabelsOfHost (K.second B no why) = @instLabelsOfHost K := mask_inst

/-- The addresses are the same. -/
theorem second_addrOf (k : Nat) : @Host.addrOf (K.second B no why) k = @Host.addrOf K k := mask_addrOf k

/-- **Code with no directive at `B`** is in the second host's program. -/
theorem second_placed {F : List Directive} {k : Nat} (h : @Placed K F k) (hB : ∀ i < F.length, 0 < @Kraken.Layout.size _ _ (@Host.prog K) (@Host.layout K) (k + i) → ¬ B (@Host.addrOf K (k + i))) : @Placed (K.second B no why) F k :=
  h.mask hB

/-- **At an address of `B` the second host's machine stands still, or cannot go on.** -/
theorem second_still {u : MachineState} (h : B u.pc) {Q : MachineState → Prop} (hQ : _root_.step1 (@Host.exe (K.mask (@AtBad K B))) u Q) : Q u := by
  rcases step_mask_raw hQ with ⟨-, h, -⟩ | ⟨hx, -⟩
  · exact h
  · refine absurd (fun k _ e _ ↦ ?_) hx
    show B (@Host.addrOf K k)
    rw [e]
    exact h

/-- **A step of the second host off `B`, with an answer that is not taken away**, holds for the next state of the execution. -/
theorem second_step {r : Nat → MachineState} (hr : @Trace K r) {a : Nat} (hB : ¬ B (r a).pc) (hno : (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) {Q : MachineState → Prop}
    (h : @Host.step (K.second B no why) (r a) Q) : Q (r (a + 1)) := by
  have next : ∀ R : MachineState → Prop, @Host.step K (r a) R → R (r (a + 1)) := fun R hR ↦ ((hr a).resolve_right fun h ↦ h.1 ⟨R, hR⟩).2 R hR
  rcases h with ⟨he, h⟩ | ⟨he, h⟩
  · exact h _ ⟨next _ (.inl ⟨he, fun _ ht ↦ ht⟩), hno he⟩
  · exact next Q (step_shut (H := K) (Bad := B) hB |>.1 (.inr ⟨he, h⟩))

/-- **What the second host surely reaches from a place of the execution, the execution reaches**, by its first place `j` at `B`, if it has no answer in `no` before. -/
theorem second_meets {r : Nat → MachineState} (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp) (hE : ∀ a, B a → ¬ (@Host.library K).entry a) {i j : Nat} (hij : i ≤ j) (hj : B (r j).pc) (hf : ∀ a, i ≤ a → a < j → ¬ B (r a).pc)
    (hno : ∀ a, i ≤ a → a < j → (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) {P : MachineState → Prop}
    (h : Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) P (r i)) : ∃ a, i ≤ a ∧ a ≤ j ∧ P (r a) := by
  have key : ∀ s, Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) P s → ∀ a, i ≤ a → a ≤ j → r a = s → ∃ b, i ≤ b ∧ b ≤ j ∧ P (r b) := by
    intro s h
    induction h with
    | done s h => exact fun a h1 h2 e ↦ ⟨a, h1, h2, e ▸ h⟩
    | step s mid hs _ ih =>
      intro a h1 h2 e
      subst e
      have hs := hs ((@Trace.base K r hr a).trans hbase)
      rcases Nat.lt_or_ge a j with hl | hl
      · exact ih _ (second_step hr (hf a h1 hl) (hno a h1 hl) hs) (a + 1) (by omega) hl rfl
      · obtain rfl : a = j := Nat.le_antisymm h2 hl
        rcases hs with ⟨he, -⟩ | ⟨-, hs⟩
        · exact absurd he (hE _ hj)
        · exact ih _ (second_still hj hs) a h1 h2 rfl
  exact key _ h i (Nat.le_refl _) hij rfl

/-- **An execution that never comes to `B`** reaches it too, where no answer is taken away. -/
theorem second_meets_off {r : Nat → MachineState} (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp) {i : Nat} (hf : ∀ a, i ≤ a → ¬ B (r a).pc)
    (hno : ∀ a, i ≤ a → (@Host.library K).entry (r a).pc → ¬ no (r a) (r (a + 1))) {P : MachineState → Prop}
    (h : Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) P (r i)) : ∃ a, i ≤ a ∧ P (r a) := by
  have key : ∀ s, Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) P s → ∀ a, i ≤ a → r a = s → ∃ b, i ≤ b ∧ P (r b) := by
    intro s h
    induction h with
    | done s h => exact fun a h1 e ↦ ⟨a, h1, e ▸ h⟩
    | step s mid hs _ ih =>
      intro a h1 e
      subst e
      exact ih _ (second_step hr (hf a h1) (hno a h1) (hs ((@Trace.base K r hr a).trans hbase))) (a + 1) (by omega) rfl
  exact key _ h i (Nat.le_refl _) rfl

/-- **An execution of the program with data at `B` is one of the second host**, if it has no answer in `no`. So a theorem on one execution can be used there, as one on all runs can. -/
theorem _root_.ProverX64V3Clmul.DispKit.Trace.second {u : Nat → MachineState} (hu : @Trace (K.mask (@AtBad K B)) u) (hno : ∀ j, (@Host.library K).entry (u j).pc → ¬ no (u j) (u (j + 1))) : @Trace (K.second B no why) u := fun j ↦ by
  by_cases he : (@Host.library K).entry (u j).pc
  · have next : ∀ R : MachineState → Prop, @Host.step (K.mask (@AtBad K B)) (u j) R → R (u (j + 1)) := fun R hR ↦ ((hu j).resolve_right fun h ↦ h.1 ⟨R, hR⟩).2 R hR
    exact .inl ⟨⟨fun _ ↦ True, .inl ⟨he, fun _ _ ↦ trivial⟩⟩, fun Q hQ ↦ (hQ.resolve_right fun h ↦ h.1 he).2 _ ⟨next (@Host.library K |>.ans (u j)) (.inl ⟨he, fun _ h ↦ h⟩), hno j he⟩⟩
  · have same : ∀ Q : MachineState → Prop, @Host.step (K.second B no why) (u j) Q ↔ @Host.step (K.mask (@AtBad K B)) (u j) Q := fun Q ↦
      ⟨fun h ↦ .inr (h.resolve_left fun h ↦ he h.1), fun h ↦ .inr (h.resolve_left fun h ↦ he h.1)⟩
    exact (hu j).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (same Q).2 h1⟩, fun Q hQ ↦ h2 Q ((same Q).1 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h⟩ ↦ h1 ⟨Q, (same Q).1 h⟩, h2⟩

/-- **The cause of a failure, in one execution.** `T`: at the program with data at `B`, and for each cause `why`, where the library gives an answer in `no` only if `why` holds, the function ends at `B`, in success or in a failure with `why`.
Then in the execution `r`, entered at the place `i`, the function ends at the first place `j` at `B`, in success, or in a failure, and the library gave an answer in `no` between `i` and `j`.

One use of `T` is enough for the cause: `why` is the conclusion itself. -/
theorem ends_with_cause {r : Nat → MachineState} (hr : @Trace K r) (hbase : (r 0).data.fsBase = K.tp) (hE : ∀ a, B a → ¬ (@Host.library K).entry a) {i : Nat} {Ok Fail : MachineState → Prop} (hok : ∀ st, Ok st → B st.pc) (hfail : ∀ st, Fail st → B st.pc)
    (T : ∀ why : Prop, Eventually (@NativeRustcX64.step1 (K.second B (fun s t ↦ no s t ∧ ¬ why) why) (@Host.exe (K.second B (fun s t ↦ no s t ∧ ¬ why) why))) (fun st ↦ Ok st ∨ Fail st ∧ why) (r i)) :
    ∃ j, i ≤ j ∧ (∀ a, i ≤ a → a < j → ¬ B (r a).pc) ∧ (Ok (r j) ∨ Fail (r j) ∧ @Gave K no r i j) := by
  classical
  have hex : ∃ j, i ≤ j ∧ B (r j).pc := by
    refine Classical.byContradiction fun hex ↦ ?_
    have hf : ∀ a, i ≤ a → ¬ B (r a).pc := fun a h h' ↦ hex ⟨a, h, h'⟩
    obtain ⟨a, h1, h2⟩ := second_meets_off hr hbase hf (fun _ _ _ h ↦ h.2 trivial) (T True)
    exact hf a h1 (h2.elim (hok _) fun h ↦ hfail _ h.1)
  obtain ⟨j, hij, hB, hmin⟩ : ∃ j, i ≤ j ∧ B (r j).pc ∧ ∀ a, i ≤ a → a < j → ¬ B (r a).pc := by
    obtain ⟨n, hn⟩ := hex
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hl : ∃ a, a < n ∧ i ≤ a ∧ B (r a).pc
      · obtain ⟨a, h1, h2⟩ := hl
        exact ih a h1 h2
      · exact ⟨n, hn.1, hn.2, fun a h1 h2 h3 ↦ hl ⟨a, h2, h1, h3⟩⟩
  obtain ⟨a, h1, h2, h3⟩ := second_meets hr hbase hE hij hB hmin (fun a h1 h2 he h ↦ h.2 ⟨a, h1, h2, he, h.1⟩) (T (@Gave K no r i j))
  obtain rfl : a = j := Nat.le_antisymm h2 (Nat.le_of_not_lt fun hl ↦ hmin a h1 hl (h3.elim (hok _) fun h ↦ hfail _ h.1))
  exact ⟨a, hij, hmin, h3⟩

/-- **A run of the program with data at `B` is one of the second host**, which has fewer answers. So a contract that holds there and does not name `Host.refuses` goes over as it stands. -/
theorem run_second {P : MachineState → Prop} {s : MachineState} (h : Eventually (@NativeRustcX64.step1 (K.mask (@AtBad K B)) (@Host.exe (K.mask (@AtBad K B)))) P s) :
    Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) P s := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih => exact .step _ mid (fun hb ↦ (h hb).imp_left fun h ↦ ⟨h.1, fun t ht ↦ h.2 t ht.1⟩) ih

/-- A contract on the answers with an end that is no return goes over, and the end has the cause `why`. `hno`: an answer that is such an end is in `no`, or `why` holds. -/
theorem answers_or_second {entry : Int64} {m : MachineData} {Ok Stop : MachineState → Prop} (he : (@Host.library K).entry entry) (h : m.fsBase = K.tp → ∀ t, (@Host.library K).ans ⟨m, entry⟩ t → Ok t ∨ Stop t) (hno : ∀ t, Stop t → ¬ no ⟨m, entry⟩ t → why) :
    Eventually (@NativeRustcX64.step1 (K.second B no why) (@Host.exe (K.second B no why))) (fun t ↦ Ok t ∨ Stop t ∧ why ∧ (@Host.library (K.second B no why)).ans ⟨m, entry⟩ t) ⟨m, entry⟩ :=
  .step _ (fun t ↦ Ok t ∨ Stop t ∧ why ∧ (@Host.library (K.second B no why)).ans ⟨m, entry⟩ t) (fun hb ↦ .inl ⟨he, fun t ht ↦ (h hb t ht.1).imp_right fun h ↦ ⟨h, hno t h ht.2, ht⟩⟩) fun _ h ↦ .done _ h

/-- **The contracts on the answers go over**: each answer of the second library is one of the first, and not in `no`. -/
theorem Answers.second {entry : Int64} {P : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop} (h : @Answers K entry P Q)
    (hQ : ∀ m t, P m → ¬ no ⟨m, entry⟩ t → t.pc = retOf m → rspOf t.data = rspOf m + 8#64 → Q m t.data → Q' m t.data) : @Answers (K.second B no why) entry P Q' := fun m hm hb t ht ↦
  have ⟨h1, h2, h3⟩ := h m hm hb t ht.1
  ⟨h1, h2, hQ m t hm ht.2 h1 h2 h3⟩

end

end

end NativeRustcX64

#guard_axioms NativeRustcX64.ends_with_cause
#guard_axioms ProverX64V3Clmul.DispKit.Trace.second
