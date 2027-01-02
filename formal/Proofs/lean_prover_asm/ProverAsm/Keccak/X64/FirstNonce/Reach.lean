module

public import ProverAsm.Keccak.X64.FirstNonce
import ProverAsm.Heavy

/-!
# `first_nonce` from its entry to the rounds' end

C2.02 starts at the cut `post`, after the 23 rounds of the first batch, with the facts `fact m0 23`. Here the machine
reaches that cut from `first_nonce`'s entry, by the walks that `firstNonce_correct` chains:

- `frame_step_batch`: from the prologue's end on a range that is not empty to the first batch (`frame_step_cases`);
- `round_next`: from the cut of round `j < 23` of the batch to that of round `j + 1` (`batch_step`, `head_step`, `mid_step`,
  `mid10_step`);
- **`post_of_entry`**: from the entry, with `FirstNoncePre` and a range that is not empty, to `post` with `fact m0 23`.
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement
open ProverAsm.Statement.Keccak ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesFirstNonce

public section

section
variable [Host] {k : Nat} {m0 : MachineData}

/-- **From the prologue's end, on a range that is not empty**: the first batch, from the range's start
(`frame_step_cases`, `FirstNonce/Prologue.lean`). -/
theorem frame_step_batch {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → Eventually tr P s)
    (hp : Placed code k) (hpre : FirstNoncePre m0) (hlt : startOf m0 < stopOf m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 Out0 H0 frameC (FrameF m0) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (batch (posOf m0)) (fact m0 0) g' st') st :=
  (frame_step_cases hlift hp hpre hA).monoR fun _ h => h.resolve_left fun h => h.1 hlt

/-- **From the cut of round `j` of a batch to that of round `j + 1`**, for `j < 23`. -/
theorem round_next {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → Eventually tr P s)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack) {j : Nat} (hj : j < 23) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 24 Out0 H0 (node (posOf m0) j) (fact m0 j) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (node (posOf m0) (j + 1)) (fact m0 (j + 1)) g' st') st := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [node_batch] at hA
    refine (batch_step hlift rfl hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
    have e : node (posOf m0) (0 + 1) = head 0 := node_head _ 0 (by omega)
    rw [e]
    exact h
  obtain ⟨q, rfl | rfl⟩ : ∃ q, j = 2 * q + 1 ∨ j = 2 * q + 2 := ⟨(j - 1) / 2, by omega⟩
  · rw [node_head _ q (by omega)] at hA
    refine (head_step hlift (by omega) hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
    rw [show 2 * q + 1 + 1 = 2 * q + 2 by omega, node_mid _ q (by omega)]
    exact h
  · rw [node_mid _ q (by omega)] at hA
    by_cases hq : q < 10
    · refine (mid_step hlift hq hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', ?_⟩
      rw [show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by omega, node_head _ (q + 1) (by omega)]
      exact h
    · obtain rfl : q = 10 := by omega
      exact (mid10_step hlift hp hst hA).monoR fun _ ⟨g', h, _⟩ => ⟨g', h⟩

/-- From the cut of round `j` of a batch to the rounds' end, `post`, with `fact m0 23`. -/
theorem rounds_to_post {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → Eventually tr P s)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack) :
    ∀ (n j : Nat), j + n = 23 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 24 Out0 H0 (node (posOf m0) j) (fact m0 j) g st →
      Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 post (fact m0 23) g' st') st
  | 0, j, h, g, _, hA => by
    obtain rfl : j = 23 := by omega
    exact .done _ ⟨g, hA⟩
  | n + 1, j, h, _, _, hA =>
    (round_next hlift hp hst (by omega) hA).bindR fun _ ⟨_, h'⟩ => rounds_to_post hlift hp hst n (j + 1) (by omega) h'

/-- **From `first_nonce`'s entry to the rounds' end**: with `FirstNoncePre` and a range that is not empty, the machine
reaches `post`, after the 23 rounds of the first batch, with `fact m0 23`. -/
theorem post_of_entry {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → Eventually tr P s)
    (hp : Placed code k) (hpre : FirstNoncePre m0) (hlt : startOf m0 < stopOf m0) :
    Eventually tr (fun st => ∃ g, At2 k m0 24 Out0 H0 post (fact m0 23) g st) ⟨m0, Host.addrOf k⟩ :=
  (entry_step hlift hp hpre).bindR fun _ ⟨_, hA⟩ => (frame_step_batch hlift hp hpre hlt hA).bindR fun _ ⟨_, hB⟩ =>
    rounds_to_post hlift hp hpre.2.1 23 0 rfl (by rw [node_batch]; exact hB)

end

end

end ProverAsm.Keccak.X64.FirstNonce

#guard_axioms ProverAsm.Keccak.X64.FirstNonce.frame_step_batch
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.round_next
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.rounds_to_post
#guard_axioms ProverAsm.Keccak.X64.FirstNonce.post_of_entry
