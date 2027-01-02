module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.CallThen
import ProverX64V3Clmul.Runtime.TraceBack
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# One given execution at a host with a part of its code replaced by data

`Bad`: a set of addresses of code. At the masked host (`Host.mask`, `AtBad`) no step starts there.

- **`Trace.shut`**: an execution that is at no address of `Bad` is an execution of the masked host;
- **`Trace.frozen`**: an execution that stays for ever at its first place in `Bad` is one of the masked host. So a theorem on each execution of each host speaks of the first part of every execution of the first host;
- **`Trace.unshut`**, **`Trace.thaw`**: the way back. An execution of the masked host that is at no address of `Bad` is one of the first host; up to its first place in `Bad` it starts one;
- `CallOff Bad t st P`: what `CallThen` says of the call `st` on `t`, and while the call runs `t` is at no address of `Bad`. `Eventually.callOff`: a contract at the masked host gives it.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

/-- **At each place at which `t` is in `st`, a call: `t` comes to a later place with `P`, and before it is at no address of `Bad`; or no later place is a return of this call, and none has an address of `Bad`.** -/
def CallOff (Bad : Int64 → Prop) (t : Nat → MachineState) (st : MachineState) (P : MachineState → Prop) : Prop :=
  ∀ i, t i = st → (∃ j, i < j ∧ P (t j) ∧ ∀ l, i ≤ l → l < j → ¬ Bad (t l).pc) ∨ ∀ j, i ≤ j → ¬ Bad (t j).pc ∧ (i < j → ¬ BackFrom st.data (t j))

end

public section

theorem CallOff.callThen {Bad : Int64 → Prop} {t : Nat → MachineState} {st : MachineState} {P : MachineState → Prop} (h : CallOff Bad t st P) : CallThen t st P :=
  fun i hi ↦ (h i hi).imp (fun ⟨j, h1, h2, _⟩ ↦ ⟨j, h1, h2⟩) fun h j hj ↦ (h j (Nat.le_of_lt hj)).2 hj

variable [H : Host] {Bad : Int64 → Prop} {t : Nat → MachineState} {st s : MachineState} {P Q : MachineState → Prop}

/-- Where the code at an address is not in `Bad`, and all code there is masked, there is no code. -/
private theorem no_code {a : Int64} (h : ¬ Bad a) (hx : ExitAt (AtBad Bad) a) : ∀ k, k < Host.prog.length → Host.addrOf k = a → Host.layout.size k = 0 := fun k hl ha ↦
  Nat.eq_zero_of_not_pos fun hz ↦ h (by have h2 : Bad (Host.addrOf k) := hx k hl ha hz; rwa [ha] at h2)

/-- **Off `Bad` the two hosts have the same steps.** -/
theorem step_shut (h : ¬ Bad st.pc) : @Host.step (H.mask (AtBad Bad)) st Q ↔ Host.step st Q := by
  constructor
  · rintro (h1 | ⟨hl, hs⟩)
    · exact .inl h1
    refine .inr ⟨hl, ?_⟩
    rcases step_mask_raw hs with ⟨hx, hq, -⟩ | hs
    · exact (step_none (no_code h hx)).2 hq
    · exact hs.2
  · rintro (h1 | ⟨hl, hs⟩)
    · exact .inl h1
    refine .inr ⟨hl, ?_⟩
    by_cases hx : ExitAt (AtBad Bad) st.pc
    · have h0 := no_code h hx
      exact (@step_none (H.mask (AtBad Bad)) st.pc (fun k hl ha ↦ by
        rw [show (H.mask (AtBad Bad)).layout.size k = _ from mask_size k]
        exact h0 k (Nat.lt_of_lt_of_eq hl maskProg_length) ((mask_addrOf k).symm.trans ha)) st.data Q).2 ((step_none h0).1 hs)
    · exact mask_step1 ⟨hx, hs⟩

/-- **An execution that is at no address of `Bad` is one of the masked host.** -/
theorem Trace.shut (ht : Trace t) (h : ∀ n, ¬ Bad (t n).pc) : @Trace (H.mask (AtBad Bad)) t := fun n ↦
  (ht n).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (step_shut (h n)).2 h1⟩, fun Q hQ ↦ h2 Q ((step_shut (h n)).1 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (step_shut (h n)).1 h3⟩, h2⟩

/-- **An execution that stays at its first place at masked code is one of the masked host.** -/
theorem Trace.frozen (ht : Trace t) {n : Nat} (hs : ∀ Q, ¬ @Host.step (H.mask (AtBad Bad)) (t n) Q) (h : ∀ j < n, ¬ Bad (t j).pc) : @Trace (H.mask (AtBad Bad)) fun j ↦ t (min j n) := fun j ↦ by
  dsimp only
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj]
    exact (ht j).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (step_shut (h j hj)).2 h1⟩, fun Q hQ ↦ h2 Q ((step_shut (h j hj)).1 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (step_shut (h j hj)).1 h3⟩, h2⟩
  · rw [Nat.min_eq_right hj, Nat.min_eq_right (Nat.le_succ_of_le hj)]
    exact .inr ⟨fun ⟨Q, h⟩ ↦ hs Q h, rfl⟩

/-- **An execution of the masked host that is at no address of `Bad`** is one of the first host. -/
theorem Trace.unshut (ht : @Trace (H.mask (AtBad Bad)) t) (h : ∀ n, ¬ Bad (t n).pc) : Trace t := fun n ↦
  (ht n).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (step_shut (h n)).1 h1⟩, fun Q hQ ↦ h2 Q ((step_shut (h n)).2 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (step_shut (h n)).2 h3⟩, h2⟩

/-- **An execution of the masked host, up to its first place in `Bad`**, starts one of the first host. -/
theorem Trace.thaw (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (ht : @Trace (H.mask (AtBad Bad)) t) {n : Nat} (h : ∀ j < n, ¬ Bad (t j).pc) : ∃ u, Trace u ∧ ∀ j ≤ n, u j = t j := by
  obtain ⟨v, hv, h0⟩ := trace_exists hlv (t n)
  refine ⟨fun j ↦ if j ≤ n then t j else v (j - n), fun j ↦ ?_, fun j hj ↦ ite_eq_left hj⟩
  dsimp only
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [ite_eq_left (Nat.le_of_lt hj), ite_eq_left (show j + 1 ≤ n from hj)]
    exact (ht j).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (step_shut (h j hj)).1 h1⟩, fun Q hQ ↦ h2 Q ((step_shut (h j hj)).2 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (step_shut (h j hj)).2 h3⟩, h2⟩
  · have e : ∀ i, n ≤ i → (if i ≤ n then t i else v (i - n)) = v (i - n) := fun i hi ↦ by
      by_cases hl : i ≤ n
      · obtain rfl : i = n := Nat.le_antisymm hl hi
        rw [ite_eq_left hl, Nat.sub_self, h0]
      · rw [ite_eq_right hl]
    rw [e j hj, e (j + 1) (Nat.le_succ_of_le hj), show j + 1 - n = j - n + 1 by omega]
    exact hv _

/-- An execution stays where no step starts. -/
theorem Trace.stays_from (ht : Trace t) {n : Nat} (hs : ∀ Q, ¬ Host.step (t n) Q) : ∀ j, n ≤ j → t j = t n := fun j hj ↦ by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact ((ht j).resolve_left fun h ↦ h.1.elim fun Q h ↦ hs Q (ih ▸ h)).2.trans ih

/-- **A contract by which the call returns, at the masked host**, gives `CallOff` on each execution of the first host, where no address of `Bad` is an entry of the library. -/
theorem _root_.NativeRustcX64.Eventually.callOff (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hb : st.data.fsBase = Host.tp) (h : Eventually (@NativeRustcX64.step1 (H.mask (AtBad Bad)) (@Host.exe (H.mask (AtBad Bad)))) P st) (ht : Trace t) (hP : ∀ r, P r → BackFrom st.data r) : CallOff Bad t st P := fun i hi ↦ by
  have key : ∀ {s : MachineState}, Eventually (fun st next ↦ ¬ Bad st.pc ∧ Host.step st next) P s → ∀ {i : Nat}, t i = s → ∃ j, i ≤ j ∧ P (t j) ∧ ∀ l, i ≤ l → l < j → ¬ Bad (t l).pc := fun h ↦ by
    induction h with
    | done s h => exact fun {i} hi ↦ ⟨i, Nat.le_refl _, hi ▸ h, fun j h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
    | step s mid hs _ ih =>
      intro i hi
      subst hi
      obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs.2⟩
      obtain ⟨n, h1, h2, h3⟩ := ih _ (h mid hs.2) rfl
      refine ⟨n, Nat.le_of_succ_le h1, h2, fun j h4 h5 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h4 with rfl | h4
      · exact hs.1
      · exact h3 j h4 h5
  obtain ⟨j, h1, h2, h3⟩ := key (eventually_shut hL hb h) hi
  refine .inl ⟨j, Nat.lt_of_le_of_ne h1 fun h ↦ ?_, h2, h3⟩
  have h4 := (hP _ h2).2
  rw [← h, hi] at h4
  bv_omega

omit H in
/-- An execution that stays at a place in `Bad` from `n` on returns from each call that `CallOff` speaks of. -/
theorem CallOff.frozen (h : CallOff Bad t st P) {n : Nat} (hn : Bad (t n).pc) : ∀ i, t (min i n) = st → ∃ j, i < j ∧ P (t (min j n)) := fun i hi ↦ by
  have hle : min i n ≤ n := Nat.min_le_right i n
  rcases h _ hi with ⟨j, h1, h2, h3⟩ | h
  · have hj : j ≤ n := Nat.le_of_not_lt fun hlt ↦ h3 n hle hlt hn
    have hin : i < n := by omega
    rw [Nat.min_eq_left (Nat.le_of_lt hin)] at h1
    exact ⟨j, h1, by rwa [Nat.min_eq_left hj]⟩
  · exact absurd hn (h n hle).1

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.Trace.shut
#guard_axioms ProverX64V3Clmul.DispKit.Trace.frozen
#guard_axioms ProverX64V3Clmul.DispKit.Trace.unshut
#guard_axioms ProverX64V3Clmul.DispKit.Trace.thaw
#guard_axioms ProverX64V3Clmul.DispKit.CallOff.frozen
#guard_axioms NativeRustcX64.Eventually.callOff
