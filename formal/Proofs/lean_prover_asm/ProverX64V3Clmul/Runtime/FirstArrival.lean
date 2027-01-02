module

public import ProverX64V3Clmul.Runtime.TraceOff
public import ProverX64V3Clmul.Runtime.Way
import ProverAsm.Heavy

/-!
# The first arrival at an address (x86-64)

`Eventually (step1 Host.exe) G s` says that each run from `s` comes to a state with `G`. It says nothing of the states before. So a run that is at the return address with a wrong result, and that stops later in the caller's code, meets "a right return, or a stop".

`Bad`: a set of addresses, such as the return address of a call. Two forms say that no state before the end is at an address of `Bad`:

- **`FirstAt Bad G s`**, for all runs: each run comes to a state with `G`, and steps from no address of `Bad` before it. It composes (`FirstAt.bind`) and gives the plain text (`FirstAt.run`);
- **`haltAt Bad t`**, for one execution `t`: `t` up to its first place in `Bad`, where it stays.

**They come from the plain text, without a new proof, if that holds for each host.** Take it at the host with data in place of the code at `Bad` (`Host.mask`, `AtBad`). A run that comes there can step no more, so what is not true at its first place in `Bad` is never true.

- **`firstAt_iff`**: `FirstAt Bad G s` is the plain text at that host, in both directions. So nothing less than the premises of the theorem at that host is enough, and nothing more is needed;
- **`firstAt_of_hosts`**: so a theorem for each host gives `FirstAt`, from its premises at that host;
- **`Trace.haltAt`**: an execution that stays at its first place in `Bad` is one of that host. So a theorem on each execution of each host speaks of each execution of the first host up to this place. `haltAt_places`, `Halted`, `haltAt_eq`: what this says of the execution itself. A claim on the whole future comes back only up to this place (`Halted.after`);
- **`first_return`**: for the return address of a call: before the place with the right return or the stop, the execution is not at the return address. `right_return`: so the first place at the return address is a right return, or the run has stopped before.

Only the outermost theorem is taken so. The theorems inside it may speak of any arrival: a wrong one inside the call does no harm, as the whole run still has to come to the end that the outermost theorem names, before it leaves.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

@[expose] public section

/-- **Each run from `s` comes to a state with `G`, and no state before it is at an address of `Bad`.** -/
abbrev FirstAt [Host] (Bad : Int64 → Prop) (G : MachineState → Prop) (s : MachineState) : Prop := Eventually (stepOn fun a ↦ ¬ Bad a) G s

open Classical in
/-- **The execution `t` up to its first place at an address of `Bad`**, where it stays. -/
noncomputable def haltAt (Bad : Int64 → Prop) (t : Nat → MachineState) (j : Nat) : MachineState := if h : ∃ n, Bad (t n).pc then t (min j (Nat.find h)) else t j

/-- **Place `p` of `u` is place `φ p` of the execution `t`**, which stands still in `u` from its first place in `Bad` on: `p` itself, or this first place if that is earlier. -/
structure Halted (Bad : Int64 → Prop) (t u : Nat → MachineState) (φ : Nat → Nat) : Prop where
  at_ : ∀ p, u p = t (φ p)
  off : ∀ p, ∀ l < φ p, ¬ Bad (t l).pc
  place : (∃ n, Bad (t n).pc ∧ ∀ p, φ p = min p n) ∨ ∀ p, φ p = p

end

public section

section
variable {Bad : Int64 → Prop} {t : Nat → MachineState} {i j n : Nat}

/-- **The first place in `Bad`**, if there is one. -/
theorem first_place (h : ∃ n, Bad (t n).pc) : ∃ n, Bad (t n).pc ∧ ∀ j < n, ¬ Bad (t j).pc := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ ↦ Nat.find_min h⟩

theorem haltAt_none (h : ∀ n, ¬ Bad (t n).pc) : haltAt Bad t = t := by
  funext j
  exact dite_eq_right fun ⟨n, hn⟩ ↦ h n hn

theorem haltAt_first (hn : Bad (t n).pc) (h : ∀ j < n, ¬ Bad (t j).pc) : haltAt Bad t = fun j ↦ t (min j n) := by
  classical
  funext j
  have he : ∃ n, Bad (t n).pc := ⟨n, hn⟩
  have e : Nat.find he = n := (Nat.find_eq_iff he).2 ⟨hn, h⟩
  unfold haltAt
  rw [dite_eq_left he]
  exact congrArg (fun k ↦ t (min j k)) (by convert e)

/-- **Up to the first place in `Bad`** it is the execution itself. -/
theorem haltAt_eq (h : ∀ i < j, ¬ Bad (t i).pc) : haltAt Bad t j = t j := by
  by_cases he : ∃ n, Bad (t n).pc
  · obtain ⟨n, hn, hf⟩ := first_place he
    rw [haltAt_first hn hf]
    exact congrArg t (Nat.min_eq_left (Nat.le_of_not_lt fun hlt ↦ h n hlt hn))
  · rw [haltAt_none fun n hn ↦ he ⟨n, hn⟩]

theorem haltAt_zero : haltAt Bad t 0 = t 0 := haltAt_eq fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- **The places of `haltAt`.** -/
theorem haltAt_places (Bad : Int64 → Prop) (t : Nat → MachineState) : ∃ φ : Nat → Nat, Halted Bad t (haltAt Bad t) φ := by
  by_cases he : ∃ n, Bad (t n).pc
  · obtain ⟨n, hn, hf⟩ := first_place he
    rw [haltAt_first hn hf]
    exact ⟨fun p ↦ min p n, fun _ ↦ rfl, fun _ l hl ↦ hf l (Nat.lt_of_lt_of_le hl (Nat.min_le_right _ _)), .inl ⟨n, hn, fun _ ↦ rfl⟩⟩
  · rw [haltAt_none fun n hn ↦ he ⟨n, hn⟩]
    exact ⟨id, fun _ ↦ rfl, fun _ l _ hl ↦ he ⟨l, hl⟩, .inr fun _ ↦ rfl⟩

section
variable {u : Nat → MachineState} {φ : Nat → Nat}

theorem Halted.congr {Bad' : Int64 → Prop} (h : Halted Bad t u φ) (hb : ∀ a, Bad a ↔ Bad' a) : Halted Bad' t u φ :=
  ⟨h.at_, fun p l hl hx ↦ h.off p l hl ((hb _).2 hx), h.place.imp_left fun ⟨n, h1, h2⟩ ↦ ⟨n, (hb _).1 h1, h2⟩⟩

theorem Halted.mono (h : Halted Bad t u φ) (hij : i ≤ j) : φ i ≤ φ j := by
  rcases h.place with ⟨n, -, e⟩ | e <;> rw [e, e] <;> omega

theorem Halted.le (h : Halted Bad t u φ) (p : Nat) : φ p ≤ p := h.place.elim (fun ⟨_, _, e⟩ ↦ e p ▸ Nat.min_le_left _ _) fun e ↦ (e p).le

theorem Halted.zero (h : Halted Bad t u φ) : φ 0 = 0 := Nat.le_zero.1 (h.le 0)

/-- Up to one of its places the two are one. -/
theorem Halted.own (h : Halted Bad t u φ) (hj : j ≤ φ i) : φ j = j := by
  rcases h.place with ⟨n, -, e⟩ | e
  · rw [e] at hj ⊢
    omega
  · exact e j

/-- So are they up to a place with none in `Bad` before. -/
theorem Halted.own_off (h : Halted Bad t u φ) (hj : ∀ l < j, ¬ Bad (t l).pc) : φ j = j := by
  rcases h.place with ⟨n, hn, e⟩ | e
  · rw [e]
    exact Nat.min_eq_left (Nat.le_of_not_lt fun hlt ↦ hj n hlt hn)
  · exact e j

theorem Halted.before (h : Halted Bad t u φ) (hij : φ i < j) (hj : φ j = j) : i < j := Nat.lt_of_not_le fun hle ↦ by
  have := h.mono hle
  omega

/-- **A call and its return** are at two places. -/
theorem Halted.lt (h : Halted Bad t u φ) (hij : i < j) (hb : BackFrom (u i).data (u j)) : φ i < φ j := by
  refine Nat.lt_of_le_of_ne (h.mono (Nat.le_of_lt hij)) fun he ↦ ?_
  have h2 := hb.2
  rw [h.at_ i, h.at_ j, he] at h2
  bv_omega

/-- A place that is not in `Bad` is the same place of `t`. -/
theorem Halted.fix (h : Halted Bad t u φ) (hj : ¬ Bad (u j).pc) : φ j = j := by
  rcases h.place with ⟨n, hn, e⟩ | e
  · rw [e]
    refine Nat.min_eq_left (Nat.le_of_not_lt fun hlt ↦ hj ?_)
    rw [h.at_, e, Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact hn
  · exact e j

/-- So each later place of `u` is a later one of `t`. -/
theorem Halted.strict (h : Halted Bad t u φ) (hij : i < j) (hi : ¬ Bad (u i).pc) : φ i < φ j := by
  have hi' := h.fix hi
  rcases h.place with ⟨n, hn, e⟩ | e
  · refine Nat.lt_of_le_of_ne (h.mono (Nat.le_of_lt hij)) fun he ↦ hi ?_
    rw [h.at_, he]
    rw [e] at hi' he ⊢
    rw [e] at he
    have : min j n = n := by omega
    rw [this]
    exact hn
  · rw [e, e]
    exact hij

/-- **What holds of each place between `i` and `j`.** -/
theorem Halted.between (h : Halted Bad t u φ) {Q : MachineState → Prop} (hQ : ∀ b, i < b → b ≤ j → Q (u b)) : ∀ b, φ i < b → b ≤ φ j → Q (t b) := fun b h1 h2 ↦ by
  have e := h.own h2
  have := hQ b (h.before h1 e) (Nat.le_trans h2 (h.le j))
  rwa [h.at_, e] at this

/-- **What holds of each place after `i`, up to the first one in `Bad`.** More is not to be had: "for ever" on the execution that stands still says nothing of `t` after this place. -/
theorem Halted.after (h : Halted Bad t u φ) {Q : MachineState → Prop} (hQ : ∀ b, i < b → (∀ l < b, ¬ Bad (u l).pc) → Q (u b)) : ∀ b, φ i < b → (∀ l < b, ¬ Bad (t l).pc) → Q (t b) := fun b h1 h2 ↦ by
  have e := h.own_off h2
  have := hQ b (h.before h1 e) fun l hl ↦ by
    rw [h.at_, h.own_off fun l' hl' ↦ h2 l' (Nat.lt_trans hl' hl)]
    exact h2 l hl
  rwa [h.at_, e] at this

/-- **If it is never in `Bad`, it is the execution itself.** -/
theorem Halted.whole (h : Halted Bad t u φ) (hn : ∀ n, ¬ Bad (u n).pc) : u = t := by
  rcases h.place with ⟨n, hn', e⟩ | e
  · refine absurd hn' ?_
    have := hn n
    rwa [h.at_, e, Nat.min_self] at this
  · exact funext fun p ↦ by rw [h.at_, e]

end

/-- **A call on the execution that passes no address of `Bad` before it returns** (`CallOff`) comes back on the execution that stops there, or does not return there. -/
theorem CallOff.haltAt {st : MachineState} {P : MachineState → Prop} (h : CallOff Bad t st P) : CallThen (haltAt Bad t) st P := by
  by_cases he : ∃ n, Bad (t n).pc
  · obtain ⟨n, hn, hf⟩ := first_place he
    rw [haltAt_first hn hf]
    exact fun i hi ↦ .inl (h.frozen hn i hi)
  · rw [haltAt_none fun n hn ↦ he ⟨n, hn⟩]
    exact h.callThen

end

section
variable [H : Host] {Bad : Int64 → Prop} {G G' : MachineState → Prop} {t : Nat → MachineState} {s : MachineState} {m : MachineData}

/-! ## All runs -/

/-- **The first arrival is the plain text at the host with data at `Bad`**, in the host's thread (`hb`), where no address of `Bad` is an entry of the library (`hL`). -/
theorem firstAt_iff (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hb : s.data.fsBase = Host.tp) :
    FirstAt Bad G s ↔ Eventually (@step1 (H.mask (AtBad Bad)) (@Host.exe (H.mask (AtBad Bad)))) G s := by
  refine ⟨fun h ↦ ?_, eventually_shut hL hb⟩
  clear hb
  induction h with
  | done s h => exact .done _ h
  | step s mid hs _ ih => exact .step _ mid (fun _ ↦ (step_shut hs.1).2 hs.2) ih

/-- A run before the first arrival keeps the FS base. -/
theorem FirstAt.keepsBase (h : FirstAt Bad G s) : FirstAt Bad (fun r ↦ G r ∧ r.data.fsBase = s.data.fsBase) s := by
  induction h with
  | done s h => exact .done _ ⟨h, rfl⟩
  | step s mid hs _ ih => exact .step _ _ ⟨hs.1, stepOn_fs hs.2⟩ fun r hr ↦ eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.1, h.2.trans hr.2⟩) (ih r hr.1)

/-- **A theorem for each host gives the first arrival**, from its premises `P` at the host with data at `Bad`. -/
theorem firstAt_of_hosts (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hb : s.data.fsBase = Host.tp) {P : Host → Prop} (h : ∀ [H : Host], P H → Eventually (step1 Host.exe) G s) (hP : P (H.mask (AtBad Bad))) : FirstAt Bad G s :=
  (firstAt_iff hL hb).2 (@h (H.mask (AtBad Bad)) hP)

/-- It gives the plain text. -/
theorem FirstAt.run (h : FirstAt Bad G s) : Eventually (step1 Host.exe) G s := h.of_imp fun _ _ h _ ↦ h.2

/-- **One after the other.** -/
theorem FirstAt.bind (h : FirstAt Bad G s) (k : ∀ s', G s' → FirstAt Bad G' s') : FirstAt Bad G' s := eventually_trans _ _ _ _ h k

theorem FirstAt.mono (h : FirstAt Bad G s) (k : ∀ s', G s' → G' s') : FirstAt Bad G' s := h.bind fun s' hs ↦ .done _ (k s' hs)

/-- With fewer addresses. -/
theorem FirstAt.sub {Bad' : Int64 → Prop} (h : FirstAt Bad G s) (hb : ∀ a, Bad' a → Bad a) : FirstAt Bad' G s := h.of_imp fun _ _ h ↦ ⟨fun ha ↦ h.1 (hb _ ha), h.2⟩

/-! ## One execution -/

/-- **An execution that stays at its first place in `Bad`** is one of the host with data there. -/
theorem Trace.haltAt (hL : ∀ a, Bad a → ¬ Host.library.entry a) (ht : Trace t) : @Trace (H.mask (AtBad Bad)) (haltAt Bad t) := by
  by_cases he : ∃ n, Bad (t n).pc
  swap
  · have hn : ∀ n, ¬ Bad (t n).pc := fun n hn ↦ he ⟨n, hn⟩
    rw [haltAt_none hn]
    exact ht.shut hn
  obtain ⟨n, hn, hf⟩ := first_place he
  rw [haltAt_first hn hf]
  by_cases hc : ∃ k, k < Host.prog.length ∧ Host.addrOf k = (t n).pc ∧ 0 < Host.layout.size k
  · obtain ⟨k, hl, e, hz⟩ := hc
    exact ht.frozen (fun Q h ↦ mask_stuck (M := AtBad Bad) hl hz (show Bad (Host.addrOf k) from e ▸ hn) (m := (t n).data) (Q := Q) (by rw [e]; exact (h.resolve_left fun h ↦ hL _ hn h.1).2)) hf
  -- without code at this address the state stays by itself
  have hs : ∀ Q : MachineState → Prop, @Host.step (H.mask (AtBad Bad)) (t n) Q ↔ Q (t n) := fun Q ↦ (or_iff_right fun h ↦ hL _ hn h.1).trans <| (and_iff_right (hL _ hn)).trans <| @step_none (H.mask (AtBad Bad)) (t n).pc (fun k hl ha ↦ by
    rw [show (H.mask (AtBad Bad)).layout.size k = _ from mask_size k]
    exact Nat.eq_zero_of_not_pos fun hz ↦ hc ⟨k, Nat.lt_of_lt_of_eq hl maskProg_length, (mask_addrOf k).symm.trans ha, hz⟩) (t n).data Q
  intro j
  dsimp only
  rcases Nat.lt_or_ge j n with hj | hj
  · rw [Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj]
    exact (ht j).imp (fun ⟨⟨Q, h1⟩, h2⟩ ↦ ⟨⟨Q, (step_shut (hf j hj)).2 h1⟩, fun Q hQ ↦ h2 Q ((step_shut (hf j hj)).1 hQ)⟩) fun ⟨h1, h2⟩ ↦ ⟨fun ⟨Q, h3⟩ ↦ h1 ⟨Q, (step_shut (hf j hj)).1 h3⟩, h2⟩
  · rw [Nat.min_eq_right hj, Nat.min_eq_right (Nat.le_succ_of_le hj)]
    exact .inl ⟨⟨fun _ ↦ True, (hs _).2 trivial⟩, fun Q hQ ↦ (hs Q).1 hQ⟩

/-- **An execution of the host with data at `Bad`** is one of the first host, or it starts one up to its first place in `Bad`, and stays there. -/
theorem Trace.of_exit (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) (ht : @Trace (H.mask (AtBad Bad)) t) : ((∀ n, ¬ Bad (t n).pc) ∧ Trace t) ∨ ∃ n u, Bad (t n).pc ∧ (∀ j < n, ¬ Bad (t j).pc) ∧ Trace u ∧ (∀ j ≤ n, u j = t j) ∧ ∀ j, n ≤ j → t j = t n := by
  by_cases he : ∃ n, Bad (t n).pc
  swap
  · exact .inl ⟨fun n h ↦ he ⟨n, h⟩, Trace.unshut ht fun n h ↦ he ⟨n, h⟩⟩
  obtain ⟨n, hn, hf⟩ := first_place he
  obtain ⟨u, hu, e⟩ := Trace.thaw hlv ht hf
  refine .inr ⟨n, u, hn, hf, hu, e, fun j hj ↦ ?_⟩
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rcases ht j with ⟨⟨Q, hQ⟩, h⟩ | h
    · rw [ih] at hQ h
      have hl : ¬ Host.library.entry (t n).pc := hL _ hn
      rcases step_mask_raw (hQ.resolve_left fun h ↦ hl h.1).2 with ⟨-, -, hs⟩ | hs
      · exact h (· = t n) (.inr ⟨hl, hs _ rfl⟩)
      · exact absurd (show ExitAt (AtBad Bad) (t n).pc from fun k _ ha _ ↦ by unfold AtBad; rw [ha]; exact hn) hs.1
    · exact h.2.trans ih

/-- **An execution comes to `G`, at no address of `Bad` before.** -/
theorem FirstAt.place (h : FirstAt Bad G s) (ht : Trace t) (h0 : t 0 = s) : ∃ j, G (t j) ∧ ∀ i < j, ¬ Bad (t i).pc :=
  let ⟨j, _, h1, h2⟩ := along_on h ht h0; ⟨j, h1, fun i hi ↦ h2 i (Nat.zero_le _) hi⟩

/-- So where it is in `Bad`, it has `G` there or before. -/
theorem FirstAt.place_le (h : FirstAt Bad G s) (ht : Trace t) (h0 : t 0 = s) {n : Nat} (hn : Bad (t n).pc) : ∃ j ≤ n, G (t j) :=
  let ⟨j, h1, h2⟩ := h.place ht h0; ⟨j, Nat.le_of_not_lt fun hlt ↦ h2 n hlt hn, h1⟩

/-! ## The return of a call -/

variable {P Stop : MachineState → Prop}

/-- **The end of a call, before which nothing is at the return address**: from "it returns with `P`, or it stops" at the host with data at the return address. -/
theorem first_return (hL : ¬ Host.library.entry (retOf m)) (hb : s.data.fsBase = Host.tp)
    (h : Eventually (@step1 (H.mask (AtBad (· = retOf m))) (@Host.exe (H.mask (AtBad (· = retOf m))))) (fun st ↦ (BackFrom m st ∧ P st) ∨ Stop st) s) (ht : Trace t) (h0 : t 0 = s) :
    ∃ j, (∀ i < j, (t i).pc ≠ retOf m) ∧ ((BackFrom m (t j) ∧ P (t j)) ∨ Stop (t j)) :=
  let ⟨j, h1, h2⟩ := ((firstAt_iff (fun _ e ↦ e ▸ hL) hb).2 h).place ht h0; ⟨j, h2, h1⟩

/-- **The first place at the return address is a right return, or the call stopped before it came there.** `hS`: no stop is at the return address. -/
theorem right_return (hL : ¬ Host.library.entry (retOf m)) (hb : s.data.fsBase = Host.tp)
    (h : Eventually (@step1 (H.mask (AtBad (· = retOf m))) (@Host.exe (H.mask (AtBad (· = retOf m))))) (fun st ↦ (BackFrom m st ∧ P st) ∨ Stop st) s) (hS : ∀ st, Stop st → st.pc ≠ retOf m) (ht : Trace t) (h0 : t 0 = s)
    {n : Nat} (hn : (t n).pc = retOf m) (hf : ∀ i < n, (t i).pc ≠ retOf m) : (BackFrom m (t n) ∧ P (t n)) ∨ ∃ j < n, Stop (t j) := by
  obtain ⟨j, hj, h1⟩ := ((firstAt_iff (fun _ e ↦ e ▸ hL) hb).2 h).place_le ht h0 (n := n) hn
  rcases h1 with h1 | h1
  · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact .inl h1
    · exact absurd h1.1.1 (hf j hlt)
  · exact .inr ⟨j, Nat.lt_of_le_of_ne hj fun e ↦ hS _ h1 (e ▸ hn), h1⟩

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.firstAt_iff
#guard_axioms ProverX64V3Clmul.DispKit.firstAt_of_hosts
#guard_axioms ProverX64V3Clmul.DispKit.Trace.haltAt
#guard_axioms ProverX64V3Clmul.DispKit.haltAt_places
#guard_axioms ProverX64V3Clmul.DispKit.Halted.after
#guard_axioms ProverX64V3Clmul.DispKit.CallOff.haltAt
#guard_axioms ProverX64V3Clmul.DispKit.first_return
#guard_axioms ProverX64V3Clmul.DispKit.right_return
