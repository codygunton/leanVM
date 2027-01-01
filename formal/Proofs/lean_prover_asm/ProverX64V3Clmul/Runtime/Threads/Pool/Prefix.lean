import ProverX64V3Clmul.Runtime.Threads.Lift

/-!
# A confined run up to a moment: the safety form of `run_lift` (threads, step 2)

`run_lift` (`Lift.lean`) is liveness: it asks the rely of every later moment and gives the run's end. The pool's
invariant is proved by induction over time, and at moment `M` it knows the rely only before `M`, since the rely of a
worker in `drain` comes from the invariant itself. Here is what the rely up to `M` gives, without fairness: thread
`i`'s steps before `M` are steps of its confined run, and keep `F`.

- `KeepOn`: every move but thread `i`'s own steps keeps `R` on its view, from `a` up to `b`, while its steps since
  `n₀` have kept `F` (`run_lift`'s `hkeep`, cut to a window);
- `prefix_step`: thread `i` standing at a step within `R` at `n` still stands there at `n + e`, or has taken the step
  before, its state then an end of the step within `R`;
- `prefix_run`: thread `i` standing where a run within `R` starts at `n` has, by `M`, reached the run's end at some
  moment, or stands at `M` where the rest of the run starts; its steps up to there kept `F`.
-/

namespace ProverAsm.Threads.Lift

open NativeRustcX64 ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **The rely from `a` up to `b`**: every move but thread `i`'s own steps keeps `R` on its view, while its steps
since `n₀` have kept `F`. -/
def KeepOn (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop)
    (n₀ a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → ¬ IS r i k → Quiet r i F n₀ k →
    R ((r.s k).view (arch lib Call Spawn) i) ((r.s (k + 1)).view (arch lib Call Spawn) i)

theorem KeepOn.mono {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {n₀ a b a' b' : Nat}
    (h : KeepOn r i F R n₀ a b) (ha : a ≤ a') (hb : b' ≤ b) : KeepOn r i F R n₀ a' b' :=
  fun k h1 h2 ↦ h k (by omega) (by omega)

variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (i : Nat) {tb : BitVec 64} {F : BitVec 64 → Prop}
  (htr : ∀ a b c, R a b → R b c → R a c) (n₀ : Nat) (hg : ∀ k, n₀ ≤ k → Lg (r.s k).lib)

include hsys hsp htr hg in
/-- **A step within `R`, up to a moment**: thread `i`, standing at the step at `n`, with the rely from `n` up to
`n + e`, still stands there at `n + e`, or took the step at some `m` before, its state after it an end of the step
within `R`, its view that end's memory, its steps having kept `F`. -/
theorem prefix_step {s : MachineState} {mid : MachineState → Prop} (hs : StepAt lib Call Spawn tb F R Lg s mid) :
    ∀ e n t, n₀ ≤ n → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ n (n + e) →
      ((r.s (n + e)).thr i = some t ∧ At R t ((r.s (n + e)).view (arch lib Call Spawn) i) s ∧
          Quiet r i F n₀ (n + e)) ∨
        ∃ m, n ≤ m ∧ m < n + e ∧ Quiet r i F n₀ (m + 1) ∧ ∃ l m₁, (r.s (m + 1)).thr i = some { t with st := l } ∧
          (r.s (m + 1)).view (arch lib Call Spawn) i = l.data.dmem ∧ mid ⟨m₁, l.pc⟩ ∧ R m₁.dmem l.data.dmem ∧
          l.data = { m₁ with dmem := l.data.dmem } := by
  intro e
  induction e with
  | zero => exact fun n t _ hq ht _ _ hat _ ↦ .inl ⟨ht, hat, hq⟩
  | succ e ih =>
    intro n t hn hq ht htb hr hat hk
    rcases ih n t hn hq ht htb hr hat (hk.mono (Nat.le_refl _) (by omega)) with ⟨hte, hate, hqe⟩ | ⟨m, h1, h2, rest⟩
    · by_cases hIS : IS r i (n + e)
      · obtain ⟨l, hl, hview, ⟨m₁, hm₁, hag₁, heq₁⟩, hkp, hbuf⟩ :=
          (can_step_buf hsys hsp hte htb hr hate (hg _ (by omega)) hs).2 _ hIS.2
        exact .inr ⟨n + e, by omega, by omega, hqe.next fun _ ↦ ⟨hview ▸ hkp, hbuf⟩, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩
      · refine .inl ⟨(not_step_keeps r hIS).2 t hte hr, hate.move htr (hk _ (by omega) (by omega) hIS hqe), ?_⟩
        exact hqe.next fun h ↦ absurd h hIS
    · exact .inr ⟨m, h1, by omega, rest⟩

include hsys hsp htr hg in
/-- **A run within `R`, up to a moment**: thread `i`, standing where the run starts at `n`, with the rely from `n`
up to `M`, stands at some `k` up to `M` at an end of the run (`Q`), or at `M` where the rest of the run starts; its
steps up to `k` kept `F`. -/
theorem prefix_run {Q : MachineState → Prop} {s : MachineState} (h : Eventually (StepAt lib Call Spawn tb F R Lg) Q s) :
    ∀ M n t, n₀ ≤ n → n ≤ M → Quiet r i F n₀ n → (r.s n).thr i = some t → t.tb = tb → t.mode = .run →
      At R t ((r.s n).view (arch lib Call Spawn) i) s → KeepOn r i F R n₀ n M →
      ∃ k, n ≤ k ∧ k ≤ M ∧ Quiet r i F n₀ k ∧ ∃ t' s', (r.s k).thr i = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧
        At R t' ((r.s k).view (arch lib Call Spawn) i) s' ∧
        (Q s' ∨ (k = M ∧ Eventually (StepAt lib Call Spawn tb F R Lg) Q s')) := by
  induction h with
  | done s hQ =>
    exact fun _ n t _ hnM hq ht htb hr hat _ ↦ ⟨n, Nat.le_refl _, hnM, hq, t, s, ht, htb, hr, hat, .inl hQ⟩
  | step s mid hs hrest ih =>
    intro M n t hn hnM hq ht htb hr hat hk
    have hk' : KeepOn r i F R n₀ n (n + (M - n)) := by rw [show n + (M - n) = M by omega]; exact hk
    rcases prefix_step hsys hsp r i htr n₀ hg hs (M - n) n t hn hq ht htb hr hat hk' with ⟨hte, hate, hqe⟩ |
      ⟨m, h1, h2, hqm, l, m₁, hl, hview, hm₁, hag₁, heq₁⟩
    · rw [show n + (M - n) = M by omega] at hte hate hqe
      exact ⟨M, hnM, Nat.le_refl _, hqe, t, s, hte, htb, hr, hate, .inr ⟨rfl, .step s mid hs hrest⟩⟩
    · have hat' : At R { t with st := l } ((r.s (m + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩ := by
        rw [hview]
        refine ⟨?_, hag₁⟩
        show (⟨{ l.data with dmem := l.data.dmem }, l.pc⟩ : MachineState) = ⟨{ m₁ with dmem := l.data.dmem }, l.pc⟩
        rw [← heq₁]
      obtain ⟨k, hk1, hk2, rest⟩ := ih _ hm₁ M (m + 1) _ (by omega) (by omega) hqm hl htb hr hat'
        (hk.mono (by omega) (Nat.le_refl _))
      exact ⟨k, by omega, hk2, rest⟩

end

end ProverAsm.Threads.Lift
