import ProverX64V3Clmul.Runtime.Threads.AltRun

/-!
# Between two dispatches, indexed by the run (BETWEEN-ALTLIB, item 4)

`between_jobs` takes thread 0's stretch as `RunsMine`, whose steps hold from EVERY view that agrees on thread 0's
bytes and EVERY state of the library that owns none of them. A replay at the other library gives each step only at
the moments of the real run: its real view and its real library state, whose answer is the one the replay follows.

- `StepRun`: thread 0's step at the moments of the run `r` at which it stands at `s`: it is enabled there (with an
  empty buffer), and if it steps, it stands after it at an end of `P` with the blocks the run says it holds, having
  written no idle byte;
- `RunsRun`: a run of such steps; `between_jobs_run`: thread 0 really reaches `Q`, as `between_jobs` concludes.

No view other than the run's is asked. What the rely gives (the other threads keep thread 0's bytes, `Between.rely`)
and the fairness argument are `between_jobs`'s.
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

section Stretch
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {E : BitVec 64 → Prop}
  {Z : BitVec 64 → Prop}

open ProverAsm.Threads.Lift (At Keeps IS QuietAt Quiet)

open Classical in
/-- The blocks thread 0 holds after its step from `t` to `t'`, holding `H` before it. -/
noncomputable def heldAfter (lib : Int64 → Prop) (t t' : Thr MachineState) (H : List (BitVec 64 × Nat)) :
    List (BitVec 64 × Nat) :=
  if lib t.st.pc then heldStep glibcAlloc t.st.pc t.st.data t'.st.data H else H

/-- **The bytes of thread 0 that the stretch's states carry**: `MineE` but the bytes `Z`. At hosts with `POOL`
moved, `Z` is the real `Pool`'s block: the placements' pool is fake, and thread 0 reaches the real one only through
`POOL`, where the stretch ends. What the other threads keep is still all of `MineE` (`Between.rely`). -/
def MineZ (L : PoolLayout) (E Z : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  MineE L E H q ∧ ¬ Z q

variable (lib Call Spawn) in
/-- **Thread 0's step in the stretch at the moments of the run `r`**, holding `H`, to the ends `P`: at every moment `k`
at which thread 0 stands at `s` (its registers and place `s`'s, its view agreeing with `s`'s memory on its bytes), the
library owning none of them, it is enabled if its buffer is empty; and if it steps at `k`, its step writes no idle
byte (`QuietAt`) and it stands after it at an end `s'` of `P` with the blocks it holds after the step, its view
agreeing with `s'`'s memory on its bytes then, the library owning none of them then. -/
def StepRun (r : Run (arch lib Call Spawn)) (tb : BitVec 64) (L : PoolLayout) (E Z : BitVec 64 → Prop)
    (H : List (BitVec 64 × Nat)) (s : MachineState) (P : MachineState → List (BitVec 64 × Nat) → Prop) : Prop :=
  ∀ k t, (r.s k).thr 0 = some t → t.tb = tb → t.mode = .run →
    At (Keeps (MineZ L E Z H)) t ((r.s k).view (arch lib Call Spawn) 0) s → NoOwn Call (MineE L E H) (r.s k).lib →
    ((r.s k).buf 0 = [] → Enabled (arch lib Call Spawn) 0 (r.s k)) ∧
    (IS r 0 k → ∃ t', (r.s (k + 1)).thr 0 = some t' ∧
      (NoOwn Call (MineE L E (heldAfter lib t t' H)) (r.s (k + 1)).lib →
      QuietAt r 0 (IdleW L) k ∧ t'.tb = tb ∧ t'.mode = .run ∧ ∃ s', P s' (heldAfter lib t t' H) ∧
        At (Keeps (MineZ L E Z (heldAfter lib t t' H))) t' ((r.s (k + 1)).view (arch lib Call Spawn) 0) s'))

variable (lib Call Spawn) in
/-- **Thread 0's run in the stretch at the moments of `r`**, from `s` holding `H` to `Q`: steps of `StepRun`. -/
inductive RunsRun (r : Run (arch lib Call Spawn)) (tb : BitVec 64) (L : PoolLayout) (E Z : BitVec 64 → Prop)
    (Q : MachineState → List (BitVec 64 × Nat) → Prop) : MachineState → List (BitVec 64 × Nat) → Prop
  | done {s H} : Q s H → RunsRun r tb L E Z Q s H
  | step {s H P} : StepRun lib Call Spawn r tb L E Z H s P → (∀ s' H', P s' H' → RunsRun r tb L E Z Q s' H') →
      RunsRun r tb L E Z Q s H

variable {r : Run (arch lib Call Spawn)} {L : PoolLayout} {H₀ : List (BitVec 64 × Nat)} {n : Nat}

/-- The held blocks after a step of thread 0 at `n + e`, as `heldAfter` says. -/
theorem held_succ_after {H : List (BitVec 64 × Nat)} {e : Nat} {t t' : Thr MachineState}
    (ht : (r.s (n + e)).thr 0 = some t) (ht' : (r.s (n + e + 1)).thr 0 = some t') (hIS : IS r 0 (n + e))
    (hH : Held lib Call Spawn r H₀ n e = H) : Held lib Call Spawn r H₀ n (e + 1) = heldAfter lib t t' H := by
  unfold heldAfter
  by_cases hl : lib t.st.pc
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), held_succ_lib ht ht' hIS hl, hH]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), held_succ_nolib ht hl, hH]

/-- **One step of thread 0's stretch is taken in the run**, at the moments of the run (`mine_step` for `StepRun`). -/
theorem run_step_at (hB : Between lib Call Spawn r L E H₀ n) {tb : BitVec 64} {H : List (BitVec 64 × Nat)}
    {s : MachineState} {P : MachineState → List (BitVec 64 × Nat) → Prop} (hs : StepRun lib Call Spawn r tb L E Z H s P)
    {n' : Nat} {t : Thr MachineState} (hn : n ≤ n') (hq : Quiet r 0 (IdleW L) n n') (ht : (r.s n').thr 0 = some t)
    (htb : t.tb = tb) (hr : t.mode = .run) (hH : Held lib Call Spawn r H₀ n (n' - n) = H)
    (hat : At (Keeps (MineZ L E Z H)) t ((r.s n').view (arch lib Call Spawn) 0) s) :
    ∃ m, n' ≤ m ∧ Quiet r 0 (IdleW L) n (m + 1) ∧ ∃ t' s', (r.s (m + 1)).thr 0 = some t' ∧ t'.tb = tb ∧
      t'.mode = .run ∧ P s' (Held lib Call Spawn r H₀ n (m + 1 - n)) ∧
      At (Keeps (MineZ L E Z (Held lib Call Spawn r H₀ n (m + 1 - n)))) t' ((r.s (m + 1)).view (arch lib Call Spawn) 0)
        s' := by
  -- a first moment at which thread 0 steps, or cannot with an empty buffer
  have hex : ∃ k, n' ≤ k ∧ (IS r 0 k ∨ (¬ Enabled (arch lib Call Spawn) 0 (r.s k) ∧ (r.s k).buf 0 = [])) := by
    by_cases hany : ∃ k, n' ≤ k ∧ IS r 0 k
    · obtain ⟨k, hk, h⟩ := hany; exact ⟨k, hk, .inl h⟩
    · have hnone : ∀ k, n' ≤ k → ¬ IS r 0 k := fun k hk h ↦ hany ⟨k, hk, h⟩
      obtain ⟨ke, hke, hbe, -⟩ := (Lift.drain_wait r hB.fair 0 _ n' (Nat.le_refl _)).resolve_left
        fun ⟨k, hk, h⟩ ↦ hnone k hk h
      obtain ⟨k, hk, hk'⟩ := hB.fair.threads 0 ke
      rcases hk' with h | h
      · exact absurd h (hnone k (by omega))
      · have hs0 := Lift.size_mono r (a := ke) (k - ke) fun j h1 _ ↦ hnone j (by omega)
        rw [show ke + (k - ke) = k by omega, hbe] at hs0
        exact ⟨k, by omega, .inr ⟨h, Lift.size_eq_zero (by simp [Lift.size] at hs0 ⊢; omega)⟩⟩
  obtain ⟨K, hK⟩ := hex
  obtain ⟨k, hk, hmin⟩ := Lift.exists_min (P := fun k ↦ n' ≤ k ∧ (IS r 0 k ∨
    (¬ Enabled (arch lib Call Spawn) 0 (r.s k) ∧ (r.s k).buf 0 = []))) K K (Nat.le_refl _) hK
  -- up to `k` thread 0 stands where it stood, holding `H`
  have stay : ∀ e, n' + e ≤ k → (r.s (n' + e)).thr 0 = some t ∧
      At (Keeps (MineZ L E Z H)) t ((r.s (n' + e)).view (arch lib Call Spawn) 0) s ∧ Quiet r 0 (IdleW L) n (n' + e) ∧
      Held lib Call Spawn r H₀ n (n' + e - n) = H := by
    intro e
    induction e with
    | zero => exact fun _ ↦ ⟨ht, hat, hq, hH⟩
    | succ e ihe =>
      intro hek
      obtain ⟨htj, hatj, hqj, hHj⟩ := ihe (by omega)
      have hnot : ¬ IS r 0 (n' + e) := fun h ↦ hmin (n' + e) (by omega) ⟨by omega, .inl h⟩
      have hR := hB.rely (by omega) hqj hnot htj hr
      rw [hHj] at hR
      refine ⟨(Lift.not_step_keeps r hnot).2 t htj hr,
        Lift.At.move (R := Keeps (MineZ L E Z H)) (fun _ _ _ h₁ h₂ ↦ keeps_trans h₁ h₂) hatj
          fun q hq ↦ hR q hq.1,
        hqj.next fun h ↦ absurd h hnot, ?_⟩
      rw [show n' + (e + 1) - n = (n' + e - n) + 1 by omega,
        held_succ_not (by rw [show n + (n' + e - n) = n' + e by omega]; exact hnot), hHj]
  obtain ⟨htk, hatk, hqk, hHk⟩ := (show n' + (k - n') = k by omega) ▸ stay (k - n') (by omega)
  have hgk : NoOwn Call (MineE L E H) (r.s k).lib := hHk ▸ hB.own k (by omega)
  obtain ⟨hen, hst⟩ := hs k t htk htb hr hatk hgk
  rcases hk.2 with hIS | ⟨hne, hbe⟩
  · -- thread 0 steps at `k`: it is a thread after it (`Step` keeps a running thread's slot)
    have htk' : (r.s (n + (k - n))).thr 0 = some t := by rw [show n + (k - n) = k by omega]; exact htk
    obtain ⟨t', ht', hst'⟩ := hst hIS
    have hHeld : Held lib Call Spawn r H₀ n (k + 1 - n) = heldAfter lib t t' H := by
      rw [show k + 1 - n = (k - n) + 1 by omega]
      exact held_succ_after htk' (by rw [show n + (k - n) + 1 = k + 1 by omega]; exact ht')
        (by rw [show n + (k - n) = k by omega]; exact hIS) hHk
    have hown := hB.own (k + 1) (by omega)
    rw [hHeld] at hown
    obtain ⟨hQ, htb', hr', s', hP, hat'⟩ := hst' hown
    exact ⟨k, hk.1, hqk.next fun _ ↦ hQ, t', s', ht', htb', hr', hHeld ▸ hP, hHeld ▸ hat'⟩
  · exact absurd (hen hbe) hne

/-- **Thread 0's whole stretch is taken in the run** (`run_step_at`, step by step). -/
theorem runs_run (hB : Between lib Call Spawn r L E H₀ n) {tb : BitVec 64}
    {Q : MachineState → List (BitVec 64 × Nat) → Prop} {s : MachineState} {H : List (BitVec 64 × Nat)}
    (h : RunsRun lib Call Spawn r tb L E Z Q s H) :
    ∀ n' t, n ≤ n' → Quiet r 0 (IdleW L) n n' → (r.s n').thr 0 = some t → t.tb = tb → t.mode = .run →
      Held lib Call Spawn r H₀ n (n' - n) = H → At (Keeps (MineZ L E Z H)) t ((r.s n').view (arch lib Call Spawn) 0) s →
      ∃ k, n' ≤ k ∧ Quiet r 0 (IdleW L) n k ∧ ∃ t' s', (r.s k).thr 0 = some t' ∧ t'.tb = tb ∧ t'.mode = .run ∧
        Q s' (Held lib Call Spawn r H₀ n (k - n)) ∧
        At (Keeps (MineZ L E Z (Held lib Call Spawn r H₀ n (k - n)))) t' ((r.s k).view (arch lib Call Spawn) 0) s' := by
  induction h with
  | done hQ =>
    intro n' t _ hq ht htb hr hH hat
    subst hH
    exact ⟨n', Nat.le_refl _, hq, t, _, ht, htb, hr, hQ, hat⟩
  | step hs _ ih =>
    intro n' t hn hq ht htb hr hH hat
    obtain ⟨m, hm, hqm, t', s', ht', htb', hr', hP, hat'⟩ := run_step_at hB hs hn hq ht htb hr hH hat
    obtain ⟨k, hk, rest⟩ := ih s' _ hP (m + 1) t' (by omega) hqm ht' htb' hr' rfl hat'
    exact ⟨k, by omega, rest⟩

/-- **Between two jobs, indexed by the run**: `between_jobs` with the stretch's steps asked only at the moments of the
run `r` (`RunsRun`), at its real views and its real library states. -/
theorem between_jobs_run (hB : Between lib Call Spawn r L E H₀ n)
    {t : Thr MachineState} (ht : (r.s n).thr 0 = some t) (hr : t.mode = .run) {s : MachineState}
    (hat : At (Keeps (MineZ L E Z H₀)) t ((r.s n).view (arch lib Call Spawn) 0) s)
    {Q : MachineState → List (BitVec 64 × Nat) → Prop} (h : RunsRun lib Call Spawn r t.tb L E Z Q s H₀) :
    ∃ k, n ≤ k ∧ (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) ∧ Quiet r 0 (IdleW L) n k ∧
      ∃ t' s', (r.s k).thr 0 = some t' ∧ t'.tb = t.tb ∧ t'.mode = .run ∧
        Q s' (Held lib Call Spawn r H₀ n (k - n)) ∧
        At (Keeps (MineZ L E Z (Held lib Call Spawn r H₀ n (k - n)))) t' ((r.s k).view (arch lib Call Spawn) 0) s' := by
  obtain ⟨k, hk, hqk, rest⟩ := runs_run hB h n t (Nat.le_refl _) (fun _ h1 h2 ↦ absurd h2 (by omega))
    ht rfl hr (by rw [Nat.sub_self]; rfl) hat
  exact ⟨k, hk, fun j h1 h2 ↦ hB.closed j h1 (hqk.mono h2), hqk, rest⟩

end Stretch

end ProverAsm.Threads.X64
