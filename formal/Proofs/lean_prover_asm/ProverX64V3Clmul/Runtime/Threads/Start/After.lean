import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# The start on the run re-based at a later moment (threads, a thread's start)

The pool's windows are stated on the real run re-based at the window's start `b` (`Run.after`). A worker still in its
start there carries its start's statement from the run: `StartSafeAt` on `r` at `b + M`, its start entered at
`n ≤ b` and no end of `StartEnd` before `b`, is `StartSafeAt` on `r.after b` from `0` at `M`
(`startSafeAt_after`). Its steps' facts restrict to the moments from `b` on (`quiet_after`, `atomOn_after`).
-/

/-- **The run from moment `w` on** (a site's window re-based at `w`): a run again, moment `n` being `w + n`. -/
def ProverAsm.Threads.Run.after {L M B G : Type} {A : ProverAsm.Threads.Arch L M B G} (r : ProverAsm.Threads.Run A)
    (w : Nat) : ProverAsm.Threads.Run A where
  s n := r.s (w + n)
  who n := r.who (w + n)
  next n := by simpa only [Nat.add_assoc] using r.next (w + n)

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {i n b M : Nat} {F : BitVec 64 → Prop}

/-- **Thread `i`'s steps from `n` up to `b + M` kept `F`, so did its steps on `r.after b` up to `M`**, for `n ≤ b`. -/
theorem quiet_after (h : Lift.Quiet r i F n (b + M)) (hnb : n ≤ b) : Lift.Quiet (r.after b) i F 0 M :=
  fun j _ hj hIS ↦ h (b + j) (by omega) (by omega) hIS

/-- **`Atomic`'s clauses from `n` up to `b + M`, windows from `n`, give them on `r.after b` up to `M`, windows from
`0`**, for `n ≤ b`: a window on `r.after b` from `j` is one on `r` from `b + j ≥ n`. -/
theorem atomOn_after (h : Lift.AtomOn r i n n (b + M)) (hnb : n ≤ b) : Lift.AtomOn (r.after b) i 0 0 M := by
  intro k _ hk hIS t ht hop j _ hjk hno
  have hno' : ∀ j', b + j ≤ j' → j' < b + k → ¬ Lift.IS r i j' := by
    intro j' h1 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right b j) h1)
    exact hno d (by omega) (by omega)
  obtain ⟨h1, h2⟩ := h (b + k) (by omega) (by omega) hIS t ht hop (b + j) (by omega) (by omega) hno'
  exact ⟨h1, fun hl q hq j' hj1 hj2 ↦ h2 hl q hq (b + j') (by omega) (by omega)⟩

/-- **The start's statement re-based**: thread `i`, at `StartSafeAt` on `r` at `b + M` from its start's entry `n ≤ b`
and at no end of `StartEnd` at a moment in `[n, b)`, is at `StartSafeAt` on `r.after b` from `0` at `M`. An end at
`n' ≥ b` is one at `n' - b` on the re-based run. -/
theorem startSafeAt_after {sp tb p wp t : BitVec 64} {x0 num : Nat}
    (h : StartSafeAt r i n F sp tb p wp t x0 num (b + M)) (hnb : n ≤ b)
    (hend : ∀ n', n ≤ n' → n' < b → ∀ t', (r.s n').thr i = some t' → t'.mode = .run →
      ¬ StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s n').view (arch lib Call Spawn) i))) :
    StartSafeAt (r.after b) i 0 F sp tb p wp t x0 num M := by
  rcases h with ⟨⟨hq, ha, t', ht', hr, hen⟩, t'', ht'', hpl⟩ | ⟨n', hn1, hn2, hq, ha, t', ht', hr, he⟩
  · exact .inl ⟨⟨quiet_after hq hnb, atomOn_after ha hnb, t', ht', hr, hen⟩, t'', ht'', hpl⟩
  · rcases Nat.lt_or_ge n' b with hlt | hge
    · exact absurd he (hend n' hn1 hlt t' ht' hr)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      exact .inr ⟨d, Nat.zero_le _, by omega, quiet_after hq hnb, atomOn_after ha hnb, t', ht', hr, he⟩

/-- **At an end of its start, `StartSafeAt` carries to every later moment**: thread `i` at `StartSafeAt` at `M`, from
`n ≤ M`, standing at `M` at an end of `StartEnd`, has come to that end by `M` (`StartSafeAt`'s second case), so it is
at `StartSafeAt` at every `M' ≥ M`. -/
theorem startSafeAt_carry {sp tb p wp t : BitVec 64} {x0 num M M' : Nat}
    (h : StartSafeAt r i n F sp tb p wp t x0 num M) (hnM : n ≤ M) (hMM : M ≤ M')
    (hend : ∀ t', (r.s M).thr i = some t' →
      StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s M).view (arch lib Call Spawn) i))) :
    StartSafeAt r i n F sp tb p wp t x0 num M' := by
  rcases h with ⟨⟨hq, ha, t', ht', hr, -⟩, -⟩ | ⟨n', h1, h2, rest⟩
  · exact .inr ⟨M, hnM, hMM, hq, ha, t', ht', hr, hend t' ht'⟩
  · exact .inr ⟨n', h1, Nat.le_trans h2 hMM, rest⟩

/-- **`StartSafe`'s window reaches every moment before the first stop**: `StartSafeAt` from `0` at each `M ≤ N` before
the first stop of any thread and the first end of `i`'s start (`StartSafe`'s form), and no stop before `N`, give
`StartSafeAt` at every `M ≤ N`: past the start's first end `j₀` it is the one at `j₀`, carried (`startSafeAt_carry`). -/
theorem startSafeAt_upto {sp tb p wp t : BitVec 64} {x0 num N : Nat}
    (hS : ∀ M, M ≤ N → (∀ j, j < M → NoStop (EndStop lib) (r.s j)) →
      (∀ j, j < M → ∀ t', (r.s j).thr i = some t' →
        ¬ StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
      StartSafeAt r i 0 F sp tb p wp t x0 num M)
    (hN : ∀ j, j < N → NoStop (EndStop lib) (r.s j)) :
    ∀ M, M ≤ N → StartSafeAt r i 0 F sp tb p wp t x0 num M := by
  classical
  intro M hMN
  by_cases he : ∃ j, j < M ∧ ∃ t', (r.s j).thr i = some t' ∧
      StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))
  · obtain ⟨j₀, ⟨hj₀M, t', ht', he'⟩, hmin⟩ : ∃ j₀, (j₀ < M ∧ ∃ t', (r.s j₀).thr i = some t' ∧
        StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s j₀).view (arch lib Call Spawn) i))) ∧
        ∀ j, j < j₀ → ¬ (j < M ∧ ∃ t', (r.s j).thr i = some t' ∧
          StartEnd lib sp tb p wp t x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) :=
      ⟨Nat.find he, Nat.find_spec he, fun j hj ↦ Nat.find_min he hj⟩
    refine startSafeAt_carry (hS j₀ (by omega) (fun j hj ↦ hN j (by omega))
      (fun j hj t'' ht'' hE ↦ hmin j hj ⟨by omega, t'', ht'', hE⟩)) (Nat.zero_le _) hj₀M.le fun t'' ht'' ↦ ?_
    rw [ht'] at ht''
    cases ht''
    exact he'
  · exact hS M hMN (fun j hj ↦ hN j (by omega)) fun j hj t' ht' hE ↦ he ⟨j, hj, t', ht', hE⟩

end

end ProverAsm.Threads.Start
