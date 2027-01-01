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

end

end ProverAsm.Threads.Start
