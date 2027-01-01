import ProverX64V3Clmul.Runtime.Threads.Pool.Joint

/-!
# The counter of a dispatch does not fall and does not wrap (threads, step 2)

`CtrUp`, the counter's word not falling in a window and no `lock xadd` there wrapping it, from what each move does
to it: it stays, or it is a `lock xadd` (`XaddAt`, a batch of 1 to 4096), and each thread
`drain` runs the counter past the tasks at most once (it ends after a `lock xadd` that finds no task left:
`DrainWalk.XOn`). A thread may run several `drain`s on one dispatch (a worker joins again after a generation it read
before the opening's bump, `Pool/SiteFeet.lean`), so the count is by drains: the counter stays below
`tasks + 4096 (1 + k)`, `k` the drains of a finite set `U` that ran it past the tasks so far (`overAt`); so a layout
with `tasks + 4096 (|U| + 2) ≤ 2^64` has room for every `lock xadd`.

- `ctr_move`: a move leaves the counter's bytes unless it is the mover's `lock xadd`, when the mover's footprint
  names the counter only there and the library keeps none of its bytes;
- `overAt`: those drains, up to a moment;
- `ctr_bound`: the bound, along the window;
- `ctrUp_of`: `CtrUp` from it.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.DrainWalk

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **The counter does not fall from `a` to `b`, and no `lock xadd` there wraps it.** -/
structure CtrUp (r : Run (arch lib Call Spawn)) (ctr : BitVec 64) (a b : Nat) : Prop where
  mono : ∀ m, a ≤ m → m < b → wordOf (r.s m).mem ctr 8 ≤ wordOf (r.s (m + 1)).mem ctr 8
  room : ∀ j m v b', a ≤ m → m < b → XaddAt r j m ctr v b' → v + b' < 2 ^ 64

/-- **A move leaves the counter's bytes in memory, or is the mover's `lock xadd`**: the mover is within its footprint
`Wr`, which names a byte of the counter only at its `lock xadd` there, and the library keeps no byte of the counter
after the move (a library call lands those at once). -/
theorem ctr_move {ctr : BitVec 64} {m : Nat} {Wr Rd : BitVec 64 → Prop} (hf : FootAt r (r.who m) m Wr Rd)
    (hw : ∀ q, InRange ctr 8 q → Wr q → ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hlc : ∀ q, InRange ctr 8 q → ¬ Call.own (r.s (m + 1)).lib q) :
    (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
      ∃ v b, XaddAt r (r.who m) m ctr v b := by
  by_cases hx : ∃ v b, XaddAt r (r.who m) m ctr v b
  · exact .inr hx
  refine .inl fun k hk ↦ ?_
  have hq : InRange ctr 8 (ctr + BitVec.ofNat 64 k) := by
    unfold InRange
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := ctr.isLt
    omega
  have hnw : ¬ Wr (ctr + BitVec.ofNat 64 k) := fun h ↦ hx (hw _ hq h)
  rcases r.next m with hs | hfl | ⟨-, -, he⟩
  · rcases (step_bufs hs).2 with hmem | ⟨h0, h1⟩
    · exact hmem _ (hlc _ hq)
    · have hkq := (hf.wr ⟨rfl, hs⟩).1 _ ⟨hnw, hlc _ hq⟩
      rw [view_eq, view_eq, h0, h1] at hkq
      simpa only [List.flatten_nil, List.foldl_nil] using hkq
  · obtain ⟨-, -, -, hcase⟩ := flush_split hfl
    rcases hcase with ⟨hmem, -⟩ | ⟨A, e, B, hb, -, hmem, -⟩
    · rw [hmem]
    · rw [hmem]
      refine apply_get _ _ _ fun y hy hyq ↦ hnw (hyq ▸ hf.buf e ?_ y hy)
      rw [hb]; simp
  · rw [he]

/-- **The drains of `U` that ran the counter at `ctr` past the tasks** from `a` up to `m`: drain `u` is thread `th u`'s
from `s u` on, and a `lock xadd` of that thread there, from `s u` on, started at or past `tasks`. -/
noncomputable def overAt (r : Run (arch lib Call Spawn)) (ctr : BitVec 64) (U : Finset Nat) (th s : Nat → Nat)
    (tasks a m : Nat) : Finset Nat :=
  @Finset.filter _ (fun u ↦ ∃ m' v b, a ≤ m' ∧ s u ≤ m' ∧ m' < m ∧ XaddAt r (th u) m' ctr v b ∧ tasks ≤ v)
    (fun _ ↦ Classical.propDecidable _) U

section
variable {ctr : BitVec 64} {U : Finset Nat} {th s : Nat → Nat} {tasks a M : Nat}
open scoped Classical

theorem overAt_card (m : Nat) : (overAt r ctr U th s tasks a m).card ≤ U.card :=
  Finset.card_filter_le _ _

theorem overAt_mono {m m' : Nat} (h : m ≤ m') : overAt r ctr U th s tasks a m ⊆ overAt r ctr U th s tasks a m' := by
  intro u hu
  simp only [overAt, Finset.mem_filter] at hu ⊢
  obtain ⟨hU, m₁, v, b, h1, h2, h3, h4, h5⟩ := hu
  exact ⟨hU, m₁, v, b, h1, h2, by omega, h4, h5⟩

/-- **The counter's bound along the window.** From `a`, where it is at most `tasks`, each move up to `M` leaves its
bytes or is a `lock xadd` (`hmv`), and each `lock xadd` is one of a drain `u` of `U` (its thread `th u`, from `s u`
on), which ran no `lock xadd` before it, from `s u` on in the window, past the tasks (`hx`): the counter stays below
`tasks + 4096 (1 + k)`, `k` the drains that ran it past the tasks so far. -/
theorem ctr_bound (h0 : wordOf (r.s a).mem ctr 8 ≤ tasks) (hroom : tasks + 4096 * (U.card + 2) ≤ 2 ^ 64)
    (hmv : ∀ m, a ≤ m → m < M →
      (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
        ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hx : ∀ j m v b, a ≤ m → m < M → XaddAt r j m ctr v b →
      ∃ u ∈ U, th u = j ∧ s u ≤ m ∧ ∀ m' v' b', a ≤ m' → s u ≤ m' → m' < m → XaddAt r j m' ctr v' b' → v' < tasks) :
    ∀ e, a + e ≤ M →
      wordOf (r.s (a + e)).mem ctr 8 < tasks + 4096 * (1 + (overAt r ctr U th s tasks a (a + e)).card)
  | 0, _ => by rw [Nat.add_zero]; omega
  | e + 1, he => by
    have ih := ctr_bound h0 hroom hmv hx e (by omega)
    have hk := overAt_card (r := r) (ctr := ctr) (U := U) (th := th) (s := s) (tasks := tasks) (a := a) (a + e)
    have hsub := Finset.card_le_card (overAt_mono (r := r) (ctr := ctr) (U := U) (th := th) (s := s) (tasks := tasks)
      (a := a) (Nat.le_add_right (a + e) 1))
    rw [show a + (e + 1) = a + e + 1 by omega] at *
    rcases hmv (a + e) (by omega) (by omega) with hs | ⟨v, b, hxa⟩
    · rw [wordOf_tr hs]
      omega
    · have hv := hxa.before
      have hb := hxa.batch
      rw [hxa.after.2, Nat.mod_eq_of_lt (by omega)]
      rcases Nat.lt_or_ge v tasks with hlt | hge
      · omega
      -- past the tasks: its drain joins `overAt`, where it was not
      obtain ⟨u, hu, hth, hsu, hund⟩ := hx _ _ v b (by omega) (by omega) hxa
      have hnot : u ∉ overAt r ctr U th s tasks a (a + e) := fun hj ↦ by
        simp only [overAt, Finset.mem_filter] at hj
        obtain ⟨-, m', v', b', h1, h2, h3, h4, h5⟩ := hj
        rw [hth] at h4
        exact absurd (hund m' v' b' h1 h2 h3 h4) (by omega)
      have hin : u ∈ overAt r ctr U th s tasks a (a + e + 1) := by
        simp only [overAt, Finset.mem_filter]
        exact ⟨hu, a + e, v, b, by omega, hsu, by omega, hth ▸ hxa, hge⟩
      have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset
        (overAt_mono (r := r) (ctr := ctr) (U := U) (th := th) (s := s) (tasks := tasks) (a := a)
          (Nat.le_add_right (a + e) 1))).2 ⟨_, hin, hnot⟩)
      omega

/-- **The counter does not fall and does not wrap in the window `[a, M)`** (`CtrUp`), under `ctr_bound`'s
premises. -/
theorem ctrUp_of (h0 : wordOf (r.s a).mem ctr 8 ≤ tasks) (hroom : tasks + 4096 * (U.card + 2) ≤ 2 ^ 64)
    (hmv : ∀ m, a ≤ m → m < M →
      (∀ k < 8, (r.s (m + 1)).mem.get? (ctr + BitVec.ofNat 64 k) = (r.s m).mem.get? (ctr + BitVec.ofNat 64 k)) ∨
        ∃ v b, XaddAt r (r.who m) m ctr v b)
    (hx : ∀ j m v b, a ≤ m → m < M → XaddAt r j m ctr v b →
      ∃ u ∈ U, th u = j ∧ s u ≤ m ∧ ∀ m' v' b', a ≤ m' → s u ≤ m' → m' < m → XaddAt r j m' ctr v' b' → v' < tasks) :
    CtrUp r ctr a M := by
  have hbd : ∀ m, a ≤ m → m < M → wordOf (r.s m).mem ctr 8 + 4096 < tasks + 4096 * (U.card + 2) := fun m h1 h2 ↦ by
    have := ctr_bound h0 hroom hmv hx (m - a) (by omega)
    have hk := overAt_card (r := r) (ctr := ctr) (U := U) (th := th) (s := s) (tasks := tasks) (a := a) (a + (m - a))
    rw [show a + (m - a) = m by omega] at this hk
    omega
  refine ⟨fun m h1 h2 ↦ ?_, fun j m v b h1 h2 hxa ↦ ?_⟩
  · rcases hmv m h1 h2 with hs | ⟨v, b, hxa⟩
    · rw [wordOf_tr hs]
    · have := hbd m h1 h2
      have hb := hxa.batch
      have hlt : v + b < 2 ^ 64 := by rw [← hxa.before]; omega
      rw [hxa.after.2, Nat.mod_eq_of_lt hlt, hxa.before]
      omega
  · have := hbd m h1 h2
    have hb := hxa.batch
    rw [hxa.before] at this
    omega

end

end

end ProverAsm.Threads.Pool
