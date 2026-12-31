import ProverX64V3Clmul.Runtime.Threads.Pool.Rely

/-!
# The joint rely of a dispatch's threads (threads, step 2)

Each thread of a dispatch keeps its rely only while the others write and read within their footprints, and a thread
in `drain` stays within its footprint only while its own rely holds (`drain_safe_rd`). The cycle is cut by time: a
thread's step at `m` is within its footprint given its rely on the moves before `m`, which in turn needs the others'
footprints only before `m`.

- `FootAt r j m Wr Rd`: at the move `m`, thread `j`'s step writes only `Wr` (on its view and in the entries it adds),
  reads only `Rd`, and its buffer names only `Wr`;
- `keep_feet`: a move by another thread whose footprint `Wr` is apart from `K` (and `K` no library byte on its
  view) keeps `K` on thread `i`'s view, a flush of `i`'s own keeping `K` (`hself`);
- `noRead_feet`: `Atomic`'s premise `NoReadOn` from the others' read sets;
- `foot_in_drain`: a thread in `drain` (`drain_safe_rd`'s `FootOn` and `RdOn`) is within `WrAt` and `RdAt`, its
  buffer holding what it held at the entry or what it wrote since;
- `joint`: the induction over time. Threads `In` a phase whose footprint follows from their rely up to the move
  (`hA`, `drain`), the others within their footprints at every move (`hC`), and each thread's rely kept by a move
  of another within its footprint (`hB`): then every rely holds at every move.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (IS QuietAt)

section
variable [Host] {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}

/-- **Thread `j` at the move `m` writes only `Wr` and reads only `Rd`**: its step, if it takes one, keeps every byte
outside `Wr` on its view and adds no entry naming one (`QuietAt`) and reads only bytes of `Rd`; its buffer names
only bytes of `Wr`. -/
structure FootAt (r : Run (arch lib Call Spawn)) (j m : Nat) (Wr Rd : BitVec 64 → Prop) : Prop where
  wr : IS r j m → QuietAt r j (fun q ↦ ¬ Wr q) m
  rd : IS r j m → ∀ t, (r.s m).thr j = some t →
    ∀ q, Reads lib Call t.tb t.st ((r.s m).view (arch lib Call Spawn) j) q → Rd q
  buf : BufIn r j m Wr

/-- **A move by another thread within its footprint keeps `K` on thread `i`'s view**, `K` apart from the mover's
`Wr` and no byte the library keeps in the mover's view, a flush of `i`'s own keeping `K`. -/
theorem keep_feet {i m : Nat} {t : Thr MachineState} (hi : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hn : ¬ IS r i m) {K Wr Rd : BitVec 64 → Prop} (hf : r.who m ≠ i → FootAt r (r.who m) m Wr Rd)
    (hK : r.who m ≠ i → ∀ q, K q → ¬ Wr q)
    (hlib : r.who m ≠ i → ∀ q, K q → ¬ Call.mem ((r.s m).view (arch lib Call Spawn) (r.who m)) q)
    (hself : r.who m = i → Flush (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) →
      Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    Lift.Keeps K ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
  keep_other hi hr hn (fun hw hs q hq ↦ ((hf hw).wr ⟨rfl, hs⟩).1 q (hK hw q hq)) hlib
    (fun hw e he y hy hKy ↦ hK hw _ hKy ((hf hw).buf e he y hy)) hself

/-- **No other thread reads `W`**, each mover's read set at each move being apart from it. -/
theorem noRead_feet {i : Nat} {F W : BitVec 64 → Prop} {n₀ a b : Nat}
    (h : ∀ k, a ≤ k → k < b → r.who k ≠ i → ∃ Wr Rd, FootAt r (r.who k) k Wr Rd ∧ ∀ q, W q → ¬ Rd q) :
    Lift.NoReadOn r i F W n₀ a b := fun k h1 h2 hn _ t' ht' hst q hW hR ↦ by
  have hw : r.who k ≠ i := fun e ↦ hn ⟨e, e ▸ hst⟩
  obtain ⟨Wr, Rd, hf, hd⟩ := h k h1 h2 hw
  exact hd q hW (hf.rd ⟨rfl, hst⟩ t' ht' q hR)

/-- **A thread in `drain` is within its footprint**: from `drain_safe_rd`'s `FootOn` and `RdOn` up to `M`, at each
move `m` in `[n, M)` thread `j` writes only what its buffer held at the entry (`B`) or what `drain` may write at a
step of it since (`WrAt`), and reads only `RdAt`. -/
theorem foot_in_drain {j n M : Nat} {x : MachineData} {job : Job} {Wc Rdc : Nat → Nat → BitVec 64 → Prop}
    {B : BitVec 64 → Prop} (h0 : BufIn r j n B) (hf : DrainWalk.FootOn r j n x Wc n M)
    (hrd : DrainWalk.RdOn r j n x job Rdc n M) {m : Nat} (h1 : n ≤ m) (h2 : m < M) :
    FootAt r j m (fun q ↦ B q ∨ ∃ m', n ≤ m' ∧ m' ≤ m ∧ DrainWalk.WrAt r j n x Wc m' q)
      (DrainWalk.RdAt r j n x job Rdc m) where
  wr hIS := DrainWalk.quietAt_anti r j (fun q hq hw ↦ hq (.inr ⟨m, h1, Nat.le_refl _, hw⟩)) (hf m h1 h2 hIS)
  rd hIS t ht q hq := hrd m h1 h2 hIS t ht q hq
  buf := by
    have hb := bufIn_foot h0 (m - n) fun k k1 k2 hk ↦ hf k k1 (by omega) hk
    rw [show n + (m - n) = m by omega] at hb
    exact hb.mono fun q h ↦ h.imp id fun ⟨m', h1', h2', h3⟩ ↦ ⟨m', h1', by omega, h3⟩

/-- **The joint induction over time.** `In j m`: thread `j` is, at the move `m`, in a phase (`drain`) whose footprint
`Wr j m`, `Rd j m` holds at every move before `M` of the phase given its rely `Rl j m` on the moves before `M` that
are not its steps (`hA`); out of such phases a thread is within its footprint (`hC`); and a thread's rely at a move
not its step holds when the mover, if another thread, is within its footprint (`hB`, which covers a flush of its
own). Then every thread's rely holds at every move of its phase. -/
theorem joint {In : Nat → Nat → Prop} {Wr Rd : Nat → Nat → BitVec 64 → Prop}
    {Rl : Nat → Nat → DataMem → DataMem → Prop}
    (hA : ∀ j M, (∀ m, m < M → In j m → ¬ IS r j m →
        Rl j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → In j m → FootAt r j m (Wr j m) (Rd j m))
    (hC : ∀ j m, ¬ In j m → FootAt r j m (Wr j m) (Rd j m))
    (hB : ∀ i m, In i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (Wr (r.who m) m) (Rd (r.who m) m)) →
      Rl i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)) :
    ∀ M i m, m < M → In i m → ¬ IS r i m →
      Rl i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
  intro M
  induction M with
  | zero => intro _ _ h; omega
  | succ M ih =>
    intro i m hm hin hn
    rcases Nat.lt_or_ge m M with h | h
    · exact ih i m h hin hn
    obtain rfl : m = M := by omega
    refine hB i m hin hn fun _ ↦ ?_
    by_cases hj : In (r.who m) m
    · refine hA (r.who m) (m + 1) (fun m' hm' hin' hn' ↦ ?_) m (Nat.lt_succ_self _) hj
      rcases Nat.lt_or_ge m' m with h' | h'
      · exact ih _ m' h' hin' hn'
      · obtain rfl : m' = m := by omega
        exact hB _ m' hin' hn' fun h ↦ absurd rfl h
    · exact hC _ _ hj

/-- **Every thread is within its footprint at every move**, under `joint`'s premises. -/
theorem feet_all {In : Nat → Nat → Prop} {Wr Rd : Nat → Nat → BitVec 64 → Prop}
    {Rl : Nat → Nat → DataMem → DataMem → Prop}
    (hA : ∀ j M, (∀ m, m < M → In j m → ¬ IS r j m →
        Rl j m ((r.s m).view (arch lib Call Spawn) j) ((r.s (m + 1)).view (arch lib Call Spawn) j)) →
      ∀ m, m < M → In j m → FootAt r j m (Wr j m) (Rd j m))
    (hC : ∀ j m, ¬ In j m → FootAt r j m (Wr j m) (Rd j m))
    (hB : ∀ i m, In i m → ¬ IS r i m →
      (r.who m ≠ i → FootAt r (r.who m) m (Wr (r.who m) m) (Rd (r.who m) m)) →
      Rl i m ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (j m : Nat) : FootAt r j m (Wr j m) (Rd j m) := by
  by_cases hj : In j m
  · exact hA j (m + 1) (fun m' hm' hin hn ↦ joint hA hC hB (m + 1) j m' hm' hin hn) m (Nat.lt_succ_self _) hj
  · exact hC j m hj

end

end ProverAsm.Threads.Pool
