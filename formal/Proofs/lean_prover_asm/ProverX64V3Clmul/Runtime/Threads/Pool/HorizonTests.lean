import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm

/-!
# Two bad runs for the window's horizon (threads, step 2)

`WinSetup`'s facts of a moment are asked within the window's horizon only (`WinHz`: up to thread 0's first arrival at
`out`, before any stop; `drafts/live/WINDOW-HORIZONS.md`). Two runs where the old form, over every moment, is false
and the limited form holds, at `hmapEm` (the entry word mapped): in each, one buffered entry unmaps the entry word's
first byte at the move after moment `0`, and moment `0` is the horizon's last.

- `flushRun`: the run that lets thread `i`'s one entry reach memory, then stays (every thread asleep, every buffer
  empty: no thread can step);
- `after_out`: thread 0 stands at `out` at moment `0` (`s₀ = 0`) and its later store unmaps the word (a later site's
  job, after `out`);
- `after_stop`: a worker stands at a stop entry at moment `0` (a fatal end inside the window) and its store unmaps
  the word.
-/

namespace ProverAsm.Threads.Pool.HorizonTests

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- `S0` after thread `i`'s one entry `e` reached memory. -/
theorem pop_one {S0 : Sys MachineState DataMem Ent G} {i : Nat} {e : Ent} (he : S0.buf i = [[e]]) :
    S0.pop (arch lib Call Spawn) i = ⟨Ent.apply S0.mem e, S0.thr, fun j ↦ if j = i then [] else S0.buf j, S0.lib⟩ := by
  simp only [Sys.pop, he]
  rfl

/-- **A run that lets thread `i`'s one entry reach memory, then stays**: every thread of `S0` asleep, every buffer
empty but `i`'s, which holds the one entry `e`. After the flush no thread can step (a sleeper is not `Enabled`) and
every buffer is empty, so the state stays. -/
noncomputable def flushRun (S0 : Sys MachineState DataMem Ent G) (i : Nat) (e : Ent)
    (hsl : ∀ j t, S0.thr j = some t → ∃ a, t.mode = .asleep a) (hb : ∀ j, j ≠ i → S0.buf j = [])
    (he : S0.buf i = [[e]]) : Run (arch lib Call Spawn) where
  s := fun
    | 0 => S0
    | _ + 1 => S0.pop (arch lib Call Spawn) i
  who _ := i
  next n := by
    rcases n with _ | n
    · exact .inr (.inl (.head (by rw [he]; exact List.cons_ne_nil _ _)))
    · refine .inr (.inr ⟨fun j ⟨t, ht, hm, _⟩ ↦ ?_, fun j ↦ ?_, rfl⟩)
      · change (S0.pop (arch lib Call Spawn) i).thr j = some t at ht
        rw [pop_one he] at ht
        obtain ⟨a, ha⟩ := hsl j t ht
        exact hm a ha
      · change (S0.pop (arch lib Call Spawn) i).buf j = []
        rw [pop_one he]
        by_cases hj : j = i
        · simp [hj]
        · simp [hj, hb j hj]

theorem flushRun_s0 {S0 : Sys MachineState DataMem Ent G} {i : Nat} {e : Ent} {hsl hb he} :
    (flushRun (lib := lib) (Call := Call) (Spawn := Spawn) S0 i e hsl hb he).s 0 = S0 := rfl

theorem flushRun_s1 {S0 : Sys MachineState DataMem Ent G} {i : Nat} {e : Ent} {hsl hb he} :
    ((flushRun (lib := lib) (Call := Call) (Spawn := Spawn) S0 i e hsl hb he).s 1).mem = Ent.apply S0.mem e := by
  show (S0.pop (arch lib Call Spawn) i).mem = _
  rw [pop_one he]

/-- The entry that unmaps the entry word's first byte. -/
def unmapEnt (p : BitVec 64) : Ent := ⟨[(entryAt p, none)], false, false⟩

omit [Host] in
theorem not_mapped_unmap (d : DataMem) (p : BitVec 64) : ¬ Mapped (Ent.apply d (unmapEnt p)) (entryAt p) 8 :=
  fun h ↦ by
    have h0 := h 0 (by decide)
    simp [Ent.apply, unmapEnt] at h0

/-- **A later job after `out`**: thread 0 at `out` at moment `0`, asleep there, its buffer holding a store that
unmaps the entry word; the run lets it land. The old `hmapEm` (over every moment) is false; the limited one (at the
moments of `WinHz … 0 0`, here moment `0` alone, the entry word mapped there) holds. -/
theorem after_out (p : BitVec 64) (out : Int64) (d : DataMem) (hd : Mapped d (entryAt p) 8) (g : G) (a : BitVec 64) :
    ∃ r : Run (arch lib Call Spawn),
      ¬ (∀ m, Mapped (r.s m).mem (entryAt p) 8) ∧
      ∀ m, WinHz lib Call Spawn r out 0 0 m → Mapped (r.s m).mem (entryAt p) 8 := by
  let S0 : Sys MachineState DataMem Ent G :=
    ⟨d, fun j ↦ if j = 0 then some ⟨⟨{}, out⟩, 0#64, .asleep a⟩ else none,
      fun j ↦ if j = 0 then [[unmapEnt p]] else [], g⟩
  refine ⟨flushRun S0 0 (unmapEnt p) (fun j t ht ↦ ?_) (fun j hj ↦ by simp [S0, hj]) rfl, fun h ↦ ?_,
    fun m hm ↦ ?_⟩
  · simp only [S0] at ht
    split at ht
    · cases ht; exact ⟨a, rfl⟩
    · cases ht
  · have := h 1
    rw [flushRun_s1] at this
    exact not_mapped_unmap d p this
  · rcases m with _ | m
    · exact hd
    · exact absurd rfl (hm.1 0 (Nat.le_refl 0) (Nat.succ_pos m) _ rfl)

/-- **A fatal end inside the window**: worker 1 asleep at a stop entry at moment `0` (thread 0 not there), its
buffer holding a store that unmaps the entry word. The old `hmapEm` is false; the limited one (no stop before the
moment: moment `0` alone) holds. -/
theorem after_stop (p : BitVec 64) (out : Int64) (d : DataMem) (hd : Mapped d (entryAt p) 8) (g : G) (a : BitVec 64)
    (s₀ : Nat) :
    ∃ r : Run (arch lib Call Spawn),
      ¬ (∀ m, Mapped (r.s m).mem (entryAt p) 8) ∧
      ∀ m, WinHz lib Call Spawn r out 0 s₀ m → Mapped (r.s m).mem (entryAt p) 8 := by
  let st : MachineState := ⟨{}, Kraken.label! (stopEntries.head (by decide))⟩
  have hst : AtStop st := ⟨_, List.head_mem _, rfl⟩
  let S0 : Sys MachineState DataMem Ent G :=
    ⟨d, fun j ↦ if j = 1 then some ⟨st, 0#64, .asleep a⟩ else none,
      fun j ↦ if j = 1 then [[unmapEnt p]] else [], g⟩
  refine ⟨flushRun S0 1 (unmapEnt p) (fun j t ht ↦ ?_) (fun j hj ↦ by simp [S0, hj]) rfl, fun h ↦ ?_,
    fun m hm ↦ ?_⟩
  · simp only [S0] at ht
    split at ht
    · cases ht; exact ⟨a, rfl⟩
    · cases ht
  · have := h 1
    rw [flushRun_s1] at this
    exact not_mapped_unmap d p this
  · rcases m with _ | m
    · exact hd
    · refine absurd ⟨0, Nat.le_refl 0, Nat.succ_pos m, fun hns ↦ hns 1 ⟨st, 0#64, .asleep a⟩ rfl ?_⟩ hm.2
      by_cases he : EndStop lib st
      · exact .inl he
      · exact .inr ⟨hst, he⟩

end

end ProverAsm.Threads.Pool.HorizonTests
