module

public import Bridge.ProverAsm.Statement.Runtime.Machine

/-! # The pool's counter does not wrap

The arithmetic behind `CounterRoom`. A run of the counter is a list of atomic fetches: worker `w` adds `b`, chosen from the value it loaded,
at a moment when the counter may already be higher (`drain`, `crates/prover/parallel/src/lib.rs`: `Relaxed` load, then `fetch_add`). A
worker that knows the counter at or past `n` makes no other. Then the counter stays at most `n + max T (n / 4)`. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The tasks that one fetch takes when `r` are left (`batch_size`). -/
def fetchSize (T r : Nat) : Nat := max 1 (min (r / (4 * T)) 4096)

theorem fetchSize_le {T n r : Nat} (hr : r ≤ n) : fetchSize T r ≤ max 1 (n / (4 * T)) := by
  have := Nat.div_le_div_right (c := 4 * T) hr
  unfold fetchSize
  omega

/-- `T` fetches of the largest size. -/
theorem mul_fetch_le (T n : Nat) : T * max 1 (n / (4 * T)) ≤ max T (n / 4) := by
  rcases Nat.le_total 1 (n / (4 * T)) with h | h
  · rw [Nat.max_eq_right h]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm 4 T, ← Nat.mul_right_comm, Nat.mul_comm (T * 4)]
    exact Nat.div_mul_le_self n (T * 4)
  · rw [Nat.max_eq_left h, Nat.mul_one]
    exact Nat.le_max_left _ _

/-- `f` with `x` at `w`. -/
def seenSet (f : Nat → Nat) (w x : Nat) (v : Nat) : Nat := if v = w then x else f v

theorem seenSet_ne {f : Nat → Nat} {w x v : Nat} (h : v ≠ w) : seenSet f w x v = f v := ite_eq_right h
theorem seenSet_eq {f : Nat → Nat} {w x : Nat} : seenSet f w x w = x := ite_eq_left rfl

/-- **The runs of the counter**, from `c`, among `T` workers, for `n` tasks: `v` is its value, and `seen w` the last value of it that
worker `w` knows. A worker loads any value `o` that is not older than the one it knows (a `Relaxed` load may be stale, but not older
than the worker's own last access), stops if `o` is at or past `n`, and else fetches the size for `n - o` tasks, whatever the counter
is by then; it then knows the new value. -/
inductive CounterRun (T n c : Nat) : Nat → (Nat → Nat) → Prop
  | start : CounterRun T n c c fun _ ↦ c
  | fetch {v : Nat} {seen : Nat → Nat} {w o : Nat} (h : CounterRun T n c v seen) (hw : w < T) (ho : seen w ≤ o) (hn : o < n) :
    CounterRun T n c (v + fetchSize T (n - o)) (seenSet seen w (v + fetchSize T (n - o)))

/-- The workers below `T` that know no value at or past `n`: only these fetch again. -/
def openers (n : Nat) (seen : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => openers n seen T + if seen T < n then 1 else 0

theorem openers_le (n : Nat) (seen : Nat → Nat) : ∀ T, openers n seen T ≤ T
  | 0 => Nat.le_refl 0
  | T + 1 => by have := openers_le n seen T; unfold openers; split <;> omega

theorem openers_same {n x w : Nat} {seen : Nat → Nat} : ∀ {T : Nat}, T ≤ w → openers n (seenSet seen w x) T = openers n seen T
  | 0, _ => rfl
  | T + 1, h => by
    unfold openers
    rw [openers_same (by omega), seenSet_ne (by omega)]

/-- A worker that learns a value at or past `n` fetches no more. -/
theorem openers_set {n x w : Nat} {seen : Nat → Nat} (hs : seen w < n) (hx : n ≤ x) :
    ∀ {T : Nat}, w < T → openers n (seenSet seen w x) T + 1 = openers n seen T
  | T + 1, h => by
    unfold openers
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h1 | rfl
    · have := openers_set hs hx h1
      rw [seenSet_ne (by omega)]
      omega
    · rw [openers_same (Nat.le_refl _), seenSet_eq, ite_eq_left hs, ite_eq_right (by omega)]

/-- **The counter stays at most `n + max T (n / 4)`.** -/
theorem CounterRun.le {T n c v : Nat} {seen : Nat → Nat} (hc : c ≤ n) (h : CounterRun T n c v seen) :
    v ≤ n + max T (n / 4) := by
  have key : v ≤ n ∨ v + openers n seen T * max 1 (n / (4 * T)) ≤ n + T * max 1 (n / (4 * T)) := by
    induction h with
    | start => exact .inl hc
    | @fetch v seen w o h hw ho hn ih =>
      have hb : fetchSize T (n - o) ≤ max 1 (n / (4 * T)) := fetchSize_le (Nat.sub_le n o)
      rcases Nat.lt_or_ge n (v + fetchSize T (n - o)) with h1 | h1
      · have h2 := openers_set (T := T) (Nat.lt_of_le_of_lt ho hn) (Nat.le_of_lt h1) hw
        have h3 := openers_le n seen T
        generalize openers n (seenSet seen w (v + fetchSize T (n - o))) T = k at h2 ⊢
        generalize max 1 (n / (4 * T)) = B at hb ih ⊢
        have h4 : k * B + B = openers n seen T * B := by rw [← h2, Nat.add_mul, Nat.one_mul]
        have h5 : openers n seen T * B ≤ T * B := Nat.mul_le_mul_right B h3
        omega
      · exact .inl h1
  have h5 := mul_fetch_le T n
  omega

/-- **Under `CounterRoom` no fetch wraps**, so the ranges that the workers take from the counter are apart. -/
theorem CounterRoom.noWrap {T n c v : Nat} {seen : Nat → Nat} (h : CounterRoom T n c) (hr : CounterRun T n c v seen) :
    v < 2 ^ 64 := Nat.lt_of_le_of_lt (hr.le h.1) h.2

/-- `CounterRoom` at each pinned site: a slice of `T` workers' records of `workerBytes` that does not wrap bounds `T`. -/
theorem CounterRoom.of_live {T n c : Nat} {wp : BitVec 64} (hc : c ≤ n) (hn : n ≤ 2 ^ 62) (hw : NoWrap wp (workerBytes * T)) :
    CounterRoom T n c := by
  refine ⟨hc, ?_⟩
  unfold NoWrap workerBytes at hw
  have := wp.isLt
  omega

end

end ProverAsm.Runtime
