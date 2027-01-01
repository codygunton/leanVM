import ProverX64V3Clmul.Runtime.Threads.Design.X64
import Mathlib.Data.Finset.Card

/-!
# The pool's words and the balance of joins (threads, step 2, first part)

The words of the pool that the worker's loop and the sites read and write (`Pool.lean`'s offsets), and the key
conjunct of the pool's invariant (`THREADS-step2.lean.txt`): `Balance`, since the last opening the joins counted by
the entry word are the workers' exits counted by `exited` and the workers now joined. Who is joined is a predicate
`J` on thread numbers, not a fact of a state: in a run it is the history status `JoinedH` (`Pool/Keeps.lean`), set by
the worker's successful join and cleared by its exit, so nothing about the places inside `drain` is needed. Each
move relates the status before (`J`) to the status after (`J'`). Joins are counted per JOIN, not per worker: a worker
that joined between the opening's store of `0` to the entry and the generation's bump may exit and join the same
dispatch again, so the entry word is not bounded by the workers alone.

- `joinedAny_join`, `joinedAny_exit`, `joinedAny_same`: a join adds one joined worker, an exit removes one, any other
  move of the threads keeps the count;
- `balance_join`, `balance_exit`, `balance_same`: so `Balance` survives a successful join (the entry word one more,
  its closed bit clear), an exit (`exited` one more) and every move that changes neither word nor the joined set;
- `site_quiet`: at the end of a site's wait (`exited` equal to the joins), no worker is joined.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-! ## The words -/

/-- **The pool's words** at `P` (`Pool.lean`'s offsets). -/
structure Words where
  /-- 0: the generation, bumped at each opening. -/
  gen : Nat
  /-- 128: the next task (`drain`'s counter). -/
  counter : Nat
  /-- 256: the joins since the last opening; bit 63 (`closedBit`) set from the close to the next opening. -/
  entry : Nat
  /-- 384: the workers' exits since the last opening. -/
  exited : Nat
  /-- 512, 520, 528: the job. -/
  jobData : Nat
  jobVt : Nat
  jobLen : Nat
  /-- 536 (32 bits): the dispatch lock. -/
  dispatch : Nat

/-- The closed bit of the entry word. -/
def closedBit : Nat := 2 ^ 63

/-- The joins an entry word counts. -/
def joins (e : Nat) : Nat := e % closedBit

/-- The entry word is closed: no join succeeds. -/
def Closed (e : Nat) : Prop := closedBit ≤ e

/-- The pool's words at `P` in the memory `m`. -/
def wordsAt (m : DataMem) (P : BitVec 64) : Words :=
  ⟨wordOf m P 8, wordOf m (P + 128#64) 8, wordOf m (P + 256#64) 8, wordOf m (P + 384#64) 8,
    wordOf m (P + 512#64) 8, wordOf m (P + 520#64) 8, wordOf m (P + 528#64) 8, wordOf m (P + 536#64) 4⟩

/-! ## The joined workers -/

open Classical in
/-- The workers `1 ≤ i < T` that are joined (`J`). -/
noncomputable def joinedSet (J : Nat → Prop) (T : Nat) : Finset Nat :=
  (Finset.range T).filter fun i ↦ 1 ≤ i ∧ J i

/-- **The number of joined workers.** -/
noncomputable def joinedAny (J : Nat → Prop) (T : Nat) : Nat :=
  (joinedSet J T).card

/-- **The balance of joins**: the joins the entry word counts are the exits and the workers now joined. -/
def Balance (J : Nat → Prop) (T : Nat) (P : BitVec 64) {B G : Type} (S : Sys MachineState DataMem B G) : Prop :=
  joins (wordsAt S.mem P).entry = (wordsAt S.mem P).exited + joinedAny J T

section
variable {J J' : Nat → Prop} {T : Nat} {P : BitVec 64} {B G : Type} {S S' : Sys MachineState DataMem B G} {i : Nat}

/-! ## Counting the joined workers -/

/-- A move that changes no worker's joined status keeps the count (thread 0's is not counted). -/
theorem joinedAny_same (h : ∀ j, 1 ≤ j → (J' j ↔ J j)) : joinedAny J' T = joinedAny J T := by
  unfold joinedAny joinedSet
  congr 1
  ext j
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (h j h1).1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (h j h1).2 h2⟩⟩

/-- **A join adds one joined worker**: worker `i` was not joined and is, the others as they were. -/
theorem joinedAny_join (hi : 1 ≤ i) (hT : i < T) (h0 : ¬ J i) (h1 : J' i) (h : ∀ j, j ≠ i → (J' j ↔ J j)) :
    joinedAny J' T = joinedAny J T + 1 := by
  have e : joinedSet J' T = insert i (joinedSet J T) := by
    ext j
    simp only [joinedSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    by_cases hj : j = i
    · subst hj; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨hT, hi, h1⟩⟩
    · rw [h j hj]; exact ⟨.inr, fun h' ↦ h'.resolve_left hj⟩
  have hn : i ∉ joinedSet J T := by
    simp only [joinedSet, Finset.mem_filter]; exact fun h' ↦ h0 h'.2.2
  unfold joinedAny
  rw [e, Finset.card_insert_of_notMem hn]

/-- **An exit removes one joined worker**: worker `i` was joined and is not, the others as they were. -/
theorem joinedAny_exit (hi : 1 ≤ i) (hT : i < T) (h0 : J i) (h1 : ¬ J' i) (h : ∀ j, j ≠ i → (J' j ↔ J j)) :
    joinedAny J T = joinedAny J' T + 1 :=
  joinedAny_join hi hT h1 h0 fun j hj ↦ (h j hj).symm

/-! ## The balance -/

theorem joins_succ {e : Nat} (h : e + 1 < closedBit) : joins (e + 1) = joins e + 1 := by
  unfold joins
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

/-- **A successful join keeps the balance**: the entry word one more and below the closed bit, `exited` as it was,
worker `i` joined now. -/
theorem balance_join (hb : Balance J T P S) (hi : 1 ≤ i) (hT : i < T) (h0 : ¬ J i) (h1 : J' i)
    (h : ∀ j, j ≠ i → (J' j ↔ J j)) (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry + 1)
    (hc : (wordsAt S.mem P).entry + 1 < closedBit) (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited) :
    Balance J' T P S' := by
  unfold Balance at hb ⊢
  rw [he, joins_succ hc, hx, joinedAny_join hi hT h0 h1 h, hb]
  omega

/-- **An exit keeps the balance**: `exited` one more, the entry word as it was, worker `i` no longer joined. -/
theorem balance_exit (hb : Balance J T P S) (hi : 1 ≤ i) (hT : i < T) (h0 : J i) (h1 : ¬ J' i)
    (h : ∀ j, j ≠ i → (J' j ↔ J j)) (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry)
    (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited + 1) : Balance J' T P S' := by
  unfold Balance at hb ⊢
  have := joinedAny_exit hi hT h0 h1 h
  rw [he, hx, hb]
  omega

/-- **A move that changes neither word nor who is joined keeps the balance.** -/
theorem balance_same (hb : Balance J T P S) (h : ∀ j, 1 ≤ j → (J' j ↔ J j))
    (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry)
    (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited) : Balance J' T P S' := by
  unfold Balance at hb ⊢
  rw [he, hx, joinedAny_same h, hb]

/-- **At the end of a site's wait no worker is joined**: `exited` has reached the joins. -/
theorem site_quiet (hb : Balance J T P S)
    (he : (wordsAt S.mem P).exited = joins (wordsAt S.mem P).entry) : joinedAny J T = 0 := by
  unfold Balance at hb
  omega

end

end ProverAsm.Threads.Pool
