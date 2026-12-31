import ProverX64V3Clmul.Runtime.Threads.Design.X64
import Mathlib.Data.Finset.Card

/-!
# The pool's words and the balance of joins (threads, step 2, first part)

The words of the pool that the worker's loop and the sites read and write (`Pool.lean`'s offsets), each thread's
phase read off its state by a table (`phaseW`, a parameter here), and the key conjunct of the pool's invariant
(`THREADS-step2.lean.txt`): `Balance`, since the last opening the joins counted by the entry word are the workers'
exits counted by `exited` and the workers now joined. Joins are counted per JOIN, not per worker: a worker that
joined between the opening's store of `0` to the entry and the generation's bump may exit and join the same dispatch
again, so the entry word is not bounded by the workers.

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

/-! ## Phases -/

/-- **Where a worker is in its loop**; `seen`, its remembered generation. -/
inductive WPhase where
  /-- Compares the generation with `seen`. -/
  | spin (seen : Nat)
  /-- Marked parked (`xchgb 1`), not yet unmarked. -/
  | marked (seen : Nat)
  /-- Parking: from the parker's decrement to its wait. -/
  | parking (seen : Nat)
  /-- Has read the generation, tries the join (`lock cmpxchgq` on the entry word). -/
  | joining (seen : Nat)
  /-- Joined at the generation `g`: in `drain`, until its exit (`lock incq` of `exited`). -/
  | joined (g : Nat)
  /-- The start, the exits, `Thread::new`. -/
  | other

/-- Worker `i` of `S` is joined, at some generation. -/
def IsJoined (phaseW : MachineState → WPhase) {B : Type} (S : Sys MachineState DataMem B) (i : Nat) : Prop :=
  ∃ t g, S.thr i = some t ∧ phaseW t.st = .joined g

open Classical in
/-- The workers `1 ≤ i < T` that are joined. -/
noncomputable def joinedSet (phaseW : MachineState → WPhase) (T : Nat) {B : Type} (S : Sys MachineState DataMem B) :
    Finset Nat :=
  (Finset.range T).filter fun i ↦ 1 ≤ i ∧ IsJoined phaseW S i

/-- **The number of joined workers.** -/
noncomputable def joinedAny (phaseW : MachineState → WPhase) (T : Nat) {B : Type} (S : Sys MachineState DataMem B) :
    Nat :=
  (joinedSet phaseW T S).card

/-- **The balance of joins**: the joins the entry word counts are the exits and the workers now joined. -/
def Balance (phaseW : MachineState → WPhase) (T : Nat) (P : BitVec 64) {B : Type} (S : Sys MachineState DataMem B) :
    Prop :=
  joins (wordsAt S.mem P).entry = (wordsAt S.mem P).exited + joinedAny phaseW T S

section
variable {phaseW : MachineState → WPhase} {T : Nat} {P : BitVec 64} {B : Type} {S S' : Sys MachineState DataMem B}
  {i : Nat}

/-! ## Counting the joined workers -/

/-- A move that changes no worker's joined status keeps the count. -/
theorem joinedAny_same (h : ∀ j, IsJoined phaseW S' j ↔ IsJoined phaseW S j) :
    joinedAny phaseW T S' = joinedAny phaseW T S := by
  unfold joinedAny joinedSet
  congr 1
  ext j
  simp only [Finset.mem_filter, h]

/-- **A join adds one joined worker**: worker `i` was not joined and is, the others as they were. -/
theorem joinedAny_join (hi : 1 ≤ i) (hT : i < T) (h0 : ¬ IsJoined phaseW S i) (h1 : IsJoined phaseW S' i)
    (h : ∀ j, j ≠ i → (IsJoined phaseW S' j ↔ IsJoined phaseW S j)) :
    joinedAny phaseW T S' = joinedAny phaseW T S + 1 := by
  have e : joinedSet phaseW T S' = insert i (joinedSet phaseW T S) := by
    ext j
    simp only [joinedSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    by_cases hj : j = i
    · subst hj; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ ⟨hT, hi, h1⟩⟩
    · rw [h j hj]; exact ⟨.inr, fun h' ↦ h'.resolve_left hj⟩
  have hn : i ∉ joinedSet phaseW T S := by
    simp only [joinedSet, Finset.mem_filter]; exact fun h' ↦ h0 h'.2.2
  unfold joinedAny
  rw [e, Finset.card_insert_of_notMem hn]

/-- **An exit removes one joined worker**: worker `i` was joined and is not, the others as they were. -/
theorem joinedAny_exit (hi : 1 ≤ i) (hT : i < T) (h0 : IsJoined phaseW S i) (h1 : ¬ IsJoined phaseW S' i)
    (h : ∀ j, j ≠ i → (IsJoined phaseW S' j ↔ IsJoined phaseW S j)) :
    joinedAny phaseW T S = joinedAny phaseW T S' + 1 :=
  joinedAny_join hi hT h1 h0 fun j hj ↦ (h j hj).symm

/-! ## The balance -/

theorem joins_succ {e : Nat} (h : e + 1 < closedBit) : joins (e + 1) = joins e + 1 := by
  unfold joins
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

/-- **A successful join keeps the balance**: the entry word one more and below the closed bit, `exited` as it was,
worker `i` joined now. -/
theorem balance_join (hb : Balance phaseW T P S) (hi : 1 ≤ i) (hT : i < T) (h0 : ¬ IsJoined phaseW S i)
    (h1 : IsJoined phaseW S' i) (h : ∀ j, j ≠ i → (IsJoined phaseW S' j ↔ IsJoined phaseW S j))
    (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry + 1) (hc : (wordsAt S.mem P).entry + 1 < closedBit)
    (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited) : Balance phaseW T P S' := by
  unfold Balance at hb ⊢
  rw [he, joins_succ hc, hx, joinedAny_join hi hT h0 h1 h, hb]
  omega

/-- **An exit keeps the balance**: `exited` one more, the entry word as it was, worker `i` no longer joined. -/
theorem balance_exit (hb : Balance phaseW T P S) (hi : 1 ≤ i) (hT : i < T) (h0 : IsJoined phaseW S i)
    (h1 : ¬ IsJoined phaseW S' i) (h : ∀ j, j ≠ i → (IsJoined phaseW S' j ↔ IsJoined phaseW S j))
    (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry)
    (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited + 1) : Balance phaseW T P S' := by
  unfold Balance at hb ⊢
  have := joinedAny_exit hi hT h0 h1 h
  rw [he, hx, hb]
  omega

/-- **A move that changes neither word nor who is joined keeps the balance.** -/
theorem balance_same (hb : Balance phaseW T P S) (h : ∀ j, IsJoined phaseW S' j ↔ IsJoined phaseW S j)
    (he : (wordsAt S'.mem P).entry = (wordsAt S.mem P).entry)
    (hx : (wordsAt S'.mem P).exited = (wordsAt S.mem P).exited) : Balance phaseW T P S' := by
  unfold Balance at hb ⊢
  rw [he, hx, joinedAny_same h, hb]

/-- **At the end of a site's wait no worker is joined**: `exited` has reached the joins. -/
theorem site_quiet (hb : Balance phaseW T P S)
    (he : (wordsAt S.mem P).exited = joins (wordsAt S.mem P).entry) : joinedAny phaseW T S = 0 := by
  unfold Balance at hb
  omega

end

end ProverAsm.Threads.Pool
