import ProverX64V3Clmul.Runtime.Threads.Design.Run
import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverX64V3Clmul.Runtime.Threads.Spans

/-!
# Sanity checks of the run relation, on toy machines (DESIGN DRAFT)

The toy machine `toy` has a program counter and one register per thread, and a memory of numbers; its step is a
function, and every step drains (`Arch.direct`), so its runs are those of the interleaving: buffers stay empty
(`sc_buf`). Checked here:

1. An example run of two threads (`atomic_run`).
2. A double claim: a pool whose claim is a load and a store has a run in which two threads take the same task
   (`racy_double`); one whose claim is one atomic add never does (`atomic_tiles`).
3. A lost wake-up: a worker that sleeps without saying so first, and a dispatcher that wakes only a worker that
   said so, has a FAIR run in which the worker sleeps for ever after the new generation (`wrong_loses`); the
   pool's protocol (say so, check the generation, sleep on the word; the dispatcher bumps the generation, sets
   the word and wakes) never leaves a worker asleep once the dispatcher is done (`right_keeps`). The second
   needs the futex's two promises: the comparison and the sleep are one step, and a wake reaches a sleeper on the
   queue or finds it off the queue, where it reads the word again. A wake can reach nobody
   (`wake_reaches_nobody`), yet no waiter is lost when the word changed before the wake (`wake_not_lost`); and a
   pool that changes the word but forgets the wake has a fair run in which the worker sleeps for ever
   (`forgot_sleeps`): the model does not hide that fault.
4. A worker joins one dispatch twice (`double_join`).

The machine `Tso.tso` buffers its plain stores (section 6):

6. The store-buffer test: two threads each store, then load the other's word, and both read the old value
   (`sb_both_old`).
7. A silent store, which writes a byte's own value, is buffered and lands over another thread's later locked write
   (`silent_lands`); on x86-64 a step's entries name every byte of its write spans, whatever the values
   (`entries_bytes`).
8. A wrong pool that the interleaving accepts and the buffers refuse: a dispatcher that closes the entry by a plain
   store and then reads the joined count, against a worker that joins by a plain store and then reads the entry
   (Dekker's handshake without a fence). With every step draining no run ends with the dispatcher done while the
   worker is inside (`dekker_sc`); with buffers one does (`dekker_tso`).
-/

namespace ProverAsm.Threads.Toy

open ProverAsm.Threads

abbrev Mem := BitVec 64 → Nat
/-- A toy thread: its program counter and one register. -/
abbrev Loc := Nat × Nat

def upd (m : Mem) (a : BitVec 64) (v : Nat) : Mem := fun b ↦ if b = a then v else m b

theorem upd_self {m : Mem} {a : BitVec 64} {v : Nat} : upd m a v a = v := by simp [upd]
theorem upd_other {m : Mem} {a b : BitVec 64} {v : Nat} (h : b ≠ a) : upd m a v b = m b := by simp [upd, h]

/-- An entry of the toy machine: the memory it leaves. -/
abbrev E := Mem → Mem

/-- The toy machine of the program `prog`, with futex waits at `wait` and wakes at `wake`; every step drains. -/
def toy (prog : Loc × Mem → Option (Loc × Mem)) (wait : Loc → Option (BitVec 64 × Nat))
    (wake : Loc → Option (BitVec 64 × Nat)) : Arch Loc Mem E Unit where
  apply m e := e m
  pass _ _ := False
  step _ _ s P := ∃ s', prog s = some s' ∧ P () (s'.1, [fun _ ↦ s'.2])
  ready _ _ := True
  direct _ := True
  wait := wait
  wake := wake
  word m a := m a
  spawn _ _ _ _ _ _ := False
  now _ _ _ := false
  gives _ _ _ := False

variable {p : Loc × Mem → Option (Loc × Mem)} {w : Loc → Option (BitVec 64 × Nat)}
  {k : Loc → Option (BitVec 64 × Nat)}

theorem moves_of {tb : BitVec 64} {s : Loc × Mem} {l : Loc} {m : Mem} (h : p s = some (l, m)) :
    Moves (toy p w k) tb () s () (l, [fun _ ↦ m]) :=
  ⟨⟨_, h, trivial⟩, fun P ⟨x, hx, hP⟩ ↦ by rw [h] at hx; cases hx; exact hP⟩

theorem moves_toy {tb : BitVec 64} {s : Loc × Mem} {l : Loc} {es : List E} {m : Mem}
    (h : Moves (toy p w k) tb () s () (l, es)) (hv : (toy p w k).view s.2 es = m) : p s = some (l, m) := by
  obtain ⟨⟨s', hs, -⟩, h2⟩ := h
  obtain ⟨rfl, rfl⟩ : l = s'.1 ∧ es = [fun _ ↦ s'.2] := h2 (fun _ x ↦ x.1 = s'.1 ∧ x.2 = [fun _ ↦ s'.2]) ⟨s', hs, rfl, rfl⟩
  subst hv
  exact hs

/-- Two threads, numbers `0` and `1`, at `d` and `x`, the memory all zero, the buffers empty. -/
def start (d x : Loc) : Sys Loc Mem E Unit :=
  ⟨fun _ ↦ 0, fun j ↦ if j = 0 then some ⟨d, 0, .run⟩ else if j = 1 then some ⟨x, 1, .run⟩ else none, fun _ ↦ [], ()⟩

theorem exec_toy {S : Sys Loc Mem E Unit} {i : Nat} {t : Thr Loc} {l : Loc} {m : Mem} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hk : k t.st = none) (hw : w t.st = none) (hp : p (t.st, S.mem) = some (l, m))
    (hb : S.buf i = [] := by first | rfl | simp [Sys.set, start]) :
    Step (toy p w k) i S (S.set i { t with st := l } m [] ()) :=
  .execD ht hr hk (by intro a v h; simp [toy, hw] at h) hb trivial (moves_of hp) rfl

/-- **The toy machine's buffers stay empty.** -/
theorem sc_buf {S S' : Sys Loc Mem E Unit} {i : Nat} (hs : Step (toy p w k) i S S') (hb : ∀ j, S.buf j = []) :
    ∀ j, S'.buf j = [] := by
  cases hs with
  | exec _ _ _ _ _ hd _ _ => exact absurd trivial hd
  | spawn _ _ _ _ _ hs => exact hs.elim
  | spurious => intro j; simp only [Sys.set]; split <;> simp [hb]
  | wake => exact hb
  | _ => intro j; simp only [Sys.set]; split <;> simp [hb]

/-- Nothing flushes from empty buffers. -/
theorem no_flush {L M B G : Type} {A : Arch L M B G} {S S' : Sys L M B G} {i : Nat} (hb : ∀ j, S.buf j = []) :
    ¬ Flush A i S S' := by
  rintro (h | ⟨_, _, h, -, -⟩)
  · exact h (hb i)
  · rw [hb i] at h; simp at h

/-- In a run of the toy machine the buffers stay empty. -/
theorem reach_empty {S0 S : Sys Loc Mem E Unit} (h : Reach (toy p w k) S0 S) (h0 : ∀ j, S0.buf j = []) :
    ∀ j, S.buf j = [] := by
  induction h with
  | refl => exact h0
  | tail _ _ hs ih => exact sc_buf hs ih
  | flush _ _ hf ih => exact absurd hf (no_flush ih)

/-! ## 1, 2: claims -/

def ctr : BitVec 64 := 0

/-- A claim by one atomic add (`lock xadd`): the register gets the task. -/
def claimAtomic : Loc × Mem → Option (Loc × Mem)
  | ((0, _), m) => some ((1, m ctr), upd m ctr (m ctr + 1))
  | _ => none

/-- A claim by a load and a store. -/
def claimRacy : Loc × Mem → Option (Loc × Mem)
  | ((0, _), m) => some ((1, m ctr), m)
  | ((1, r), m) => some ((2, r), upd m ctr (r + 1))
  | _ => none

/-- **An example run of two threads**: each claims once, thread 1 first; they get tasks `1` and `0`. -/
theorem atomic_run : ∃ S, Reach (toy claimAtomic (fun _ ↦ none) (fun _ ↦ none)) (start (0, 0) (0, 0)) S ∧
    S.thr 0 = some ⟨(1, 1), 0, .run⟩ ∧ S.thr 1 = some ⟨(1, 0), 1, .run⟩ ∧ S.mem ctr = 2 :=
  ⟨_, .tail 0 (.tail 1 (.refl _) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl), rfl, rfl, rfl⟩

/-- **A wrong pool takes a task twice**: both threads load `0` before either stores. -/
theorem racy_double : ∃ S, Reach (toy claimRacy (fun _ ↦ none) (fun _ ↦ none)) (start (0, 0) (0, 0)) S ∧
    S.thr 0 = some ⟨(2, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(2, 0), 1, .run⟩ :=
  ⟨_, .tail 1 (.tail 0 (.tail 1 (.tail 0 (.refl _) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl))
    (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl), rfl, rfl⟩

/-- What the threads at `a`, `b` and the counter `c` may be: each claimed at most once, the claims below the
counter and apart. -/
def GoodC (a b : Loc) (c : Nat) : Prop :=
  a.1 ≤ 1 ∧ b.1 ≤ 1 ∧ c = a.1 + b.1 ∧ (a.1 = 1 → a.2 < c) ∧ (b.1 = 1 → b.2 < c) ∧
    (a.1 = 1 → b.1 = 1 → a.2 ≠ b.2)

def InvC (S : Sys Loc Mem E Unit) : Prop :=
  ∃ a b, S.thr 0 = some ⟨a, 0, .run⟩ ∧ S.thr 1 = some ⟨b, 1, .run⟩ ∧ (∀ j, 2 ≤ j → S.thr j = none) ∧
    GoodC a b (S.mem ctr)

theorem invC_step {S S' : Sys Loc Mem E Unit} {i : Nat} (h : InvC S)
    (hs : Step (toy claimAtomic (fun _ ↦ none) (fun _ ↦ none)) i S S') : InvC S' := by
  obtain ⟨a, b, h0, h1, hn, hG⟩ := h
  have hi : ∀ t, S.thr i = some t → (i = 0 ∧ t = ⟨a, 0, .run⟩) ∨ (i = 1 ∧ t = ⟨b, 1, .run⟩) := by
    intro t ht
    rcases i with _ | _ | i
    · rw [h0] at ht; cases ht; exact .inl ⟨rfl, rfl⟩
    · rw [h1] at ht; cases ht; exact .inr ⟨rfl, rfl⟩
    · rw [hn _ (by omega)] at ht; cases ht
  cases hs with
  | exec _ _ _ _ _ hd _ _ => exact absurd trivial hd
  | execD ht _ _ _ _ _ hm hv =>
    have hm := moves_toy hm hv
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a1, a2⟩ := a
      rcases a1 with _ | a1
      · simp only [claimAtomic, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨(1, S.mem ctr), b, by simp [Sys.set], by simp [Sys.set, h1], fun j hj ↦ ?_, ?_⟩
        · simp [Sys.set, show j ≠ 0 by omega, hn j hj]
        · simp only [GoodC, Sys.set, upd_self] at hG ⊢
          omega
      · simp [claimAtomic] at hm
    · obtain ⟨b1, b2⟩ := b
      rcases b1 with _ | b1
      · simp only [claimAtomic, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨a, (1, S.mem ctr), by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ ?_, ?_⟩
        · simp [Sys.set, show j ≠ 1 by omega, hn j hj]
        · simp only [GoodC, Sys.set, upd_self] at hG ⊢
          omega
      · simp [claimAtomic] at hm
  | sleep _ _ _ hw => simp [toy] at hw
  | wake _ _ _ _ _ hk => simp [toy] at hk
  | spurious ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | resume ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | spawn _ _ _ _ _ hs => exact hs.elim

/-- **The atomic claim tiles**: two threads that have claimed hold different tasks, in every reachable state. -/
theorem atomic_tiles {S : Sys Loc Mem E Unit} (h : Reach (toy claimAtomic (fun _ ↦ none) (fun _ ↦ none))
    (start (0, 0) (0, 0)) S) : ∀ r0 r1, S.thr 0 = some ⟨(1, r0), 0, .run⟩ → S.thr 1 = some ⟨(1, r1), 1, .run⟩ →
    r0 ≠ r1 := by
  have : InvC S ∧ ∀ j, S.buf j = [] := by
    induction h with
    | refl => exact ⟨⟨(0, 0), (0, 0), rfl, rfl, fun j hj ↦ by simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega], by simp [GoodC, start]⟩, fun _ ↦ rfl⟩
    | tail _ _ hs ih => exact ⟨invC_step ih.1 hs, sc_buf hs ih.2⟩
    | flush _ _ hf ih => exact absurd hf (no_flush ih.2)
  obtain ⟨⟨a, b, h0, h1, -, hG⟩, -⟩ := this
  intro r0 r1 e0 e1
  rw [h0] at e0; rw [h1] at e1
  cases e0; cases e1
  exact hG.2.2.2.2.2 rfl rfl

/-! ## 3: the wake-up -/

def pk : BitVec 64 := 1
def gen : BitVec 64 := 2
def flag : BitVec 64 := 3

/-- A wrong pool. Dispatcher: `0` bump the generation, `1` wake only if the worker said that it sleeps, `2` set
the word and wake, `3` done. Worker: `10` check the generation, `11` sleep on the word while it is `0`, `13`
joined. The worker never says that it sleeps. -/
def wrongProg : Loc × Mem → Option (Loc × Mem)
  | ((0, r), m) => some ((1, r), upd m gen 1)
  | ((1, r), m) => some ((if m flag = 1 then 2 else 3, r), m)
  | ((2, r), m) => some ((3, r), upd m pk 1)
  | ((10, r), m) => some ((if m gen ≠ 0 then 13 else 11, r), m)
  | ((11, r), m) => some ((10, r), m)
  | _ => none

def wrongWait : Loc → Option (BitVec 64 × Nat)
  | (11, _) => some (pk, 0)
  | _ => none

/-- The futex wake, in both pools: of one sleeper. -/
def wakeAt2 : Loc → Option (BitVec 64 × Nat)
  | (2, _) => some (pk, 1)
  | _ => none

theorem not_enabled {S : Sys Loc Mem E Unit} {i : Nat} {t : Thr Loc} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hp : p (t.st, S.mem) = none) (hw : w t.st = none) (hk : k t.st = none) : ¬ Enabled (toy p w k) i S := by
  rintro ⟨t', ht', -, S', hs⟩
  rw [ht] at ht'; cases ht'
  cases hs with
  | exec _ _ _ _ _ hd _ _ => exact absurd trivial hd
  | execD ht' _ _ _ _ _ hm hv => rw [ht] at ht'; cases ht'; have := moves_toy hm hv; rw [hp] at this; cases this
  | sleep ht' _ _ hw' => rw [ht] at ht'; cases ht'; simp [toy, hw] at hw'
  | wake _ _ ht' _ _ hk' => rw [ht] at ht'; cases ht'; simp [toy, hk] at hk'
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ _ _ _ _ hs => exact hs.elim

/-- **The wrong pool loses a wake-up**: from the start there is a fair run in which, for ever, the generation is
new and the worker sleeps. The worker checks the generation (`0`) and sleeps; the dispatcher bumps it, sees no
sleeper announced, and is done. -/
theorem wrong_loses : ∃ r : Run (toy wrongProg wrongWait wakeAt2), r.Fair ∧
    Reach (toy wrongProg wrongWait wakeAt2) (start (0, 0) (10, 0)) (r.s 0) ∧
    ∀ n, (r.s n).mem gen = 1 ∧ (r.s n).Asleep pk 1 := by
  have R := Reach.tail 0 (Reach.tail 0 (Reach.tail 1 (Reach.tail 1 (.refl (start (0, 0) (10, 0)))
    (exec_toy (p := wrongProg) (w := wrongWait) (k := wakeAt2) rfl rfl rfl rfl rfl))
    (Step.sleep rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)
  have hb := reach_empty R fun _ ↦ rfl
  refine ⟨⟨fun _ ↦ _, fun _ ↦ 0, fun _ ↦ .inr (.inr ⟨fun i ↦ ?_, hb, rfl⟩)⟩,
    ⟨fun i n ↦ ⟨n, Nat.le_refl n, .inr ?_⟩, fun i n h ↦ absurd (hb i) h⟩, R, fun _ ↦ ⟨rfl, _, rfl, rfl⟩⟩ <;>
  · rcases i with _ | _ | i
    · exact not_enabled rfl rfl rfl rfl rfl
    · rintro ⟨t, ht, ha, -⟩; cases ht; exact ha pk rfl
    · rintro ⟨t, ht, -⟩; simp [Sys.set, start] at ht

/-- The pool's protocol. Dispatcher as above, but done at `4` after a wake. Worker: `10` say that it may sleep,
`11` check the generation, `12` sleep on the word while it is `0`, then check again, `13` joined. -/
def rightProg : Loc × Mem → Option (Loc × Mem)
  | ((0, r), m) => some ((1, r), upd m gen 1)
  | ((1, r), m) => some ((if m flag = 1 then 2 else 3, r), m)
  | ((2, r), m) => some ((4, r), upd m pk 1)
  | ((10, r), m) => some ((11, r), upd m flag 1)
  | ((11, r), m) => some ((if m gen ≠ 0 then 13 else 12, r), m)
  | ((12, r), m) => some ((11, r), m)
  | _ => none

def rightWait : Loc → Option (BitVec 64 × Nat)
  | (12, _) => some (pk, 0)
  | _ => none

/-- The states of the pool's protocol, dispatcher at `d`, worker at `x` in mode `md`, the generation `g`, the
worker's flag `f` and the word `q`. -/
def GoodW (d x : Nat) (md : Mode) (g f q : Nat) : Prop :=
  d ≤ 4 ∧ 10 ≤ x ∧ x ≤ 13 ∧ g = (if d = 0 then 0 else 1) ∧ f = (if x = 10 then 0 else 1) ∧
    q = (if d = 4 then 1 else 0) ∧ (md ≠ .run → x = 12) ∧ (∀ a, md = .asleep a → a = pk ∧ d ≤ 2) ∧
    (d = 3 → x ≠ 12)

def InvW (S : Sys Loc Mem E Unit) : Prop :=
  ∃ d x md, S.thr 0 = some ⟨(d, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(x, 0), 1, md⟩ ∧
    (∀ j, 2 ≤ j → S.thr j = none) ∧ GoodW d x md (S.mem gen) (S.mem flag) (S.mem pk)


theorem rightWait_eq {l : Loc} {q : BitVec 64 × Nat} (h : rightWait l = some q) : l.1 = 12 ∧ q = (pk, 0) := by
  unfold rightWait at h; split at h <;> simp_all

theorem wakeAt2_eq {l : Loc} {a : BitVec 64} {n : Nat} (h : wakeAt2 l = some (a, n)) : l.1 = 2 ∧ a = pk ∧ n = 1 := by
  unfold wakeAt2 at h; split at h <;> simp_all

theorem invW_step {S S' : Sys Loc Mem E Unit} {i : Nat} (h : InvW S) (hs : Step (toy rightProg rightWait wakeAt2) i S S') :
    InvW S' := by
  obtain ⟨d, x, md, h0, h1, hn, hd, hx1, hx2, hg, hf, hq, hmd, has, h3⟩ := h
  have hi : ∀ t, S.thr i = some t → (i = 0 ∧ t = ⟨(d, 0), 0, .run⟩) ∨ (i = 1 ∧ t = ⟨(x, 0), 1, md⟩) := by
    intro t ht
    rcases i with _ | _ | i
    · rw [h0] at ht; cases ht; exact .inl ⟨rfl, rfl⟩
    · rw [h1] at ht; cases ht; exact .inr ⟨rfl, rfl⟩
    · rw [hn _ (by omega)] at ht; cases ht
  have n0 : ∀ j, 2 ≤ j → j ≠ 0 := fun j hj ↦ by omega
  have n1 : ∀ j, 2 ≤ j → j ≠ 1 := fun j hj ↦ by omega
  have gf : flag ≠ gen := by decide
  have gp : pk ≠ gen := by decide
  have fg : gen ≠ flag := by decide
  have fp : pk ≠ flag := by decide
  have pg : gen ≠ pk := by decide
  have pf : flag ≠ pk := by decide
  cases hs with
  | exec _ _ _ _ _ hd _ _ => exact absurd trivial hd
  | execD ht hr hk hw _ _ hm hv =>
    have hm := moves_toy hm hv
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl | rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      · simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨1, x, md, by simp [Sys.set], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, n0 j hj, hn j hj], ?_⟩
        simp only [Sys.set, upd_self, upd_other gf, upd_other gp]
        refine ⟨by omega, hx1, hx2, rfl, hf, by simp at hq ⊢; exact hq, hmd, fun a ha ↦ ⟨(has a ha).1, by omega⟩,
          by omega⟩
      · simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        by_cases hfl : S.mem flag = 1
        · refine ⟨2, x, md, by simp [Sys.set, hfl], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, n0 j hj, hn j hj], ?_⟩
          refine ⟨by omega, hx1, hx2, by simp at hg ⊢; exact hg, hf, by simp at hq ⊢; exact hq, hmd,
            fun a ha ↦ ⟨(has a ha).1, by omega⟩, by omega⟩
        · have hx : x = 10 := by
            by_cases hx : x = 10
            · exact hx
            · simp [hx] at hf; exact absurd hf hfl
          subst hx
          refine ⟨3, 10, md, by simp [Sys.set, hfl], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, n0 j hj, hn j hj], ?_⟩
          refine ⟨by omega, hx1, hx2, by simp at hg ⊢; exact hg, hf, by simp at hq ⊢; exact hq, hmd,
            fun a ha ↦ absurd (hmd (by rw [ha]; simp)) (by omega), by omega⟩
      · simp [toy, wakeAt2] at hk
      · simp [rightProg] at hm
      · simp [rightProg] at hm
    · have hr' : md = .run := hr
      subst hr'
      obtain rfl | rfl | rfl | rfl : x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 := by omega
      · simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨d, 11, .run, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
        simp only [Sys.set, upd_self, upd_other fg, upd_other fp]
        exact ⟨hd, by omega, by omega, hg, rfl, hq, by simp, by simp, by omega⟩
      · simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        by_cases hgn : S.mem gen = 0
        · refine ⟨d, 12, .run, by simp [Sys.set, h0], by simp [Sys.set, hgn], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
          refine ⟨hd, by omega, by omega, hg, by simp at hf ⊢; exact hf, hq, by simp, by simp, ?_⟩
          intro hd3; subst hd3; simp at hg; omega
        · refine ⟨d, 13, .run, by simp [Sys.set, h0], by simp [Sys.set, hgn], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
          exact ⟨hd, by omega, by omega, hg, by simp at hf ⊢; exact hf, hq, by simp, by simp, by omega⟩
      · have hq1 : S.mem pk ≠ 0 := hw pk 0 rfl
        simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hd4 : d = 4 := by
          by_cases hd4 : d = 4
          · exact hd4
          · simp [hd4] at hq; exact absurd hq hq1
        refine ⟨d, 11, .run, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
        exact ⟨hd, by omega, by omega, hg, by simp at hf ⊢; exact hf, hq, by simp, by simp, by omega⟩
      · simp [rightProg] at hm
  | sleep ht hr _ hw hv =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := (rightWait_eq hw).1; simp at this; omega
    · have hr' : md = .run := hr
      subst hr'
      obtain ⟨hx12, hq0⟩ := rightWait_eq hw
      simp only [Prod.mk.injEq] at hq0
      obtain ⟨rfl, rfl⟩ := hq0
      simp only at hx12
      subst hx12
      refine ⟨d, 12, .asleep pk, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
      have hv : S.mem pk = 0 := hv
      have : d ≠ 4 := by intro hd4; simp [hd4, hv] at hq
      have : d ≠ 3 := fun hd3 ↦ h3 hd3 rfl
      exact ⟨hd, hx1, hx2, hg, hf, hq, fun _ ↦ rfl, fun a ha ↦ (by cases ha; exact ⟨rfl, by omega⟩), h3⟩
  | @wake t a n g l es m W R instW instR ht hr _ hk hm hv hW hR hne =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hd2, rfl, rfl⟩ := wakeAt2_eq hk
      simp only at hd2
      subst hd2
      have hm := moves_toy hm hv
      simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hW1 : (∃ a, md = .asleep a) → ¬ R 1 → W 1 := by
        rintro ⟨a, ha⟩ hR1
        obtain ⟨j, hj⟩ := wake_one hne ⟨1, ⟨_, h1, by rw [ha, (has a ha).1]⟩, hR1⟩
        rcases j with _ | _ | j
        · obtain ⟨t, htj, htm⟩ := hW 0 hj
          rw [h0] at htj; cases htj; cases htm
        · exact hj
        · obtain ⟨t, htj, -⟩ := hW _ hj
          rw [hn _ (by omega)] at htj; cases htj
      refine ⟨4, x, if W 1 then .woken else if R 1 then .run else md, by simp, ?_,
        fun j hj ↦ by simp [n0 j hj, hn j hj], ?_⟩
      · by_cases h : W 1 <;> by_cases h' : R 1 <;> simp [h, h', h1]
      · simp only [upd_self]
        refine ⟨by omega, hx1, hx2, by simp at hg ⊢; exact hg, hf, by simp, ?_, ?_, by simp⟩
        · by_cases h : W 1
          · intro _
            obtain ⟨t, ht1, ht2⟩ := hW 1 h
            rw [h1] at ht1; cases ht1
            have ht2 : md = .asleep pk := ht2
            exact hmd (by rw [ht2]; simp)
          · by_cases h' : R 1
            · intro _
              obtain ⟨⟨t, ht1, ht2⟩, -⟩ := hR 1 h'
              rw [h1] at ht1; cases ht1
              have ht2 : md = .asleep pk := ht2
              exact hmd (by rw [ht2]; simp)
            · simpa [h, h'] using hmd
        · intro a ha
          by_cases h : W 1
          · simp [h] at ha
          · by_cases h' : R 1
            · simp [h, h'] at ha
            · simp only [h, h', ite_false] at ha
              exact absurd (hW1 ⟨a, ha⟩ h') h
    · have hr' : md = .run := hr
      subst hr'
      have := (wakeAt2_eq hk).1; simp at this; omega
  | @spurious t a ht hm =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hm
    · have hm : md = .asleep a := hm
      refine ⟨d, x, .woken, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
      exact ⟨hd, hx1, hx2, hg, hf, hq, fun _ ↦ hmd (by rw [hm]; simp), fun a ha ↦ (by cases ha), h3⟩
  | resume ht hm _ hmv hv =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hm
    · have hm : md = .woken := hm
      subst hm
      have hx : x = 12 := hmd (by simp)
      subst hx
      have hmv := moves_toy hmv hv
      simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      refine ⟨d, 11, .run, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
      exact ⟨hd, by omega, by omega, hg, by simp at hf ⊢; exact hf, hq, by simp, by simp, by omega⟩
  | spawn _ _ _ _ _ hs => exact hs.elim

/-- **No lost wake-up**: in no reachable state is the dispatcher done while the worker sleeps. -/
theorem right_keeps {S : Sys Loc Mem E Unit} (h : Reach (toy rightProg rightWait wakeAt2) (start (0, 0) (10, 0)) S) :
    ∀ d, S.thr 0 = some ⟨(d, 0), 0, .run⟩ → 3 ≤ d → ¬ S.Asleep pk 1 := by
  have : InvW S ∧ ∀ j, S.buf j = [] := by
    induction h with
    | refl => exact ⟨⟨0, 10, .run, rfl, rfl, fun j hj ↦ by simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega], by simp [GoodW, start]⟩, fun _ ↦ rfl⟩
    | tail _ _ hs ih => exact ⟨invW_step ih.1 hs, sc_buf hs ih.2⟩
    | flush _ _ hf ih => exact absurd hf (no_flush ih.2)
  obtain ⟨⟨d, x, md, h0, h1, -, hG⟩, -⟩ := this
  rintro d' e0 hd ⟨t, e1, ha⟩
  rw [h0] at e0; rw [h1] at e1
  cases e0; cases e1
  have := (hG.2.2.2.2.2.2.2.1 _ ha).2
  omega

/-! ### 3b: a wake off the queue, a lost waiter, a forgotten wake -/

/-- The memory once the dispatcher has bumped the generation, the worker having set its flag. -/
def M1 : Mem := upd (upd (fun _ ↦ 0) flag 1) gen 1

/-- The pool's protocol with the worker asleep on the word (`12`) and the dispatcher at its wake (`2`), as the run
from the start reaches it: worker `10`, `11`, sleep; dispatcher `0`, `1`. -/
def atWake : Sys Loc Mem E Unit :=
  start (0, 0) (10, 0) |>.set 1 ⟨(11, 0), 1, .run⟩ (upd (fun _ ↦ 0) flag 1) [] ()
    |>.set 1 ⟨(12, 0), 1, .run⟩ (upd (fun _ ↦ 0) flag 1) [] ()
    |>.set 1 ⟨(12, 0), 1, .asleep pk⟩ (upd (fun _ ↦ 0) flag 1) [] ()
    |>.set 0 ⟨(1, 0), 0, .run⟩ M1 [] () |>.set 0 ⟨(2, 0), 0, .run⟩ M1 [] ()

/-- The wake has found the worker off the queue: it runs again at its wait; the word is set. -/
def afterWake : Sys Loc Mem E Unit :=
  ⟨upd M1 pk 1, fun j ↦ if j = 0 then some ⟨(4, 0), 0, .run⟩ else if j = 1 then some ⟨(12, 0), 1, .run⟩ else none,
    fun _ ↦ [], ()⟩

/-- The worker has read the word again (`1`, not `0`): its wait returned, to `11`. -/
def afterRead : Sys Loc Mem E Unit :=
  ⟨upd M1 pk 1, fun j ↦ if j = 0 then some ⟨(4, 0), 0, .run⟩ else if j = 1 then some ⟨(11, 0), 1, .run⟩ else none,
    fun _ ↦ [], ()⟩

/-- The worker has seen the new generation and joined (`13`). -/
def joined : Sys Loc Mem E Unit :=
  ⟨upd M1 pk 1, fun j ↦ if j = 0 then some ⟨(4, 0), 0, .run⟩ else if j = 1 then some ⟨(13, 0), 1, .run⟩ else none,
    fun _ ↦ [], ()⟩

/-- The run from the start to `atWake`, for a program `p` that agrees with the pool's at the places it takes. -/
theorem reach_atWake {p : Loc × Mem → Option (Loc × Mem)} {k : Loc → Option (BitVec 64 × Nat)}
    (h10 : ∀ m, p ((10, 0), m) = some ((11, 0), upd m flag 1))
    (h11 : p ((11, 0), upd (fun _ ↦ 0) flag 1) = some ((12, 0), upd (fun _ ↦ 0) flag 1))
    (h0 : ∀ m, p ((0, 0), m) = some ((1, 0), upd m gen 1))
    (h1 : p ((1, 0), M1) = some ((2, 0), M1))
    (k10 : k (10, 0) = none) (k11 : k (11, 0) = none) (k0 : k (0, 0) = none) (k1 : k (1, 0) = none) :
    Reach (toy p rightWait k) (start (0, 0) (10, 0)) atWake :=
  Reach.tail 0 (Reach.tail 0 (Reach.tail 1 (Reach.tail 1 (Reach.tail 1 (.refl _)
    (exec_toy (p := p) (w := rightWait) (k := k) (t := ⟨(10, 0), 1, .run⟩) rfl rfl k10 rfl (h10 _)))
    (exec_toy (p := p) (w := rightWait) (k := k) (t := ⟨(11, 0), 1, .run⟩) rfl rfl k11 rfl h11))
    (Step.sleep (t := ⟨(12, 0), 1, .run⟩) (a := pk) (v := 0) rfl rfl rfl rfl rfl))
    (exec_toy (p := p) (w := rightWait) (k := k) (t := ⟨(0, 0), 0, .run⟩) rfl rfl k0 rfl (h0 _)))
    (exec_toy (p := p) (w := rightWait) (k := k) (t := ⟨(1, 0), 0, .run⟩) rfl rfl k1 rfl h1)

theorem atWake_reach : Reach (toy rightProg rightWait wakeAt2) (start (0, 0) (10, 0)) atWake :=
  reach_atWake (fun _ ↦ rfl) (by simp [rightProg, upd, gen, flag]) (fun _ ↦ rfl)
    (by simp [rightProg, M1, upd, gen, flag]) rfl rfl rfl rfl

/-- **The wake that finds the worker off the queue**, a step: nobody is woken (`W` empty), the worker is in `R`. -/
theorem wake_off : Step (toy rightProg rightWait wakeAt2) 0 atWake afterWake := by
  have h := Step.wake (A := toy rightProg rightWait wakeAt2) (i := 0) (S := atWake) (t := ⟨(2, 0), 0, .run⟩)
    (a := pk) (n := 1) (g := ()) (l := (4, 0)) (es := [fun _ ↦ upd atWake.mem pk 1]) (m := upd atWake.mem pk 1)
    (fun _ ↦ False) (· = 1) rfl rfl rfl rfl (moves_of rfl) rfl (fun _ h ↦ h.elim)
    (fun j hj ↦ by subst hj; exact ⟨⟨_, rfl, rfl⟩, id⟩) (.inl fun j ⟨t, ht, hm⟩ hR ↦ by
      rcases j with _ | _ | j
      · have e : some (⟨(2, 0), 0, .run⟩ : Thr Loc) = some t := ht
        cases e; cases hm
      · exact absurd rfl hR
      · simp [atWake, Sys.set, start] at ht)
  refine (congrArg (Step (toy rightProg rightWait wakeAt2) 0 atWake) ?_).mp h
  unfold afterWake
  congr 1
  all_goals first | rfl | (funext j; rcases j with _ | _ | j <;> simp [atWake, Sys.set, start])

/-- The worker reads the word again: its wait returns, the word having changed. -/
theorem reread : Step (toy rightProg rightWait wakeAt2) 1 afterWake afterRead := by
  have h := Step.execD (A := toy rightProg rightWait wakeAt2) (i := 1) (S := afterWake)
    (t := ⟨(12, 0), 1, .run⟩) (g := ()) (l := (11, 0)) (es := [fun _ ↦ afterWake.mem]) (m := afterWake.mem)
    rfl rfl rfl (fun a v hw ↦ by
      have e : some (pk, 0) = some (a, v) := hw
      cases e
      simp [toy, afterWake, upd]) rfl trivial (moves_of rfl) rfl
  refine (congrArg (Step (toy rightProg rightWait wakeAt2) 1 afterWake) ?_).mp h
  unfold afterRead
  simp only [Sys.set]
  congr 1
  all_goals first | rfl | (funext j; rcases j with _ | _ | j <;> simp [afterWake])

/-- The worker joins. -/
theorem joins : Step (toy rightProg rightWait wakeAt2) 1 afterRead joined := by
  have h := exec_toy (p := rightProg) (w := rightWait) (k := wakeAt2) (S := afterRead) (i := 1)
    (t := ⟨(11, 0), 1, .run⟩) (l := (13, 0)) (m := afterRead.mem) rfl rfl rfl rfl rfl rfl
  refine (congrArg (Step (toy rightProg rightWait wakeAt2) 1 afterRead) ?_).mp h
  unfold joined
  simp only [Sys.set]
  congr 1
  all_goals first | rfl | (funext j; rcases j with _ | _ | j <;> simp [afterRead])

theorem joined_stuck (i : Nat) : ¬ Enabled (toy rightProg rightWait wakeAt2) i joined := by
  rcases i with _ | _ | i
  · exact not_enabled rfl rfl rfl rfl rfl
  · exact not_enabled rfl rfl rfl rfl rfl
  · rintro ⟨t, ht, -⟩; simp [joined] at ht

/-- The run of `wake_reaches_nobody`. -/
def nobodyS : Nat → Sys Loc Mem E Unit
  | 0 => atWake
  | 1 => afterWake
  | 2 => afterRead
  | _ => joined

/-- Who moves in it: the dispatcher, then the worker. -/
def nobodyWho : Nat → Nat
  | 0 => 0
  | _ => 1

/-- **A wake can reach nobody**: a fair run of the pool's protocol, from a state reachable from the start, in which
the worker sleeps on the word when the dispatcher's wake comes, and the wake finds it off the queue: the worker runs
again at its wait (`12`), not woken; it reads the word again and joins. Linux has such runs
(`kernel/futex/waitwake.c`, `__futex_wait`'s `goto retry`). -/
theorem wake_reaches_nobody : ∃ r : Run (toy rightProg rightWait wakeAt2), r.Fair ∧
    Reach (toy rightProg rightWait wakeAt2) (start (0, 0) (10, 0)) (r.s 0) ∧ ∃ k, r.who k = 0 ∧
      Step (toy rightProg rightWait wakeAt2) 0 (r.s k) (r.s (k + 1)) ∧
      (r.s k).Asleep pk 1 ∧ ∃ t, (r.s (k + 1)).thr 1 = some t ∧ t.mode = .run := by
  refine ⟨⟨nobodyS, nobodyWho, fun n ↦ ?_⟩, ⟨fun i n ↦ ⟨n + 3, by omega, .inr (joined_stuck i)⟩, fun i n h ↦ ?_⟩,
    atWake_reach, 0, rfl, wake_off, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩
  · rcases n with _ | _ | _ | n
    · exact .inl wake_off
    · exact .inl reread
    · exact .inl joins
    · exact .inr (.inr ⟨joined_stuck, fun _ ↦ rfl, rfl⟩)
  · exfalso
    rcases n with _ | _ | _ | n
    · exact h (by simp [nobodyS, atWake, Sys.set, start])
    all_goals exact h rfl

section Generic
variable {L M B G : Type} {A : Arch L M B G}

/-- A flush leaves the threads. -/
theorem flush_thr' {S S' : Sys L M B G} {i : Nat} (h : Flush A i S S') : S'.thr = S.thr := by
  cases h with
  | head => unfold Sys.pop; split <;> rfl
  | pass => rfl

/-- **Another thread's step leaves a thread that is not asleep as it is.** -/
theorem others_keep_awake {S S' : Sys L M B G} {i j : Nat} {t : Thr L} (hs : Step A i S S') (hij : j ≠ i)
    (ht : S.thr j = some t) (hna : ∀ a, t.mode ≠ .asleep a) : S'.thr j = some t := by
  cases hs with
  | wake W R _ _ _ _ _ _ hW hR _ =>
    by_cases hw : W j
    · obtain ⟨t', ht', hm⟩ := hW j hw
      rw [ht] at ht'; cases ht'; exact absurd hm (hna _)
    · by_cases hrr : R j
      · obtain ⟨⟨t', ht', hm⟩, -⟩ := hR j hrr
        rw [ht] at ht'; cases ht'; exact absurd hm (hna _)
      · simp [hij, hw, hrr, ht]
  | spawn jj _ _ _ hj _ =>
    have hi : j ≠ jj := by intro e; subst e; rw [ht] at hj; cases hj
    simp [hij, hi, ht]
  | _ => simp [Sys.set, hij, ht]

/-- **A wake of a sleeper's word wakes it or finds it off the queue**, when it is the only sleeper on the word or
the wake's count exceeds every sleeper's number (a wake of all, `i32::MAX`): after the step it is not asleep, its
state otherwise kept. -/
theorem wake_only {S S' : Sys L M B G} {i j : Nat} {t tj : Thr L} {a : BitVec 64} {n : Nat} (hs : Step A i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hwk : A.wake t.st = some (a, n)) (hwt : A.wait t.st = none)
    (hsp : ∀ tb g s g' s' o, A.spawn tb g s g' s' o → A.wake s.1 = none)
    (hj : S.thr j = some tj) (hja : tj.mode = .asleep a)
    (hall : (∀ j', S.Asleep a j' → j' = j) ∨ ∀ j', S.Asleep a j' → j' < n) :
    ∃ md, (∀ a', md ≠ .asleep a') ∧ S'.thr j = some { tj with mode := md } := by
  have hij : j ≠ i := by
    intro e; subst e; rw [hj] at ht; cases ht; rw [hja] at hr; cases hr
  cases hs with
  | exec ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | execD ht' _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hsp' =>
    rw [ht] at ht'; cases ht'
    have h0 : A.wake t.st = none := hsp _ _ _ _ _ _ hsp'
    rw [hwk] at h0; cases h0
  | wake W R ht' _ _ hk _ _ hW hR hne =>
    rw [ht] at ht'; cases ht'
    rw [hwk] at hk; cases hk
    by_cases hw : W j
    · exact ⟨.woken, ⟨fun _ h ↦ Mode.noConfusion h, by simp [hij, hw, hj]⟩⟩
    · by_cases hrr : R j
      · exact ⟨.run, ⟨fun _ h ↦ Mode.noConfusion h, by simp [hij, hw, hrr, hj]⟩⟩
      · exfalso
        rcases hne with h | ⟨ws, hnd, hpos, hn, hws⟩
        · exact hw (h j ⟨tj, hj, hja⟩ hrr)
        · rcases hall with hone | hlt
          · obtain ⟨j', hj'⟩ : ∃ j', j' ∈ ws := ⟨_, List.head_mem (List.ne_nil_of_length_pos hpos)⟩
            obtain rfl := hone j' (hW j' (hws j' hj'))
            exact hw (hws _ hj')
          · exact hw (hws j (mem_of_nodup_lt hnd (fun x hx ↦ hlt x (hW x (hws x hx))) hn (hlt j ⟨tj, hj, hja⟩)))

/-- **A thread that is not asleep, at a futex wait on a word that no longer holds its value, leaves the wait** by
its own step: it is not asleep after it. -/
theorem own_leaves {S S' : Sys L M B G} {j : Nat} {t : Thr L} {a : BitVec 64} {v : Nat} (hs : Step A j S S')
    (ht : S.thr j = some t) (hna : ∀ a', t.mode ≠ .asleep a') (hw : A.wait t.st = some (a, v))
    (hv : A.word S.mem a ≠ v) : ∀ a', ¬ S'.Asleep a' j := by
  rintro a' ⟨t', ht', hm⟩
  cases hs with
  | exec ht'' _ _ hw' => rw [ht] at ht''; cases ht''; rw [hw] at hw'; cases hw'
  | execD ht'' =>
    rw [ht] at ht''; cases ht''
    simp [Sys.set] at ht'; subst ht'; exact hna _ hm
  | sleep ht'' _ _ hw' hv' =>
    rw [ht] at ht''; cases ht''; rw [hw] at hw'; cases hw'; exact hv hv'
  | wake W R ht'' =>
    rw [ht] at ht''; cases ht''
    simp at ht'; subst ht'; exact hna _ hm
  | spurious ht'' hm' => rw [ht] at ht''; cases ht''; exact hna _ hm'
  | resume ht'' =>
    rw [ht] at ht''; cases ht''
    simp [Sys.set] at ht'; subst ht'; simp at hm
  | spawn jj ht'' =>
    rw [ht] at ht''; cases ht''
    simp at ht'; subst ht'; exact hna _ hm

end Generic

/-- **No waiter is lost when the word changed before the wake**, on any machine: in a fair run, let thread `i`
take a futex wake of count `n` of the word at `a` at the moment `k`, while thread `j` sleeps on it, having compared
it with `v`, the only sleeper on it or the count above every sleeper's number (a wake of all: `i32::MAX`). If from
`k` on the word does not hold `v`, and `j` can step whenever it is not asleep, then `j` steps again at some later
moment, not asleep before the step nor after it: it has left its wait. A `pthread_create` is no wake (`hsp`). With
the count `1` and two sleepers the second may sleep for ever (`wake_one_strands`). -/
theorem wake_not_lost {L M B G : Type} {A : Arch L M B G} (r : Run A) (hf : r.Fair) {i j k : Nat}
    {a : BitVec 64} {n v : Nat} {t tj : Thr L} (hs : Step A i (r.s k) (r.s (k + 1)))
    (ht : (r.s k).thr i = some t) (hr : t.mode = .run) (hwk : A.wake t.st = some (a, n))
    (hwt : A.wait t.st = none) (hsp : ∀ tb g s g' s' o, A.spawn tb g s g' s' o → A.wake s.1 = none)
    (hj : (r.s k).thr j = some tj) (hja : tj.mode = .asleep a) (hjv : A.wait tj.st = some (a, v))
    (hall : (∀ j', (r.s k).Asleep a j' → j' = j) ∨ ∀ j', (r.s k).Asleep a j' → j' < n)
    (hword : ∀ k', k ≤ k' → A.word (r.s k').mem a ≠ v)
    (hen : ∀ k', k < k' → ∀ t', (r.s k').thr j = some t' → (∀ a', t'.mode ≠ .asleep a') → Enabled A j (r.s k')) :
    ∃ k', k < k' ∧ r.who k' = j ∧ Step A j (r.s k') (r.s (k' + 1)) ∧ (∀ a', ¬ (r.s k').Asleep a' j) ∧
      ∀ a', ¬ (r.s (k' + 1)).Asleep a' j := by
  classical
  -- Up to `j`'s first step after `k`, `j` is awake and otherwise as it was.
  have hstep' : ∀ d, (∀ n', k + 1 ≤ n' → n' < k + 1 + d → ¬ (r.who n' = j ∧ Step A j (r.s n') (r.s (n' + 1)))) →
      ∃ md, (∀ a', md ≠ .asleep a') ∧ (r.s (k + 1 + d)).thr j = some { tj with mode := md } := by
    intro d
    induction d with
    | zero => intro _; exact wake_only hs ht hr hwk hwt hsp hj hja hall
    | succ d ih =>
      intro hno
      obtain ⟨md, hmd, hjn⟩ := ih fun n' h1 h2 ↦ hno n' h1 (by omega)
      refine ⟨md, hmd, ?_⟩
      show (r.s (k + 1 + d + 1)).thr j = _
      rcases r.next (k + 1 + d) with hst | hfl | ⟨-, -, he⟩
      · by_cases hw : r.who (k + 1 + d) = j
        · exact absurd ⟨hw, hw ▸ hst⟩ (hno (k + 1 + d) (by omega) (by omega))
        · exact others_keep_awake hst (Ne.symm hw) hjn hmd
      · rw [flush_thr' hfl]; exact hjn
      · rw [he]; exact hjn
  have hstep : ∀ n, k + 1 ≤ n →
      (∀ n', k + 1 ≤ n' → n' < n → ¬ (r.who n' = j ∧ Step A j (r.s n') (r.s (n' + 1)))) →
      ∃ md, (∀ a', md ≠ .asleep a') ∧ (r.s n).thr j = some { tj with mode := md } := by
    intro n hn hno
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hstep' d hno
  -- At its first step, it leaves the wait.
  have hfirst : ∀ N n, n ≤ N → k + 1 ≤ n → r.who n = j → Step A j (r.s n) (r.s (n + 1)) →
      ∃ k', k < k' ∧ r.who k' = j ∧ Step A j (r.s k') (r.s (k' + 1)) ∧ (∀ a', ¬ (r.s k').Asleep a' j) ∧
        ∀ a', ¬ (r.s (k' + 1)).Asleep a' j := by
    intro N
    induction N with
    | zero => intro n hn h1; exfalso; omega
    | succ N ih =>
      intro n hnN hn hwn hsn
      by_cases hprev : ∃ n', k + 1 ≤ n' ∧ n' < n ∧ r.who n' = j ∧ Step A j (r.s n') (r.s (n' + 1))
      · obtain ⟨n', h1, h2, h3, h4⟩ := hprev
        exact ih n' (by omega) h1 h3 h4
      · obtain ⟨md, hmd, hjn⟩ := hstep n hn fun n' h1 h2 h3 ↦ hprev ⟨n', h1, h2, h3.1, h3.2⟩
        refine ⟨n, by omega, hwn, hsn, ?_, own_leaves hsn hjn hmd hjv (hword n (by omega))⟩
        rintro a' ⟨t', ht', hm⟩
        rw [hjn] at ht'; cases ht'; exact hmd _ hm
  by_cases hex : ∃ n, k + 1 ≤ n ∧ r.who n = j ∧ Step A j (r.s n) (r.s (n + 1))
  · obtain ⟨n, hn, hwn, hsn⟩ := hex
    exact hfirst n n (Nat.le_refl n) hn hwn hsn
  · exfalso
    obtain ⟨n, hn, hfn⟩ := hf.threads j (k + 1)
    rcases hfn with ⟨hw, hst⟩ | hne
    · exact hex ⟨n, hn, hw, hst⟩
    · obtain ⟨md, hmd, hjn⟩ := hstep n hn fun n' h1 _ h3 ↦ hex ⟨n', h1, h3.1, h3.2⟩
      exact hne (hen n (by omega) _ hjn hmd)

/-- The pool's protocol with the dispatcher's wake forgotten: at `2` it sets the word and is done (`4`), and no
place is a wake. -/
def forgotProg : Loc × Mem → Option (Loc × Mem)
  | ((2, r), m) => some ((4, r), upd m pk 1)
  | s => rightProg s

/-- Where the forgotten wake leaves the pool: the dispatcher done, the word set, the worker asleep. -/
def forgotEnd : Sys Loc Mem E Unit := atWake.set 0 ⟨(4, 0), 0, .run⟩ (upd atWake.mem pk 1) [] ()

/-- The run of `forgot_sleeps`. -/
def forgotS : Nat → Sys Loc Mem E Unit
  | 0 => atWake
  | _ => forgotEnd

/-- **A forgotten wake loses the sleeper**: with the dispatcher's wake left out, there is a fair run, from a state
reachable from the start, in which from the first moment on the word has changed and the worker sleeps for ever.
Fairness does not force a spurious wake-up, and a changed word alone wakes no sleeper: the model does not hide this
fault. -/
theorem forgot_sleeps : ∃ r : Run (toy forgotProg rightWait (fun _ ↦ none)), r.Fair ∧
    Reach (toy forgotProg rightWait (fun _ ↦ none)) (start (0, 0) (10, 0)) (r.s 0) ∧
    ∀ n, 1 ≤ n → (r.s n).mem pk = 1 ∧ (r.s n).Asleep pk 1 := by
  have hreach : Reach (toy forgotProg rightWait (fun _ ↦ none)) (start (0, 0) (10, 0)) atWake :=
    reach_atWake (fun _ ↦ rfl) (by simp [forgotProg, rightProg, upd, gen, flag]) (fun _ ↦ rfl)
      (by simp [forgotProg, rightProg, M1, upd, gen, flag]) rfl rfl rfl rfl
  have h01 : Step (toy forgotProg rightWait (fun _ ↦ none)) 0 atWake forgotEnd :=
    exec_toy (p := forgotProg) (w := rightWait) (k := fun _ ↦ none) (S := atWake) (t := ⟨(2, 0), 0, .run⟩)
      rfl rfl rfl rfl rfl rfl
  have hstuck : ∀ i, ¬ Enabled (toy forgotProg rightWait (fun _ ↦ none)) i forgotEnd := by
    intro i
    rcases i with _ | _ | i
    · exact not_enabled rfl rfl rfl rfl rfl
    · rintro ⟨t, ht, ha, -⟩
      have e : some (⟨(12, 0), 1, .asleep pk⟩ : Thr Loc) = some t := ht
      cases e
      exact ha pk rfl
    · rintro ⟨t, ht, -⟩; simp [forgotEnd, atWake, Sys.set, start] at ht
  have hb : ∀ j, forgotEnd.buf j = [] := fun j ↦ by simp [forgotEnd, atWake, Sys.set, start]
  refine ⟨⟨forgotS, fun _ ↦ 0, fun n ↦ ?_⟩, ⟨fun i n ↦ ⟨n + 1, by omega, .inr (hstuck i)⟩, fun i n h ↦ ?_⟩,
    hreach, fun n hn ↦ ?_⟩
  · rcases n with _ | n
    · exact .inl h01
    · exact .inr (.inr ⟨hstuck, hb, rfl⟩)
  · exfalso
    rcases n with _ | n
    · exact h (by simp [forgotS, atWake, Sys.set, start])
    · exact h (hb i)
  · rcases n with _ | n
    · omega
    · exact ⟨by simp [forgotS, forgotEnd, Sys.set, upd], _, rfl, rfl⟩

/-- Two sleepers and a wake of one: the waker at `2` sets the word and wakes one (count `1`), then is done (`4`);
a waiter at its wait `12` returns to `13`, done. -/
def strandProg : Loc × Mem → Option (Loc × Mem)
  | ((2, r), m) => some ((4, r), upd m pk 1)
  | ((12, r), m) => some ((13, r), m)
  | _ => none

/-- Threads `1` and `2` asleep on the word at `0`, thread `0` at its wake. -/
def strand0 : Sys Loc Mem E Unit :=
  ⟨fun _ ↦ 0, fun j ↦ if j = 0 then some ⟨(2, 0), 0, .run⟩ else if j = 1 then some ⟨(12, 0), 1, .asleep pk⟩
    else if j = 2 then some ⟨(12, 0), 2, .asleep pk⟩ else none, fun _ ↦ [], ()⟩

/-- The wake has woken thread `1` only; the word is set. -/
def strand1 : Sys Loc Mem E Unit :=
  ⟨upd (fun _ ↦ 0) pk 1, fun j ↦ if j = 0 then some ⟨(4, 0), 0, .run⟩ else if j = 1 then some ⟨(12, 0), 1, .woken⟩
    else if j = 2 then some ⟨(12, 0), 2, .asleep pk⟩ else none, fun _ ↦ [], ()⟩

/-- Thread `1` has returned; thread `2` still sleeps. -/
def strand2 : Sys Loc Mem E Unit :=
  ⟨upd (fun _ ↦ 0) pk 1, fun j ↦ if j = 0 then some ⟨(4, 0), 0, .run⟩ else if j = 1 then some ⟨(13, 0), 1, .run⟩
    else if j = 2 then some ⟨(12, 0), 2, .asleep pk⟩ else none, fun _ ↦ [], ()⟩

/-- The run of `wake_one_strands`. -/
def strandS : Nat → Sys Loc Mem E Unit
  | 0 => strand0
  | 1 => strand1
  | _ => strand2

/-- **A wake of one leaves the second sleeper asleep for ever** (the count form's failure with count `1`, and the
model's before it, which woke at least one): a fair run in which two threads sleep on the word, the waker sets it
and wakes one, and from then on the word is `1` and thread `2` sleeps. A wake of all (`i32::MAX`) reaches both
(`wake_not_lost`). -/
theorem wake_one_strands : ∃ r : Run (toy strandProg rightWait wakeAt2), r.Fair ∧ r.s 0 = strand0 ∧
    ∀ n, 1 ≤ n → (r.s n).mem pk = 1 ∧ (r.s n).Asleep pk 2 := by
  have h01 : Step (toy strandProg rightWait wakeAt2) 0 strand0 strand1 := by
    have h := Step.wake (A := toy strandProg rightWait wakeAt2) (i := 0) (S := strand0) (t := ⟨(2, 0), 0, .run⟩)
      (a := pk) (n := 1) (g := ()) (l := (4, 0)) (es := [fun _ ↦ upd strand0.mem pk 1]) (m := upd strand0.mem pk 1)
      (· = 1) (fun _ ↦ False) rfl rfl rfl rfl (moves_of rfl) rfl
      (fun j hj ↦ by subst hj; exact ⟨_, rfl, rfl⟩) (fun _ h ↦ h.elim)
      (.inr ⟨[1], by simp, by simp, by simp, fun j hj ↦ List.mem_singleton.mp hj⟩)
    refine (congrArg (Step (toy strandProg rightWait wakeAt2) 0 strand0) ?_).mp h
    unfold strand1
    congr 1
    all_goals first | rfl | (funext j; rcases j with _ | _ | _ | j <;> simp [strand0])
  have h12 : Step (toy strandProg rightWait wakeAt2) 1 strand1 strand2 := by
    have h := Step.resume (A := toy strandProg rightWait wakeAt2) (i := 1) (S := strand1)
      (t := ⟨(12, 0), 1, .woken⟩) (g := ()) (l := (13, 0)) (es := [fun _ ↦ strand1.mem]) (m := strand1.mem)
      rfl rfl rfl (moves_of rfl) rfl
    refine (congrArg (Step (toy strandProg rightWait wakeAt2) 1 strand1) ?_).mp h
    unfold strand2
    simp only [Sys.set]
    congr 1
    all_goals first | rfl | (funext j; rcases j with _ | _ | _ | j <;> simp [strand1])
  have hstuck : ∀ i, ¬ Enabled (toy strandProg rightWait wakeAt2) i strand2 := by
    intro i
    rcases i with _ | _ | _ | i
    · exact not_enabled rfl rfl rfl rfl rfl
    · exact not_enabled rfl rfl rfl rfl rfl
    · rintro ⟨t, ht, ha, -⟩
      have e : some (⟨(12, 0), 2, .asleep pk⟩ : Thr Loc) = some t := ht
      cases e
      exact ha pk rfl
    · rintro ⟨t, ht, -⟩; simp [strand2] at ht
  have hb : ∀ j, strand2.buf j = [] := fun _ ↦ rfl
  refine ⟨⟨strandS, fun n ↦ if n = 0 then 0 else 1, fun n ↦ ?_⟩,
    ⟨fun i n ↦ ⟨n + 2, by omega, .inr (hstuck i)⟩, fun i n h ↦ ?_⟩, rfl, fun n hn ↦ ?_⟩
  · rcases n with _ | _ | n
    · exact .inl h01
    · exact .inl h12
    · exact .inr (.inr ⟨hstuck, hb, rfl⟩)
  · exfalso
    rcases n with _ | _ | n
    all_goals exact h rfl
  · rcases n with _ | _ | n
    · omega
    · exact ⟨by simp [strandS, strand1, upd], _, rfl, rfl⟩
    · exact ⟨by simp [strandS, strand2, upd], _, rfl, rfl⟩

/-! ## 4: a worker joins one dispatch twice -/

def entry : BitVec 64 := 4
def exited : BitVec 64 := 5

/-- The opening's race. Dispatcher: `0` open the entry (store `0`), `1` bump the generation, `2` done. Worker,
register = the generation it last saw: `10` read the generation, go on if it is new; `1000 + g` join if the entry is
open (an entry of `1000` or more is closed), remembering `g`; `2000 + g` leave (`exited` + 1), now having seen `g`. -/
def joinProg : Loc × Mem → Option (Loc × Mem)
  | ((pc, r), m) =>
    if pc = 0 then some ((1, r), upd m entry 0)
    else if pc = 1 then some ((2, r), upd m gen (m gen + 1))
    else if pc = 10 then some ((if m gen ≠ r then 1000 + m gen else 10, r), m)
    else if 1000 ≤ pc ∧ pc < 2000 then
      if 1000 ≤ m entry then some ((10, pc - 1000), m) else some ((pc + 1000, r), upd m entry (m entry + 1))
    else if 2000 ≤ pc ∧ pc < 3000 then some ((10, pc - 2000), upd m exited (m exited + 1))
    else none

/-- The last dispatch had generation `5`, its entry is closed; the worker last saw `4` (it slept through it). -/
def joinStart : Sys Loc Mem E Unit :=
  ⟨fun a ↦ if a = gen then 5 else if a = entry then 1000 else 0,
    fun j ↦ if j = 0 then some ⟨(0, 0), 0, .run⟩ else if j = 1 then some ⟨(10, 4), 1, .run⟩ else none, fun _ ↦ [], ()⟩

set_option maxRecDepth 8000 in
/-- **One worker joins the same dispatch twice**: it reads the old generation `5`, joins the entry that the
dispatcher has just opened, leaves, then sees the bump to `6` and joins again. The entry counts two joins and
`exited` two exits: joins, not workers, and the count is still `exited`'s. -/
theorem double_join : ∃ S, Reach (toy joinProg (fun _ ↦ none) (fun _ ↦ none)) joinStart S ∧
    S.mem entry = 2 ∧ S.mem exited = 2 ∧ S.thr 1 = some ⟨(10, 6), 1, .run⟩ ∧ ∀ j, 2 ≤ j → S.thr j = none := by
  refine ⟨_, .tail 1 (.tail 1 (.tail 1 (.tail 0 (.tail 1 (.tail 1 (.tail 1 (.tail 0 (.refl _)
    (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl))
    (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl))
    (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl), rfl, rfl, rfl, fun j hj ↦ ?_⟩
  simp [Sys.set, joinStart, show j ≠ 0 by omega, show j ≠ 1 by omega]

end ProverAsm.Threads.Toy

/-! ## 6 to 8: store buffers -/

namespace ProverAsm.Threads.Tso

open ProverAsm.Threads
open ProverAsm.Threads.Toy (Mem Loc upd upd_self upd_other no_flush)

/-- An entry: a word and its new value. -/
abbrev W := BitVec 64 × Nat

/-- The machine of `prog` with store buffers: a step gives the next location and the words it wrote, in order; the
steps at `fence` drain. -/
def tso (prog : Loc × Mem → Option (Loc × List W)) (fence : Loc → Prop) : Arch Loc Mem W Unit where
  apply m e := upd m e.1 e.2
  pass _ _ := False
  step _ _ s P := ∃ s', prog s = some s' ∧ P () s'
  ready _ _ := True
  direct := fence
  wait _ := none
  wake _ := none
  word m a := m a
  spawn _ _ _ _ _ _ := False
  now _ _ _ := false
  gives _ _ _ := False

variable {p : Loc × Mem → Option (Loc × List W)} {f : Loc → Prop}

theorem moves_iff {tb : BitVec 64} {s : Loc × Mem} {s' : Loc × List W} : Moves (tso p f) tb () s () s' ↔ p s = some s' := by
  constructor
  · rintro ⟨⟨s'', h, -⟩, h2⟩
    have := h2 (fun _ x ↦ x = s'') ⟨s'', h, rfl⟩
    subst this
    exact h
  · intro h
    exact ⟨⟨s', h, trivial⟩, fun P ⟨x, hx, hP⟩ ↦ by rw [h] at hx; cases hx; exact hP⟩

/-- A plain step: its words join the buffer. -/
theorem exec_buf {S : Sys Loc Mem W Unit} {i : Nat} {t : Thr Loc} {l : Loc} {es : List W} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hf : ¬ f t.st) (hp : p (t.st, S.view (tso p f) i) = some (l, es)) :
    Step (tso p f) i S (S.set i { t with st := l } S.mem (if es.isEmpty then S.buf i else S.buf i ++ [es]) ()) := by
  have h := Step.exec ht hr rfl rfl trivial hf (moves_iff.2 hp) fun _ _ _ _ h ↦ h
  have e1 : ∀ l : List W, l.filter (fun _ ↦ false) = [] := fun l ↦ by induction l <;> simp_all [List.filter]
  have e2 : ∀ l : List W, l.filter (fun _ ↦ !false) = l := fun l ↦ by induction l <;> simp_all [List.filter]
  simp only [Arch.landed, Arch.held, tso, e1, e2] at h
  exact h

/-- A draining step, on an empty buffer: its words reach memory. -/
theorem exec_dr {S : Sys Loc Mem W Unit} {i : Nat} {t : Thr Loc} {l : Loc} {es : List W} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hb : S.buf i = []) (hf : f t.st) (hp : p (t.st, S.mem) = some (l, es)) :
    Step (tso p f) i S (S.set i { t with st := l } ((tso p f).view S.mem es) [] ()) :=
  .execD ht hr rfl (by intro a v h; cases h) hb hf (moves_iff.2 hp) rfl

/-- Two threads, numbers `0` and `1`, at `d` and `x`, the memory all zero, the buffers empty. -/
def start (d x : Loc) : Sys Loc Mem W Unit :=
  ⟨fun _ ↦ 0, fun j ↦ if j = 0 then some ⟨d, 0, .run⟩ else if j = 1 then some ⟨x, 1, .run⟩ else none, fun _ ↦ [], ()⟩

def wx : BitVec 64 := 10
def wy : BitVec 64 := 11

/-- **6. The store-buffer test.** Thread 0: `0` store `1` to `x`, `1` load `y`; thread 1: `10` store `1` to `y`,
`11` load `x`. -/
def sbProg : Loc × Mem → Option (Loc × List W)
  | ((0, r), _) => some ((1, r), [(wx, 1)])
  | ((1, _), m) => some ((2, m wy), [])
  | ((10, r), _) => some ((11, r), [(wy, 1)])
  | ((11, _), m) => some ((12, m wx), [])
  | _ => none

/-- Both threads read the old value: each store waits in its thread's buffer while the other thread loads. -/
theorem sb_both_old : ∃ S, Reach (tso sbProg fun _ ↦ False) (start (0, 0) (10, 0)) S ∧
    S.thr 0 = some ⟨(2, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(12, 0), 1, .run⟩ :=
  ⟨_, .tail 1 (.tail 0 (.tail 1 (.tail 0 (.refl _) (exec_buf rfl rfl id rfl)) (exec_buf rfl rfl id rfl))
    (exec_buf rfl rfl id rfl)) (exec_buf rfl rfl id rfl), rfl, rfl⟩

/-- **7. A silent store.** Thread 0: `0` store to `x` the value it reads there; thread 1: `10` a locked store of
`5` to `x`. -/
def silentProg : Loc × Mem → Option (Loc × List W)
  | ((0, r), m) => some ((1, r), [(wx, m wx)])
  | ((10, r), _) => some ((11, r), [(wx, 5)])
  | _ => none

/-- The silent store is buffered, thread 1's locked store reaches memory, then the silent store lands over it. -/
theorem silent_lands : ∃ S, Reach (tso silentProg fun l ↦ l.1 = 10) (start (0, 0) (10, 0)) S ∧
    S.thr 1 = some ⟨(11, 0), 1, .run⟩ ∧ S.mem wx = 0 ∧ S.buf 0 = [] ∧ S.buf 1 = [] :=
  ⟨_, .flush 0 (.tail 1 (.tail 0 (.refl _) (exec_buf rfl rfl (by decide) rfl)) (exec_dr rfl rfl rfl rfl rfl))
    (.head (by simp [Sys.set, start])), rfl, rfl, rfl, rfl⟩

def closed : BitVec 64 := 20
def joined : BitVec 64 := 21

/-- **8. A wrong pool.** Dispatcher: `0` close (store `1` to `closed`), `1` read `joined`: no join, `3` done (the
job's memory is the caller's again); else `4` wait. Worker: `10` join (store `1` to `joined`), `11` read `closed`:
open, `13` inside the job; else `14` refused. -/
def dekker : Loc × Mem → Option (Loc × List W)
  | ((0, r), _) => some ((1, r), [(closed, 1)])
  | ((1, r), m) => some ((if m joined = 0 then 3 else 4, r), [])
  | ((10, r), _) => some ((11, r), [(joined, 1)])
  | ((11, r), m) => some ((if m closed = 0 then 13 else 14, r), [])
  | _ => none

/-- **With buffers the dispatcher is done while the worker is inside.** -/
theorem dekker_tso : ∃ S, Reach (tso dekker fun _ ↦ False) (start (0, 0) (10, 0)) S ∧
    S.thr 0 = some ⟨(3, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(13, 0), 1, .run⟩ :=
  ⟨_, .tail 1 (.tail 0 (.tail 1 (.tail 0 (.refl _) (exec_buf rfl rfl id rfl)) (exec_buf rfl rfl id rfl))
    (exec_buf rfl rfl id rfl)) (exec_buf rfl rfl id rfl), rfl, rfl⟩

/-- The dispatcher at `d`, the worker at `w`, the words `c` (closed) and `j` (joined), when every step drains. -/
def Good (d w c j : Nat) : Prop :=
  (d = 0 ∨ d = 1 ∨ d = 3 ∨ d = 4) ∧ (w = 10 ∨ w = 11 ∨ w = 13 ∨ w = 14) ∧ c = (if d = 0 then 0 else 1) ∧
    j = (if w = 10 then 0 else 1) ∧ (d = 3 → w ≠ 13)

def InvD (S : Sys Loc Mem W Unit) : Prop :=
  ∃ d w, S.thr 0 = some ⟨(d, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(w, 0), 1, .run⟩ ∧ (∀ j, 2 ≤ j → S.thr j = none) ∧
    (∀ j, S.buf j = []) ∧ Good d w (S.mem closed) (S.mem joined)

theorem invD_step {S S' : Sys Loc Mem W Unit} {i : Nat} (h : InvD S) (hs : Step (tso dekker fun _ ↦ True) i S S') :
    InvD S' := by
  obtain ⟨d, w, h0, h1, hn, hb, hd, hw, hc, hj, h3⟩ := h
  have hi : ∀ t, S.thr i = some t → (i = 0 ∧ t = ⟨(d, 0), 0, .run⟩) ∨ (i = 1 ∧ t = ⟨(w, 0), 1, .run⟩) := by
    intro t ht
    rcases i with _ | _ | i
    · rw [h0] at ht; cases ht; exact .inl ⟨rfl, rfl⟩
    · rw [h1] at ht; cases ht; exact .inr ⟨rfl, rfl⟩
    · rw [hn _ (by omega)] at ht; cases ht
  have cj : joined ≠ closed := by decide
  have jc : closed ≠ joined := by decide
  have bset : ∀ i' (t : Thr Loc) m, ∀ j, (S.set i' t m [] ()).buf j = [] := fun i' t m j ↦ by
    simp only [Sys.set]; split <;> simp [hb]
  cases hs with
  | exec _ _ _ _ _ hf _ _ => exact absurd trivial hf
  | execD ht _ _ _ _ _ hm hv =>
    have hm := moves_iff.1 hm
    subst hv
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hd with rfl | rfl | rfl | rfl
      · simp only [dekker, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨1, w, by simp [Sys.set], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, show j ≠ 0 by omega, hn j hj],
          bset _ _ _, ?_⟩
        show Good 1 w (upd S.mem closed 1 closed) (upd S.mem closed 1 joined)
        rw [upd_self, upd_other cj]
        exact ⟨by omega, hw, rfl, hj, by omega⟩
      · simp only [dekker, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        by_cases h0j : S.mem joined = 0
        · have hw10 : w = 10 := by
            by_cases e : w = 10
            · exact e
            · simp [e] at hj; omega
          refine ⟨3, w, by simp [Sys.set, h0j], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, show j ≠ 0 by omega, hn j hj],
            bset _ _ _, ⟨by omega, hw, by simp at hc ⊢; exact hc, hj, fun _ ↦ by omega⟩⟩
        · refine ⟨4, w, by simp [Sys.set, h0j], by simp [Sys.set, h1], fun j hj ↦ by simp [Sys.set, show j ≠ 0 by omega, hn j hj],
            bset _ _ _, ⟨by omega, hw, by simp at hc ⊢; exact hc, hj, by omega⟩⟩
      · simp [dekker] at hm
      · simp [dekker] at hm
    · rcases hw with rfl | rfl | rfl | rfl
      · simp only [dekker, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        refine ⟨d, 11, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, show j ≠ 1 by omega, hn j hj],
          bset _ _ _, ?_⟩
        show Good d 11 (upd S.mem joined 1 closed) (upd S.mem joined 1 joined)
        rw [upd_self, upd_other jc]
        exact ⟨hd, by omega, hc, rfl, by omega⟩
      · simp only [dekker, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        by_cases h0c : S.mem closed = 0
        · have hd0 : d = 0 := by
            by_cases e : d = 0
            · exact e
            · simp [e] at hc; omega
          refine ⟨d, 13, by simp [Sys.set, h0], by simp [Sys.set, h0c], fun j hj ↦ by simp [Sys.set, show j ≠ 1 by omega, hn j hj],
            bset _ _ _, ⟨hd, by omega, hc, by simp at hj ⊢; exact hj, by omega⟩⟩
        · refine ⟨d, 14, by simp [Sys.set, h0], by simp [Sys.set, h0c], fun j hj ↦ by simp [Sys.set, show j ≠ 1 by omega, hn j hj],
            bset _ _ _, ⟨hd, by omega, hc, by simp at hj ⊢; exact hj, by omega⟩⟩
      · simp [dekker] at hm
      · simp [dekker] at hm
  | sleep _ _ _ hw => cases hw
  | wake _ _ _ _ _ hk => cases hk
  | spurious ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | resume ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | spawn _ _ _ _ _ hs => exact hs.elim

/-- **In the interleaving the dispatcher is never done while the worker is inside.** -/
theorem dekker_sc {S : Sys Loc Mem W Unit} (h : Reach (tso dekker fun _ ↦ True) (start (0, 0) (10, 0)) S) :
    ¬ (S.thr 0 = some ⟨(3, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(13, 0), 1, .run⟩) := by
  have : InvD S := by
    induction h with
    | refl => exact ⟨0, 10, rfl, rfl, fun j hj ↦ by simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega],
        fun _ ↦ rfl, by simp [Good, start]⟩
    | tail _ _ hs ih => exact invD_step ih hs
    | flush _ _ hf ih => obtain ⟨_, _, _, _, _, hb, _⟩ := ih; exact absurd hf (no_flush hb)
  obtain ⟨d, w, h0, h1, -, -, hG⟩ := this
  rintro ⟨e0, e1⟩
  rw [h0] at e0; rw [h1] at e1
  cases e0; cases e1
  exact hG.2.2.2.2 rfl rfl

end ProverAsm.Threads.Tso

/-! ## 7, on x86-64: the entries do not depend on the values -/

namespace ProverAsm.Threads.X64Check

open NativeRustcX64 ProverAsm.Threads.X64

/-- **A step's entries name every byte of its write spans, changed or not**: the bytes do not depend on the memory
the step ends with. -/
theorem entries_bytes (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m m' : DataMem) :
    (entriesOf nt ws m).map (fun e ↦ e.bytes.map Prod.fst) = (entriesOf nt ws m').map (fun e ↦ e.bytes.map Prod.fst) := by
  unfold entriesOf
  induction ws with
  | nil => rfl
  | cons sp ws ih =>
    simp only [List.flatMap_cons, List.map_append, ih]
    split <;> simp [List.map_map, Function.comp_def]

/-- **On `arch`, a later plain store lands before an older streaming store** to other bytes (SDM vol. 3A, 9.2.2):
with a streaming store's group and then a plain store's in thread `i`'s buffer, the plain store reaches memory
first. -/
theorem plain_lands_first [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    {S : Sys MachineState DataMem Ent G} {i : Nat} {n p : Ent} (hn : n.nt = true) (hnf : n.fence = false)
    (hpf : p.fence = false) (hd : ∀ x ∈ n.bytes, ∀ y ∈ p.bytes, x.1 ≠ y.1) (hb : S.buf i = [[n], [p]]) :
    ∃ S', Flush (arch lib Call Sp) i S S' ∧ S'.mem = Ent.apply S.mem p ∧ S'.buf i = [[n], []] := by
  refine ⟨_, Flush.pass 1 0 (g := [p]) (by rw [hb]; rfl) rfl fun k' hk g' hg a ha ↦ ?_, rfl, by simp [hb]⟩
  obtain rfl : k' = 0 := by omega
  rw [hb] at hg
  cases hg
  simp only [List.mem_singleton] at ha
  subst ha
  exact ⟨hnf, .inl hpf, .inl hn, hd⟩

/-- **On `arch`, an `sfence` emits its marker**: every step at an `sfence` buffers `fenceEnt` first. -/
theorem sfence_marker [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
    {s : MachineState × DataMem} {s' : MachineState × List Ent} (hl : ¬ lib s.1.pc) (hf : sfAt s.1.pc = true)
    {g g' : G} (h : Moves (arch lib Call Sp) tb g s g' s') : s'.2.head? = some fenceEnt := by
  obtain ⟨h1, h2⟩ := h
  simp only [arch] at h1 h2
  refine h2 (fun _ x ↦ x.2.head? = some fenceEnt) ?_
  rcases h1 with ⟨hl', -⟩ | ⟨-, h1⟩
  · exact absurd hl' hl
  · exact .inr ⟨hl, stepS.mono (fun st _ ws _ cs _ ↦ by simp [hf]) h1⟩

/-- **On `arch`, a streaming store's entries are marked streaming**: every entry with bytes of a step at a
`vmovntdq` has `nt`. -/
theorem nt_marked [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Sp : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
    {s : MachineState × DataMem} {s' : MachineState × List Ent} (hl : ¬ lib s.1.pc) (hn : ntAt s.1.pc = true)
    {g g' : G} (h : Moves (arch lib Call Sp) tb g s g' s') : ∀ e ∈ s'.2, e.bytes ≠ [] → e.nt = true := by
  obtain ⟨h1, h2⟩ := h
  simp only [arch] at h1 h2
  refine h2 (fun _ x ↦ ∀ e ∈ x.2, e.bytes ≠ [] → e.nt = true) ?_
  rcases h1 with ⟨hl', -⟩ | ⟨-, h1⟩
  · exact absurd hl' hl
  · refine .inr ⟨hl, stepS.mono (fun st _ ws _ cs hcs e he hb ↦ ?_) h1⟩
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · split at he
      · simp only [List.mem_singleton] at he; subst he; exact absurd rfl hb
      · cases he
    · rw [entries_nt _ _ _ e he, hn]
    · obtain ⟨a, rfl, -⟩ := hcs.2 e he
      exact hn

end ProverAsm.Threads.X64Check
