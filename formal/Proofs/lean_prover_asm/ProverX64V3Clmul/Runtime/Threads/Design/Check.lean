import ProverX64V3Clmul.Runtime.Threads.Design.Run
import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-!
# Sanity checks of the run relation, on a toy machine (DESIGN DRAFT)

The toy machine has a program counter and one register per thread, and a memory of numbers; its step is a
function. Checked here:

1. An example run of two threads (`atomic_run`).
2. A double claim: a pool whose claim is a load and a store has a run in which two threads take the same task
   (`racy_double`); one whose claim is one atomic add never does (`atomic_tiles`).
3. A lost wake-up: a worker that sleeps without saying so first, and a dispatcher that wakes only a worker that
   said so, has a FAIR run in which the worker sleeps for ever after the new generation (`wrong_loses`); the
   pool's protocol (say so, check the generation, sleep on the word; the dispatcher bumps the generation, sets
   the word and wakes) never leaves a worker asleep once the dispatcher is done (`right_keeps`). The second
   needs the futex's two promises: the comparison and the sleep are one step, and a wake wakes a sleeper.
-/

namespace ProverAsm.Threads.Toy

open ProverAsm.Threads

abbrev Mem := BitVec 64 → Nat
/-- A toy thread: its program counter and one register. -/
abbrev Loc := Nat × Nat

def upd (m : Mem) (a : BitVec 64) (v : Nat) : Mem := fun b ↦ if b = a then v else m b

theorem upd_self {m : Mem} {a : BitVec 64} {v : Nat} : upd m a v a = v := by simp [upd]
theorem upd_other {m : Mem} {a b : BitVec 64} {v : Nat} (h : b ≠ a) : upd m a v b = m b := by simp [upd, h]

/-- The toy machine of the program `prog`, with futex waits at `wait` and wakes at `wake`. -/
def toy (prog : Loc × Mem → Option (Loc × Mem)) (wait : Loc → Option (BitVec 64 × Nat))
    (wake : Loc → Option (BitVec 64)) : Arch Loc Mem where
  step _ s P := ∃ s', prog s = some s' ∧ P s'
  wait := wait
  wake := wake
  word m a := m a
  spawn _ _ _ _ := False

variable {p : Loc × Mem → Option (Loc × Mem)} {w : Loc → Option (BitVec 64 × Nat)} {k : Loc → Option (BitVec 64)}

theorem moves_iff {tb : BitVec 64} {s s' : Loc × Mem} : Moves (toy p w k) tb s s' ↔ p s = some s' := by
  constructor
  · rintro ⟨⟨s'', h, -⟩, h2⟩
    have := h2 (· = s'') ⟨s'', h, rfl⟩
    subst this
    exact h
  · intro h
    exact ⟨⟨s', h, trivial⟩, fun P ⟨x, hx, hP⟩ ↦ by rw [h] at hx; cases hx; exact hP⟩

theorem exec_toy {S : Sys Loc Mem} {i : Nat} {t : Thr Loc} {l : Loc} {m : Mem} (ht : S.thr i = some t)
    (hr : t.mode = .run) (hk : k t.st = none) (hw : w t.st = none) (hp : p (t.st, S.mem) = some (l, m)) :
    Step (toy p w k) i S (S.set i { t with st := l } m) :=
  .exec ht hr hk (by intro a v h; simp [toy, hw] at h) (moves_iff.2 hp)

/-- Two threads, numbers `0` and `1`, at `d` and `x`, the memory all zero. -/
def start (d x : Loc) : Sys Loc Mem :=
  ⟨fun _ ↦ 0, fun j ↦ if j = 0 then some ⟨d, 0, .run⟩ else if j = 1 then some ⟨x, 1, .run⟩ else none⟩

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

def InvC (S : Sys Loc Mem) : Prop :=
  ∃ a b, S.thr 0 = some ⟨a, 0, .run⟩ ∧ S.thr 1 = some ⟨b, 1, .run⟩ ∧ (∀ j, 2 ≤ j → S.thr j = none) ∧
    GoodC a b (S.mem ctr)

theorem invC_step {S S' : Sys Loc Mem} {i : Nat} (h : InvC S)
    (hs : Step (toy claimAtomic (fun _ ↦ none) (fun _ ↦ none)) i S S') : InvC S' := by
  obtain ⟨a, b, h0, h1, hn, hG⟩ := h
  have hi : ∀ t, S.thr i = some t → (i = 0 ∧ t = ⟨a, 0, .run⟩) ∨ (i = 1 ∧ t = ⟨b, 1, .run⟩) := by
    intro t ht
    rcases i with _ | _ | i
    · rw [h0] at ht; cases ht; exact .inl ⟨rfl, rfl⟩
    · rw [h1] at ht; cases ht; exact .inr ⟨rfl, rfl⟩
    · rw [hn _ (by omega)] at ht; cases ht
  cases hs with
  | exec ht _ _ _ hm =>
    have hm := moves_iff.1 hm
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
  | sleep _ _ hw => simp [toy] at hw
  | wake _ _ _ hk => simp [toy] at hk
  | spurious ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | resume ht hm => rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hm
  | spawn _ _ _ _ hs => exact hs.elim

/-- **The atomic claim tiles**: two threads that have claimed hold different tasks, in every reachable state. -/
theorem atomic_tiles {S : Sys Loc Mem} (h : Reach (toy claimAtomic (fun _ ↦ none) (fun _ ↦ none))
    (start (0, 0) (0, 0)) S) : ∀ r0 r1, S.thr 0 = some ⟨(1, r0), 0, .run⟩ → S.thr 1 = some ⟨(1, r1), 1, .run⟩ →
    r0 ≠ r1 := by
  have : InvC S := by
    induction h with
    | refl => exact ⟨(0, 0), (0, 0), rfl, rfl, fun j hj ↦ by simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega], by simp [GoodC, start]⟩
    | tail _ _ hs ih => exact invC_step ih hs
  obtain ⟨a, b, h0, h1, -, hG⟩ := this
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

/-- The futex wake, in both pools. -/
def wakeAt2 : Loc → Option (BitVec 64)
  | (2, _) => some pk
  | _ => none

theorem not_enabled {S : Sys Loc Mem} {i : Nat} {t : Thr Loc} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hp : p (t.st, S.mem) = none) (hw : w t.st = none) (hk : k t.st = none) : ¬ Enabled (toy p w k) i S := by
  rintro ⟨t', ht', -, S', hs⟩
  rw [ht] at ht'; cases ht'
  cases hs with
  | exec ht' _ _ _ hm => rw [ht] at ht'; cases ht'; rw [moves_iff, hp] at hm; cases hm
  | sleep ht' _ hw' => rw [ht] at ht'; cases ht'; simp [toy, hw] at hw'
  | wake _ ht' _ hk' => rw [ht] at ht'; cases ht'; simp [toy, hk] at hk'
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ _ _ _ hs => exact hs.elim

/-- **The wrong pool loses a wake-up**: from the start there is a fair run in which, for ever, the generation is
new and the worker sleeps. The worker checks the generation (`0`) and sleeps; the dispatcher bumps it, sees no
sleeper announced, and is done. -/
theorem wrong_loses : ∃ r : Run (toy wrongProg wrongWait wakeAt2), r.Fair ∧
    Reach (toy wrongProg wrongWait wakeAt2) (start (0, 0) (10, 0)) (r.s 0) ∧
    ∀ n, (r.s n).mem gen = 1 ∧ (r.s n).Asleep pk 1 := by
  have R := Reach.tail 0 (Reach.tail 0 (Reach.tail 1 (Reach.tail 1 (.refl (start (0, 0) (10, 0)))
    (exec_toy (p := wrongProg) (w := wrongWait) (k := wakeAt2) rfl rfl rfl rfl rfl))
    (Step.sleep rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)) (exec_toy rfl rfl rfl rfl rfl)
  refine ⟨⟨fun _ ↦ _, fun _ ↦ 0, fun _ ↦ .inr ⟨fun i ↦ ?_, rfl⟩⟩, fun i n ↦ ⟨n, Nat.le_refl n, .inr ?_⟩, R,
    fun _ ↦ ⟨rfl, _, rfl, rfl⟩⟩ <;>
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

def InvW (S : Sys Loc Mem) : Prop :=
  ∃ d x md, S.thr 0 = some ⟨(d, 0), 0, .run⟩ ∧ S.thr 1 = some ⟨(x, 0), 1, md⟩ ∧
    (∀ j, 2 ≤ j → S.thr j = none) ∧ GoodW d x md (S.mem gen) (S.mem flag) (S.mem pk)


theorem rightWait_eq {l : Loc} {q : BitVec 64 × Nat} (h : rightWait l = some q) : l.1 = 12 ∧ q = (pk, 0) := by
  unfold rightWait at h; split at h <;> simp_all

theorem wakeAt2_eq {l : Loc} {a : BitVec 64} (h : wakeAt2 l = some a) : l.1 = 2 ∧ a = pk := by
  unfold wakeAt2 at h; split at h <;> simp_all

theorem invW_step {S S' : Sys Loc Mem} {i : Nat} (h : InvW S) (hs : Step (toy rightProg rightWait wakeAt2) i S S') :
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
  | exec ht hr hk hw hm =>
    have hm := moves_iff.1 hm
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
  | sleep ht hr hw hv =>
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
  | @wake t a l m W inst ht hr hk hm hW hne =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hd2, rfl⟩ := wakeAt2_eq hk
      simp only at hd2
      subst hd2
      have hm := moves_iff.1 hm
      simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hW1 : (∃ a, md = .asleep a) → W 1 := by
        rintro ⟨a, ha⟩
        obtain ⟨j, hj⟩ := hne ⟨1, _, h1, by rw [ha, (has a ha).1]⟩
        rcases j with _ | _ | j
        · obtain ⟨t, htj, htm⟩ := hW 0 hj
          rw [h0] at htj; cases htj; cases htm
        · exact hj
        · obtain ⟨t, htj, -⟩ := hW _ hj
          rw [hn _ (by omega)] at htj; cases htj
      refine ⟨4, x, if W 1 then .woken else md, by simp, ?_, fun j hj ↦ by simp [n0 j hj, hn j hj], ?_⟩
      · by_cases h : W 1 <;> simp [h, h1]
      · simp only [upd_self]
        refine ⟨by omega, hx1, hx2, by simp at hg ⊢; exact hg, hf, by simp, ?_, ?_, by simp⟩
        · by_cases h : W 1
          · intro _
            obtain ⟨t, ht1, ht2⟩ := hW 1 h
            rw [h1] at ht1; cases ht1
            have ht2 : md = .asleep pk := ht2
            exact hmd (by rw [ht2]; simp)
          · simpa [h] using hmd
        · intro a ha
          by_cases h : W 1
          · simp [h] at ha
          · simp only [h, ite_false] at ha
            exact absurd (hW1 ⟨a, ha⟩) h
    · have hr' : md = .run := hr
      subst hr'
      have := (wakeAt2_eq hk).1; simp at this; omega
  | @spurious t a ht hm =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hm
    · have hm : md = .asleep a := hm
      refine ⟨d, x, .woken, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
      exact ⟨hd, hx1, hx2, hg, hf, hq, fun _ ↦ hmd (by rw [hm]; simp), fun a ha ↦ (by cases ha), h3⟩
  | resume ht hm hmv =>
    rcases hi _ ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hm
    · have hm : md = .woken := hm
      subst hm
      have hx : x = 12 := hmd (by simp)
      subst hx
      have hmv := moves_iff.1 hmv
      simp only [rightProg, Option.some.injEq, Prod.mk.injEq] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      refine ⟨d, 11, .run, by simp [Sys.set, h0], by simp [Sys.set], fun j hj ↦ by simp [Sys.set, n1 j hj, hn j hj], ?_⟩
      exact ⟨hd, by omega, by omega, hg, by simp at hf ⊢; exact hf, hq, by simp, by simp, by omega⟩
  | spawn _ _ _ _ hs => exact hs.elim

/-- **No lost wake-up**: in no reachable state is the dispatcher done while the worker sleeps. -/
theorem right_keeps {S : Sys Loc Mem} (h : Reach (toy rightProg rightWait wakeAt2) (start (0, 0) (10, 0)) S) :
    ∀ d, S.thr 0 = some ⟨(d, 0), 0, .run⟩ → 3 ≤ d → ¬ S.Asleep pk 1 := by
  have : InvW S := by
    induction h with
    | refl => exact ⟨0, 10, .run, rfl, rfl, fun j hj ↦ by simp [start, show j ≠ 0 by omega, show j ≠ 1 by omega], by simp [GoodW, start]⟩
    | tail _ _ hs ih => exact invW_step ih hs
  obtain ⟨d, x, md, h0, h1, -, hG⟩ := this
  rintro d' e0 hd ⟨t, e1, ha⟩
  rw [h0] at e0; rw [h1] at e1
  cases e0; cases e1
  have := (hG.2.2.2.2.2.2.2.1 _ ha).2
  omega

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
def joinStart : Sys Loc Mem :=
  ⟨fun a ↦ if a = gen then 5 else if a = entry then 1000 else 0,
    fun j ↦ if j = 0 then some ⟨(0, 0), 0, .run⟩ else if j = 1 then some ⟨(10, 4), 1, .run⟩ else none⟩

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

/-! ## 5: the discipline refuses an unlocked read-modify-write of a shared word -/

namespace ProverAsm.Threads.X64Check

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- An unlocked `inc` of memory is no whole access: neither locked, nor one plain load, nor one plain store. -/
theorem inc_refused [Kraken.Labels] (as : Width) (e : AddrExpr) (regs : Reg64s) (p : Std.Rco Int64) (a : BitVec 64)
    (w : Nat) : ¬ (Locked (.regular as .W64 (.inc (.mem e))) regs p a w ∨
      PlainLoad (.regular as .W64 (.inc (.mem e))) regs p a w ∨ PlainStore (.regular as .W64 (.inc (.mem e))) regs p a w) := by
  rintro (h | h | h) <;> exact h

/-- `lock incq` of the same word is one. -/
theorem lock_inc_whole [Kraken.Labels] (as : Width) (e : AddrExpr) (regs : Reg64s) (p : Std.Rco Int64) :
    Locked (.regular as .W64 (.lock .inc e)) regs p (operandAddr as e regs p) 8 :=
  ⟨rfl, rfl⟩

/-- **So an unlocked `inc` passes the discipline only as a step on its thread's own bytes**: if every directive at
the state's address is an unlocked `inc` of memory, `Access` holds only by its first case, which asks the step to
read and write `Own` and `Ro` only (the counter, shared, is in neither). -/
theorem inc_only_owned [Host] {Own Ro Oth : BitVec 64 → Prop} {st : MachineState}
    (hi : ∀ k i sz, Host.exe.program[k]? = some { directive := .instr i, size := sz } → Host.exe.addrOf k = st.pc →
      ∃ as e, i = .regular as .W64 (.inc (.mem e)))
    (h : Access Own Ro Oth st) : step1In Host.exe (fun q ↦ Own q ∨ Ro q) Own st (fun _ ↦ True) := by
  rcases h with h | ⟨a, -, -, ⟨k, i, sz, hk, -, hpc, hw⟩, -⟩
  · exact h
  · obtain ⟨as, e, rfl⟩ := hi k i sz hk hpc
    exact absurd hw (inc_refused as e _ _ a.1 a.2)

/-- **A silent store is buffered**: a byte the step writes is in its buffer entry with its value after the step,
even when that value was already in memory (`movq $0` to the counter, `exited`, the entry). So its flush can land
over another thread's later write, as on the machine. -/
theorem silent_store_buffered {exe : Executable} {st : MachineState} {d' : DataMem} {q : BitVec 64}
    (hw : Written exe st q) (_hsame : st.data.dmem.get? q = d'.get? q) : (entry exe st d').get? q = d'.get? q :=
  entry_get hw

end ProverAsm.Threads.X64Check
