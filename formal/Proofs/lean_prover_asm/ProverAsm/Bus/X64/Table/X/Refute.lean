module

public import ProverAsm.Bus.X64.Table.X.Cuts
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# `X`'s refuted leaves

A walk's leaf is taken only when its conditions hold (`CondsOk`). The leaves of `X`'s walks at the
refuted stops (`refuted`) each carry a condition on a word the cut's facts fix (`Runtime/Publish`,
`Runtime/Join`):

| stop | condition | the fact |
| --- | --- | --- |
| 2823 | `TOPOLOGY`'s `Once` word (offset 16) not `0` | `TopologyAt.once` |
| 2827 | `POOL`'s `Once` word (offset 8) not `0` | `PoolAt.once` |
| 2832, 2848 | the dispatch lock's (the panic lock's) `cmpxchg` failed: its word not `0` | `PoolAt.lock`, `JoinAt` |
| 2839, 2854, 2894, 2907 | `GLOBAL_PANIC_COUNT` shifted left not `0` | `NoPanic` |
| 5780, 5798 | a lock's poison byte not `0` | `PoolAt.poison`, `JoinAt.panicPoison` |
| 5788 | no worker | `PoolAt.workers` |
| 5852 | a panic payload (the word at `p + 552`, or ghost 115 after a futex wake) | `JoinAt.payload` |
| 2885 | the dispatch lock's word `2` | `JoinAt.lock` (`1`) |

`refTable` lists each refuted stop with the condition its leaves take first (their conditions'
head), over the regions every cut of `X` from the publication on has: `TOPOLOGY` (19), `POOL` (20),
`GLOBAL_PANIC_COUNT` (21), the pool (24). `refOk` checks a walk's leaves against it (each walk
module decides it); `refOk_head` gives a leaf's condition; the `cond_*` lemmas evaluate the
conditions from the words, so a leaf at a refuted stop is not taken (`not_condsOk`). The dispatch
lock's futex wake (2885) is a cut, not refuted: a waiter can be there.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Commit.X64.Finish (load_of_wordAt)

@[expose] public section

variable [Kraken.Labels]

/-- **A condition of a taken leaf holds.** -/
theorem condsOk_mem {env : Env} : ∀ {cs : List (SBool × Bool)}, CondsOk env cs →
    ∀ {c : SBool × Bool}, c ∈ cs → c.1.eval env = c.2
  | [], _, _, hc => by cases hc
  | _ :: _, h, _, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact condsOk_mem h.2 hc

/-- A leaf whose conditions include `(c, b)` with `c` evaluating to `!b` is not taken. -/
theorem not_condsOk {env : Env} {cs : List (SBool × Bool)} {c : SBool} {b : Bool} (hc : (c, b) ∈ cs)
    (he : c.eval env = !b) : ¬CondsOk env cs := fun h => by
  have := condsOk_mem h hc
  rw [he] at this
  cases b <;> cases this

/-- The 4-byte word `w` tested: `w & w ≠ 0`. -/
def nz32 (s : Sym) : SBool := .not (.cmp .eq .W32 (.bin .and .W32 s s) (.lit 0))

/-- **A 4-byte word that is `0` tests `0`.** -/
theorem cond_nz32 {env : Env} {r o : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 0) :
    (nz32 (.load r o 4)).eval env = false := by
  simp only [nz32, SBool.eval, Sym.eval, load_of_wordAt h]
  decide

/-- The `cmpxchg` of a lock word from `0`: `0 = w`. -/
def cas0 (s : Sym) : SBool := .cmp .eq .W32 (.lit 0) s

/-- **A free lock's `cmpxchg` succeeds.** -/
theorem cond_cas0 {env : Env} {r o : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 0) :
    (cas0 (.load r o 4)).eval env = true := by
  simp only [cas0, SBool.eval, Sym.eval, load_of_wordAt h]
  decide

/-- `GLOBAL_PANIC_COUNT`'s test: its word shifted left by one, not `0`. -/
def gpc (s : Sym) : SBool :=
  .not (.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 s (.lit 1)) (.bin .shl .W64 s (.lit 1))) (.lit 0))

/-- **No thread panicking**: the panic count's test is false. -/
theorem cond_gpc {env : Env} {r : Nat} (h : WordAt env.mem0 (env.base r) 8 0) :
    (gpc (.load r 0 8)).eval env = false := by
  have h' : WordAt env.mem0 (env.base r + BitVec.ofNat 64 0) 8 0 := by rwa [BitVec.add_zero]
  simp only [gpc, SBool.eval, Sym.eval, load_of_wordAt h']
  decide

/-- A poison byte's test: the byte zero-extended, not `0`. -/
def poison (s : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 s) (.un (.zext .W8) .W32 s)) (.lit 0))

/-- **A lock not poisoned**: its poison byte's test is false. -/
theorem cond_poison {env : Env} {r o : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 1 0) :
    (poison (.load r o 1)).eval env = false := by
  simp only [poison, SBool.eval, Sym.eval, load_of_wordAt h]
  decide

/-- An 8-byte word's test against `0`: `w & w = 0`. -/
def z64 (s : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)

/-- **A word that is not `0` does not test `0`.** -/
theorem cond_z64_pos {env : Env} {r o v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v)
    (h0 : 0 < v) (hv : v < 2 ^ 64) : (z64 (.load r o 8)).eval env = false := by
  have hne : BitVec.ofNat 64 v ≠ 0#64 := fun he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    simp at this
    omega
  simp only [z64, SBool.eval, Sym.eval, load_of_wordAt h, CmpOp.apply, BinOp.apply, BitVec.and_self, low,
    BitVec.setWidth_eq]
  simpa using hne

/-- **A word that is `0` tests `0`.** -/
theorem cond_z64_zero {env : Env} {r o : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 0) :
    (z64 (.load r o 8)).eval env = true := by
  simp only [z64, SBool.eval, Sym.eval, load_of_wordAt h]
  decide

/-- The dispatch lock's word tested against `2` (a waiter). -/
def is2 (s : Sym) : SBool := .cmp .eq .W32 s (.lit 2)

/-- **A lock word `1` has no waiter.** -/
theorem cond_is2 {env : Env} {r o : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 1) :
    (is2 (.load r o 4)).eval env = false := by
  simp only [is2, SBool.eval, Sym.eval, load_of_wordAt h]
  decide

/-- **The refuted stops** and the condition (first of its leaf's conditions) under which a walk
reaches each. -/
def refTable : List (Nat × SBool × Bool) :=
  [(2823, nz32 (.load 19 16 4), true), (2827, nz32 (.load 20 8 4), true),
    (2832, cas0 (.load 24 536 4), false), (2848, cas0 (.load 24 544 4), false),
    (2839, gpc (.load 21 0 8), true), (2854, gpc (.load 21 0 8), true),
    (2894, gpc (.load 21 0 8), true), (2907, gpc (.load 21 0 8), true),
    (5780, poison (.load 24 540 1), true), (5798, poison (.load 24 548 1), true),
    (5788, z64 (.load 24 584 8), true), (5852, z64 (.load 24 552 8), false),
    (5852, z64 (.var 115), false)]

omit [Kraken.Labels] in
/-- `refTable` covers `refuted`. -/
theorem refTable_stops : (refTable.map (·.1)).eraseDups.Perm refuted := by decide +kernel

/-- A walk whose every leaf at a refuted stop takes one of that stop's conditions first. -/
def refOk : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => !refuted.contains n || refTable.any fun q => q.1 == n && decide (l.conds.head? = some q.2)
    | _ => true
  | none => false

omit [Kraken.Labels] in
/-- **A leaf at a refuted stop** takes one of the stop's conditions first. -/
theorem refOk_head {lv : List Leaf} (h : refOk (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat}
    (hs : l.stop = .at n) (hn : n ∈ refuted) : ∃ q ∈ refTable, q.1 = n ∧ l.conds.head? = some q.2 := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs] at h'
  rw [List.contains_iff_mem.mpr hn, Bool.not_true, Bool.false_or] at h'
  obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp h'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    exact ⟨q, hq, hq'.1, hq'.2⟩

end

end ProverAsm.Bus.X64.Table.X
