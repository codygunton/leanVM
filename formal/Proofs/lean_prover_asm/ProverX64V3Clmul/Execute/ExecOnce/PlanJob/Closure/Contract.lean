module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
import ProverAsm.Heavy

/-!
# `Plan::new`'s claim: the closure's contract

`parallel::for_each`'s closure for `Plan::new::{closure#0}`, ingested as `ProverX64V3Clmul.Execute.ExecutePlanClosure0`: for the tasks
`[start, stop)` of a claim it numbers each task's hints (`numberTask`) and writes the task's part, 56 bytes, to its slot.

- `ClosArgs`, `ClosPre`, `ClosPost`: the call; the entry; the return, at which the claim keeps the parts' blocks (`prevBlocks`).
- `closEnds`: the segment ends, `4 (h + 1)` for a task of `h` hints: three for each call of `next`, one of the allocator after it.
- `ClosFn`: the contract, an `AllocFn`.
- The model: `NumInv`, `numberTask_concat`, `rem_task`, `taskHints_length_le`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (ReadsIn)

@[expose] public section

/-- The arguments of a claim: the environment `e`, its lists `ls`, their hints at `hp`, the tasks `[start, stop)`. -/
structure ClosArgs where
  e : PlanEnv
  ls : List (List RHint × Nat)
  hp : Nat → BitVec 64
  start : Nat
  stop : Nat

/-- The blocks of the parts of the tasks `[start, t)`. -/
def prevBlocks (hs : Nat → PartHdr) (start t : Nat) : List Region := (List.range' start (t - start)).flatMap fun t' ↦ (hs t').blocks

/-- **A part in its slot**, each name's bytes among `N`. -/
def PartIn (N : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (h : PartHdr) (part : List (String × Nat) × List Nat × Bool) : Prop :=
  PartAt d a h part ∧ PartNamesIn N d h part.1

/-- **The closure's precondition**, with `S` bytes of stack: the environment at RDI, the tasks in RSI and RDX; the words of the captures, the
lists, the hints and their names, the constants among `R`; the slots `W`'s; fewer than `2 ^ 32` hints; no block. -/
structure ClosPre [Host] (S : Nat) (y : ClosArgs) (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  fn : FnPre S R W cs m
  gotStack : ∀ q, scratchRet m S q → GotApart q 1
  block : cs = []
  rdi : reg m .rdi = y.e.env
  rsi : reg m .rsi = BitVec.ofNat 64 y.start
  rdx : reg m .rdx = BitVec.ofNat 64 y.stop
  tasks : y.stop ≤ y.e.tasks
  start : y.start < 2 ^ 64
  words : ∀ w ∈ y.e.words, WordAt m.dmem w.1 8 w.2 ∧ NoWrap w.1 8 ∧ ReadsIn R w.1 8
  lists : ListsAt m.dmem y.e y.ls y.hp
  hints : ∀ i (hi : i < y.ls.length), ReadsIn R (y.hp i) (40 * y.ls[i].1.length) ∧ ReadsIn R (listAddr y.e i) 32
  names : ∀ q, HintNames m.dmem y.ls y.hp q → R q
  few : (y.ls.flatMap (·.1)).length < 2 ^ 32
  consts : PlanConsts m.dmem
  constsR : ∀ b ∈ planConstRegions, NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → R q
  slotsNW : NoWrap (y.e.slot y.start) (56 * (y.stop - y.start))
  wr : ∀ q, y.e.Slots y.start y.stop q → W q

/-- **The closure's postcondition**: each task's part is in its slot; the claim's blocks are the parts'. -/
def ClosPost [Host] (y : ClosArgs) (m : MachineData) (cs' : List Region) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ hs, cs'.Perm (prevBlocks hs y.start y.stop) ∧ BlocksIn m'.dmem cs' ∧
    cs'.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧ ∀ t, y.start ≤ t → t < y.stop →
      PartIn (HintNames m.dmem y.ls y.hp) m'.dmem (y.e.slot t) (hs t) (numberTask (taskHints y.ls t))

/-- The segment ends of the tasks `[t, t + n)`. -/
def endsFrom (ls : List (List RHint × Nat)) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 4 * ((taskHints ls t).length + 1) + endsFrom ls (t + 1) n

/-- The closure's segment ends. -/
def closEnds (y : ClosArgs) : Nat := endsFrom y.ls y.start (y.stop - y.start)

/-- **The closure in a claim**, with `S` bytes of stack. -/
def ClosFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) : Prop :=
  ∀ y, AllocFn rt S tb stop (closEnds y) (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel) (ClosPre S y) (ClosPost y)

/-- **The closure's contract in a claim of a dispatch**: its only stop is a failed allocation, with the cause that the contract of the pool asks for (`orCause`). -/
def ClosFns [H : Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (Cs : MachineState → Prop) : Prop :=
  (∀ st, allocN H st → Cs st) ∧ ∀ short : Prop, @ClosFn (Host.because short) rt S tb (orCause allocN Cs short)

/-- On the caller's own thread the cause is the host's. -/
theorem ClosFns.here [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {Cs : MachineState → Prop} (h : ClosFns rt S tb Cs) : ClosFn rt S tb Cs := by
  have h1 := h.2 Host.refuses
  rwa [show orCause allocN Cs Host.refuses = Cs from funext fun st ↦ propext ⟨fun hs ↦ hs.elim (h.1 st) id, .inr⟩] at h1

/-! ## The model -/

/-- The numbering's bounds after `n` hints. -/
structure NumInv (st : List (String × Nat) × List Nat × Bool) (n : Nat) : Prop where
  names : st.1.length ≤ n
  ids : st.2.1.length = n
  pops : ∀ x ∈ st.1, x.2 ≤ n
  vals : ∀ v ∈ st.2.1, v < st.1.length ∨ v = noMark

end

public section

theorem numberTask_concat (hs : List RHint) (x : RHint) : numberTask (hs ++ [x]) = numberStep (numberTask hs) x := by
  simp [numberTask, List.foldl_append]

theorem NumInv.step {st : List (String × Nat) × List Nat × Bool} {n : Nat} (h : NumInv st n) (x : RHint) :
    NumInv (numberStep st x) (n + 1) := by
  obtain ⟨names, ids, pr⟩ := st
  obtain ⟨h1, h2, h3, h4⟩ := h
  replace h1 : names.length ≤ n := h1
  replace h2 : ids.length = n := h2
  replace h3 : ∀ x ∈ names, x.2 ≤ n := h3
  replace h4 : ∀ v ∈ ids, v < names.length ∨ v = noMark := h4
  rw [numberStep_eq]
  rcases hx : x.streamName with _ | k
  · rw [numberOne_other hx]
    refine ⟨Nat.le_succ_of_le h1, by simp [h2], fun y hy ↦ Nat.le_succ_of_le (h3 y hy), fun v hv ↦ ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hv
    exact hv.elim (h4 v) .inr
  · rcases hm : nameMap names k with _ | s
    · rw [numberOne_new hx hm]
      refine ⟨by simp; omega, by simp [h2], fun y hy ↦ ?_, fun v hv ↦ ?_⟩
      · rcases List.mem_append.mp hy with hy | hy
        · exact Nat.le_succ_of_le (h3 y hy)
        · obtain rfl := List.mem_singleton.mp hy
          exact Nat.le_add_left 1 n
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at hv ⊢
        rcases hv with hv | rfl
        · exact (h4 v hv).imp_left fun h ↦ by omega
        · exact .inl (Nat.lt_succ_self _)
    · rw [numberOne_found hx hm]
      obtain ⟨hs, -⟩ := nameMap_some hm
      refine ⟨by simp; omega, by simp [h2], fun y hy ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have hi' : i < names.length := by simpa using hi
        have := h3 _ (List.getElem_mem hi')
        change ((names.modify s fun p ↦ (p.1, p.2 + 1))[i]'hi).2 ≤ n + 1
        rw [List.getElem_modify]
        split
        · exact Nat.succ_le_succ this
        · exact Nat.le_succ_of_le this
      · simp only [List.mem_append, List.mem_singleton, List.length_modify] at hv ⊢
        rcases hv with hv | rfl
        · exact h4 v hv
        · exact .inl hs

theorem numInv_foldl : ∀ (hs : List RHint) (st : List (String × Nat) × List Nat × Bool) (n : Nat), NumInv st n →
    NumInv (hs.foldl numberStep st) (n + hs.length)
  | [], _, _, h => h
  | x :: hs, st, n, h => by
    rw [List.foldl_cons, List.length_cons, show n + (hs.length + 1) = n + 1 + hs.length by omega]
    exact numInv_foldl hs _ _ (h.step x)

/-- **The numbering's bounds** after the hints `hs`. -/
theorem numberTask_inv (hs : List RHint) : NumInv (numberTask hs) hs.length := by
  have := numInv_foldl hs ([], [], false) 0 ⟨Nat.le_refl 0, rfl, fun x hx ↦ (List.not_mem_nil hx).elim, fun x hx ↦ (List.not_mem_nil hx).elim⟩
  rwa [Nat.zero_add] at this

/-- **The iterator at a task's start has the task's hints left.** -/
theorem rem_task (ls : List (List RHint × Nat)) {t : Nat} :
    (IterPos.mk (listsPerTask * t) (min (listsPerTask * t + listsPerTask) ls.length) none).rem ls = taskHints ls t := by
  simp only [IterPos.rem, List.nil_append, taskHints]
  have hl : (ls.drop (listsPerTask * t)).length = ls.length - listsPerTask * t := List.length_drop
  have hmin : min (listsPerTask * t + listsPerTask) ls.length - listsPerTask * t = min listsPerTask (ls.drop (listsPerTask * t)).length := by
    rw [hl]; omega
  rw [hmin, ← List.take_take, List.take_length, Nat.mul_comm]

/-- **A task's hints are among all the lists'.** -/
theorem taskHints_length_le (ls : List (List RHint × Nat)) (t : Nat) : (taskHints ls t).length ≤ (ls.flatMap (·.1)).length := by
  have h : ls = ls.take (t * listsPerTask) ++ ((ls.drop (t * listsPerTask)).take listsPerTask ++
      (ls.drop (t * listsPerTask)).drop listsPerTask) := by
    rw [List.take_append_drop, List.take_append_drop]
  conv => rhs; rw [h]
  simp only [taskHints, List.flatMap_append, List.length_append]
  omega

theorem mem_prevBlocks {hs : Nat → PartHdr} {start t : Nat} {b : Region} :
    b ∈ prevBlocks hs start t ↔ ∃ t', start ≤ t' ∧ t' < t ∧ b ∈ (hs t').blocks := by
  simp only [prevBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨t', ⟨h1, h2⟩, h⟩; exact ⟨t', h1, by omega, h⟩
  · rintro ⟨t', h1, h2, h⟩; exact ⟨t', ⟨h1, by omega⟩, h⟩

/-- The parts' blocks after one more task. -/
theorem prevBlocks_succ {hs hs' : Nat → PartHdr} {start t : Nat} (h : start ≤ t) (he : ∀ t' < t, hs' t' = hs t') :
    prevBlocks hs' start (t + 1) = prevBlocks hs start t ++ (hs' t).blocks := by
  unfold prevBlocks
  rw [show t + 1 - start = (t - start) + 1 by omega, List.range'_1_concat, List.flatMap_append, show start + (t - start) = t by omega]
  congr 1
  · refine List.flatMap_congr fun t' ht ↦ ?_
    rw [he t' (by have := List.mem_range'_1.mp ht; omega)]
  · simp

end

#guard_axioms numberTask_inv

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
