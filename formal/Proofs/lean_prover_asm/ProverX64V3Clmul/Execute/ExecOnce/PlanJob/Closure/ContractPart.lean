module

public import Bridge.Elf.X64.Host
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverAsm.Model.End.ProgramLaws
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Execute.Plan
public import ProverAsm.Runtime.AllocCalleeDef
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCalleesPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.StatePart
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import ProverAsm.Heavy

/-!
# Part of `Contract` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Contract`:
`ClosArgs`, `prevBlocks`, `PartIn`, `ClosPre`, `ClosPost`, `endsFrom`, `closEnds`, `ClosFn`, `mem_prevBlocks`.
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
def prevBlocks (hs : Nat → PartHdr) (start t : Nat) : List Region := (List.range' start (t - start)).flatMap fun t' ↦
    (hs t').blocks

/-- **A part in its slot**, each name's bytes among `N`. -/
def PartIn (N : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (h : PartHdr) (part : List (String × Nat) × List Nat ×
    Bool) : Prop :=
  PartAt d a h part ∧ PartNamesIn N d h part.1

/-- **The closure's precondition**, with `S` bytes of stack: the environment at RDI, the tasks in RSI and RDX; the words
of the captures, the
lists, the hints and their names, the constants among `R`; the slots `W`'s; fewer than `2 ^ 32` hints; no block. -/
structure ClosPre [Kraken.Labels] (S : Nat) (y : ClosArgs) (R W : BitVec 64 → Prop) (cs : List Region)
    (m : MachineData) : Prop where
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
def ClosPost [Kraken.Labels] (y : ClosArgs) (m : MachineData) (cs' : List Region) (m' : MachineData) : Prop :=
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
  ∀ y, AllocFn rt S tb stop (closEnds y) (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
      (ClosPre S y) (ClosPost y)

end

public section

theorem mem_prevBlocks {hs : Nat → PartHdr} {start t : Nat} {b : Region} :
    b ∈ prevBlocks hs start t ↔ ∃ t', start ≤ t' ∧ t' < t ∧ b ∈ (hs t').blocks := by
  simp only [prevBlocks, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨t', ⟨h1, h2⟩, h⟩; exact ⟨t', h1, by omega, h⟩
  · rintro ⟨t', h1, h2, h⟩; exact ⟨t', ⟨h1, by omega⟩, h⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
