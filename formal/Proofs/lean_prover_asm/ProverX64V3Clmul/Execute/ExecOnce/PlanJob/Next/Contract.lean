module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.State
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
import ProverAsm.Heavy

/-!
# `Plan::new`'s numbering iterator: `next`'s contract in a claim

`<Map<FlatMap<slice::Iter<(&[RHint], u32)>, …>, …> as Iterator>::next`, ingested as
`ProverX64V3Clmul.Execute.ExecutePlanNext`: the iterator `Plan::new::{closure#0}` collects into a task's `Vec<u32>`.
Its 72 bytes at RDI are `IterAt`; the hints left are `IterPos.rem`.

`next` takes the next hint: a witness hint's stream name found in the `FastMap` or, new, pushed to the names (`grow_one` when
full) and inserted (`reserve_rehash` when no room is left); its pops counted; the name's number returned in EDX (`Some`,
EAX `1`). Another hint sets the flag if it prints and returns `u32::MAX`. Without hints left it returns `None` (EAX `0`).

It allocates while other claims run, so its contract is an `AllocFn` (`NextFn`): its blocks are the names' and the map's; it writes
the iterator, the two headers and the flag (`nextObjs`); it reads the lists, the hints, their names `N`, and its constants.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (ReadsIn)

@[expose] public section

/-- `next`'s constants: `.LCPI557_0` and the names' `reserve_rehash` pool. -/
def nextPools : List (Label × List UInt8) := (nextPoolLabel, List.replicate 8 0 ++ List.replicate 8 0xff) :: strPools

/-- The memory `next` writes for its caller: the iterator, the state's headers and flag. -/
def nextObjs (it : BitVec 64) (a : NumHdr) : List Region := [(it, 72), (a.map, 32), (a.names, 24), (a.pr, 1)]

/-- The arguments of a call of `next` that its memory does not show: the names' bytes `N`, the lists `ls` of the environment `e`, their
hints at `hp`, the captures `a`, the iterator's place `p`, the state `(names, printing)` in its heap `h`. -/
structure NextArgs where
  N : BitVec 64 → Prop
  e : PlanEnv
  ls : List (List RHint × Nat)
  hp : Nat → BitVec 64
  a : NumHdr
  p : IterPos
  h : NumHeap
  names : List (String × Nat)
  printing : Bool

/-- The hints left at the call. -/
abbrev NextArgs.rem (y : NextArgs) : List RHint := y.p.rem y.ls

/-- **`next`'s precondition**, with `S` bytes of stack for it and its callees: the iterator at RDI, the lists, the state; fewer than `2 ^ 32`
names with the hints left; each name's pops with the hints left below `2 ^ 64`, so that no increment wraps; the objects that it writes in
`W`, apart from each other; its blocks the state's, apart; what it reads in `R`. -/
structure NextPre [Kraken.Labels] (S : Nat) (y : NextArgs) (R W : BitVec 64 → Prop) (cs : List Region) (m : MachineData) : Prop where
  fn : FnPre S R W cs m
  it : IterAt m.dmem (reg m .rdi) y.a y.e y.ls y.hp y.p
  lists : ListsAt m.dmem y.e y.ls y.hp
  num : NumAt y.N m.dmem y.a y.h y.names y.printing
  fits : y.names.length + y.rem.length < 2 ^ 32
  pops : ∀ x ∈ y.names, x.2 + y.rem.length < 2 ^ 64
  block : cs = y.h.blocks
  apart : cs.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  objs : Disjoint (nextObjs (reg m .rdi) y.a)
  wr : ∀ b ∈ nextObjs (reg m .rdi) y.a, ∀ q, InRange b.1 b.2 q → W q
  pools : HashTable.PoolsAt m.dmem nextPools
  poolsR : ∀ b ∈ HashTable.poolRegions nextPools, NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → R q
  empty : y.h.t.mask = 0 → NoWrap y.h.ctrl 16 ∧ ∀ q, InRange y.h.ctrl 16 q → R q
  names : ∀ q, y.N q → R q
  nameOf : ∀ i (hi : i < y.ls.length), ∀ j (hj : j < y.ls[i].1.length), ∀ s, y.ls[i].1[j].streamName = some s → ∀ q : BitVec 64,
    WordAt m.dmem (y.hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q.toNat → ReadsIn y.N q s.utf8ByteSize
  hints : ∀ i (hi : i < y.ls.length), ReadsIn R (y.hp i) (40 * y.ls[i].1.length) ∧ ReadsIn R (listAddr y.e i) 32

/-- **`next`'s postcondition**: with no hint left, EAX `0` and the state as it was; else EAX `1`, EDX the next hint's number (`numberOne`) and
the state after it. The iterator is past the hint. The state's heap `h'` is in the blocks `cs'` in some order, apart from each other; the map is
the empty one only if it was before, at the same address. -/
def NextPost [Kraken.Labels] (y : NextArgs) (m : MachineData) (cs' : List Region) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ p' h', cs'.Perm h'.blocks ∧ BlocksIn m'.dmem cs' ∧ cs'.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    (h'.t.mask = 0 → h'.ctrl = y.h.ctrl ∧ y.h.t.mask = 0) ∧ IterAt m'.dmem (reg m .rdi) y.a y.e y.ls y.hp p' ∧
    p'.rem y.ls = y.rem.tail ∧
    match y.rem with
    | [] => (reg m' .rax).setWidth 32 = 0#32 ∧ NumAt y.N m'.dmem y.a h' y.names y.printing
    | x :: _ => (reg m' .rax).setWidth 32 = 1#32 ∧
        (reg m' .rdx).setWidth 32 = BitVec.ofNat 32 (numberOne y.names y.printing x).2 ∧
        NumAt y.N m'.dmem y.a h' (numberOne y.names y.printing x).1.1 (numberOne y.names y.printing x).1.2

/-- **`next` in a claim**, with `S` bytes of stack: three segment ends, `reserve_rehash`'s two and `grow_one`'s. -/
def NextFn [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (stop : MachineState → Prop) : Prop :=
  ∀ y, AllocFn rt S tb stop 3 (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel) (NextPre S y) (NextPost y)

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
