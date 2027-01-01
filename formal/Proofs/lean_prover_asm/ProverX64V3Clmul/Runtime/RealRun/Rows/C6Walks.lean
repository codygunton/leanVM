module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# The stops that the rows of C6.10 to C6.20 share

One list, so that one record serves them all. Each `id` is the function and the directive; a row that asks for one of these places takes its request from here.

- `execute_with@0`, `execute_once@0`: the entries.
- `segments_run@0`, `@44` (the head of the passes' loop, its first arrival), `@2006` (the segments' dispatch), `@2028` (after a setup of the pool), `@2131` (the segments have run), `@3625` (`finish`'s start).
- `walk_mem@0`, `walk_segment@0`: the first call of each walk.
- `walk_mem@K`, `walk_segment@K`: the first arrival at the handler of each hint and each opcode. `Xor` and `Mul` have one handler.

What the three runs reach. In the serial walk `recursion` reaches the handlers of all hints but `Print`, which no compiled plan has, and of all opcodes; `plain` and `keccak` reach `FrameAddress`, `Alloc` and `WitnessStack`, and all opcodes (`plain` but
`Keccak`). In the segments' walk `keccak` and `recursion` reach `FrameAddress` and `WitnessStack`, and all opcodes; no run reaches another hint there, so a premise at such a handler has no record. `plain` has no segments.

The row below has no theorem: it is there for its stops, and says of each that the direction flag is clear.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverX64V3Clmul.Execute

@[expose] public section

namespace C6Walks

/-- The first arrival at the directive `k` of the function with the code `F`, called `name` in the id. -/
def first (name : String) (F : List Directive) (k : Nat) : StopReq := { id := s!"{name}@{k}", sym := some (symOf F), directive := some k }

/-- A directive of `segments::run` in the call of its first entry. -/
def inRun (k : Nat) : StopReq := { first "segments_run" SegmentsRun.code k with after := some "segments_run@0", sameThread := true }

/-- The serial walk's hint handlers, by the hint's tag: `.LJTI484_0`, and for the four allocations `.LJTI484_1`. -/
def memHints : List Nat := (List.range 16).map fun t ↦ if 1 ≤ t ∧ t ≤ 4 then WalkMem.jtTarget 1 (t - 1) else WalkMem.jtTarget 0 t
def memOps : List Nat := (List.range 6).map (WalkMem.jtTarget 2)

def stops : List StopReq :=
  [first "execute_with" ExecuteExecuteWith.code 0, first "execute_once" ExecuteExecuteOnce.code 0, first "segments_run" SegmentsRun.code 0] ++ [44, 2006, 2028, 2131, 3625].map inRun ++
    (0 :: (memHints ++ memOps).eraseDups).map (first "walk_mem" ExecuteMem.code) ++ (0 :: (SegWalk.Loop.hintEntries ++ SegWalk.Loop.opEntries).eraseDups).map (first "walk_segment" SegmentsSegment.code)

end C6Walks

def rowC6Walks : Row :=
  { id := "test:c6Walks", thm := "none", stops := C6Walks.stops, premises := C6Walks.stops.map fun q ↦ atStop q.id s!"+ {q.id}: DF is clear" dfB fun _ ↦ "DF is set" }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
