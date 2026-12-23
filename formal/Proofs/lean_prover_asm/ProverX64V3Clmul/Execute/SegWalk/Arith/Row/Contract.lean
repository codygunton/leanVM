module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: its contract

From `.LBB520_1506` (directive 9257, `RowPre`) to the back edge `.LBB520_1545` (9534): the end of
`put_counted(c, ·)`, `bump(c)` (`ensure`'s `used`, then the count of `c`'s slot, an own cell in
its page or any other `over`'s, the pending count pushed for a cell not the segment's own), then
`Machine::row(0 or 1)` and the row's push. The code, per table (`MUL` from `.LBB520_1512` (9294),
`XOR` from `.LBB520_1523` (9374)):

1. the pending counts drained into the fixups (`Fixup { row, cell, field, table }`, 12 bytes),
   `grow_one<Fixup>` when the fixups are full, the loop at `.LBB520_1515` (9331) /
   `.LBB520_1526` (9411);
2. `nbump = 0`; if the table's rows' count is a multiple of `2^14`, a new chunk of `2^14` rows
   (`malloc(393216)`, 9432 / 9484; a null pointer is `handle_alloc_error`, a stop entry) pushed to
   the chunks' `Vec` (`grow_one<Vec<Drow>>` when it is full);
3. the row's 24 bytes pushed to the last chunk, the count raised; EBP the next pc.

The callees' contracts (`Callees`): `Segment::over`, `grow_one` of `(u8, u32)` (the pending
counts), of `Fixup` and of `Vec<Drow>` (the chunks), `malloc`. `grow_one<Drow>` (a full chunk) is
never called: a chunk is full only when the count is a multiple of `2^14`, and then the code pushes
a new one first.

The contract is `RowSpec` (`Arith/Pieces.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `RawVec<(u8, u32)>::grow_one`, the pending counts' (8 bytes aligned to 4). -/
def pendGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecThmEE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `RawVec<Fixup>::grow_one` (12 bytes aligned to 4). -/
def fixupGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments5FixupE8grow_oneBS_"

/-- `RawVec<Vec<Drow>>::grow_one`, a table's chunks' (24 bytes aligned to 8); `XOR`'s and `MUL`'s
rows share `Drow`'s layout, and rustc one copy. -/
def chunksGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-- **The callees' contracts**, with `S` bytes of stack. -/
structure Callees [Host] (rt : Runtime) (S : Nat) : Prop where
  over : OverSpec rt S
  pend : GrowOneSpecFor pendGrowOneSym 8 4 rt S
  fixup : GrowOneSpecFor fixupGrowOneSym 12 4 rt S
  chunks : GrowOneSpecFor chunksGrowOneSym 24 8 rt S
  malloc : MallocSpec rt S

/-- The table of the op's row: `XOR` `0`, `MUL` `1`. -/
def tableOf (isXor : Bool) : Nat := if isXor then 0 else 1

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
