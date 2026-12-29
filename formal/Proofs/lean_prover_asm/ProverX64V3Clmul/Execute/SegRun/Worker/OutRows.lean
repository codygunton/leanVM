module

public import ProverX64V3Clmul.Execute.WalkMem.InsMatch
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverAsm.Model.Segments.SegEmits

/-!
# What a segment's output holds in its rows (x86-64)

`OutRows` is the content of an output's `RowSet` (`segments::Out`, at its byte `48`): the rows of its
segment's walk (`SegRows`) and no other, each table's in the order the walk pushed them, with the
counts the segment reads, before `finish` makes them serial.

`RowsRan` is the clause of `walk::<Segment>`'s postcondition (`SegWalkPost`), `OutRowsRan` the
worker's: the output of segment `c` holds the rows of `SegRows` from the segment's start.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (LeanIsaProgram)
open ProverAsm.Model.Execute (Plan WalkState GPowTable PassRow)
open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable SegOut SegRows Stop segInit)
open ProverAsm.Model.Trace (rowCounts)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt rowSetBlocks rowBytes rowFields rowAddr tableHdr
  tableOf InsMatch)

@[expose] public section

/-- **Table `j`'s rows among a segment's rows `rs`**, in order: each row's fields (`rowFields`) with the
counts `mc` and the bytecode counts `bc` the segment read before the pass. -/
def passRows (j : Nat) (rs : List PassRow) : List (List (Nat × Nat × Nat)) :=
  (rs.filter fun r ↦ tableOf r.emit.ins = j).map fun r ↦
    rowFields r.emit (rowCounts r.emit r.mc) (r.bc r.emit.pc.toNat)

theorem passRows_append (j : Nat) (rs rs' : List PassRow) :
    passRows j (rs ++ rs') = passRows j rs ++ passRows j rs' := by
  simp only [passRows, List.filter_append, List.map_append]

/-- **The `RowSet` at `rw`, of shape `rh`, holds the rows `rs`** and no other: each table as many rows
as `rs` has on it, each row's fields in place. -/
def OutRows (d : DataMem) (rw : BitVec 64) (rh : List RowsHdr) (rs : List PassRow) : Prop :=
  rh.length = 6 ∧ ∀ j < 6,
    RowsAt d (rw + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) (passRows j rs).length ∧
      ∀ i fs, (passRows j rs)[i]? = some fs → ∀ f ∈ fs,
        WordAt d (rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- **A `RowSet`'s `Vec`s are aligned**, by its headers: each table's chunks' `Vec` is at an address that is not `0`
and a multiple of 8 (its own, or `Vec::new`'s dangling one), and so is each chunk's. The allocator gives it. -/
def RhAligned (rh : List RowsHdr) : Prop :=
  ∀ r ∈ rh, (r.outer.ptr ≠ 0 ∧ r.outer.ptr.toNat % 8 = 0) ∧ ∀ v ∈ r.chunks, v.ptr.toNat % 8 = 0

/-- **The `RowSet` at `rw` holds the rows of the walk to `stop` from `x`**, its blocks among `bl` in order and aligned, for
every program the plan is compiled from (`InsMatch`). -/
def RowsRan {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (stop : Stop)
    (x : WalkState T × SegOut) (rw : BitVec 64) (bl : List Region) (d : DataMem) : Prop :=
  ∀ prog : LeanIsaProgram, InsMatch plan prog → ∃ rs rh,
    SegRows plan prog stop x rs ∧ OutRows d rw rh rs ∧ (rowSetBlocks rh).Sublist bl ∧ RhAligned rh

/-- **Segment `c`'s output, at `o`, holds its walk's rows** (`RowsRan`): from the state `s` at the
segment's start, the bounds `bs`. -/
def OutRowsRan {T : Type} [GPowTable T] [SharedGPowTable T] (plan : Plan) (s : WalkState T)
    (p : Prediction Arg) (bs : List Nat) (c : Nat) (o : BitVec 64) (bl : List Region) (d : DataMem) :
    Prop :=
  RowsRan plan (p.stop (bs.getD (c + 1) 0)) (segInit s p bs c) (o + 48#64) bl d

end

end ProverX64V3Clmul.Execute.SegRun
