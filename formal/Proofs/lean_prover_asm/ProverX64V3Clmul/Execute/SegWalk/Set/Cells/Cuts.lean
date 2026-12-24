module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the cuts

`cell_at(fp, o)?` (`execute.rs`), inlined: the cell `c = fp + o` (`fp` the word at `64(%rsp)`,
`o` R8), stored back to `64(%rsp)`; past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory`; cuts of the cells kit (`CellsKit.mkCut`). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4650` (`.LBB520_838`): the entry; `c` to `64(%rsp)`, the test;
- `4669` (`.LBB520_842`): `put`'s entry;
- after `ExecError::new` (`4663`): the error's `u32` at `200(%rsp)` to `64(%rsp)`, the `Ok` niche
  test (never `-1`) to the error exit `10452` (`.LBB520_1667`).

R8, R13, R12, R14 and R10 are the entry's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut frameWords cellS)

@[expose] public section

/-- Where the piece writes: a callee's return slot (`R - 8`), `64(%rsp)`, the error at `192`,
the fault's tag at `528`. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 80), (0, 200, 304), (0, 536, 540)]

/-- What the piece writes on its way to `put`: `c` at `64(%rsp)`. -/
def cw : List (Nat × Nat) := [(64, 8)]

/-- The entry's registers `put` reads: the value's lanes (R13, R12, R14), the segment (R10). -/
def valRegs : List (Reg64 × Sym) :=
  [(.r13, .var 13), (.r12, .var 12), (.r14, .var 14), (.r10, .var 10)]

/-- `.LBB520_838`, the entry: R8 `o`; `ExecError::new` returns to `4663`. -/
def entry : Cut2 :=
  mkCut dirtyRs 4650 ((.rsp, .ptr 0 8) :: (.r8, .var 8) :: valRegs) frameWords 4663

/-- `.LBB520_842`, `put`'s entry: `c` at `64(%rsp)`. -/
def exitPut : Cut2 := mkCut dirtyRs 4669 ((.rsp, .ptr 0 8) :: valRegs) [⟨0, 72, 8, cellS 8⟩]

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) := [(4655, 4669), (4667, 10452)]

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
