module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the cuts

`cell_at(fp, a)?`, `cell_at(fp, b)?`, `cell_at(fp, c)?` (`execute.rs`), inlined: each cell
`fp + o` (`fp` the word at `64(%rsp)`), past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory`; cuts of the cells kit (`CellsKit.mkCut`). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4510` (`.LBB520_809`): the entry; `aa = fp + a` (R8) in R12, the tag (DIL) to `112(%rsp)`;
- `4531` (`.LBB520_813`): `ab = fp + b` (R13D) in RBP;
- `4549` (`.LBB520_817`): `ac = fp + c` (`48(%rsp)`) back to `48(%rsp)`;
- `4567` (`.LBB520_821`): `back`'s entry;
- after each `ExecError::new` (`4523`, `4541`, `4560`): the `Ok` niche test (never `-1`) to the
  error exit `9660` (`.LBB520_1555`), `9927` (`_1587`), `9884` (`_1583`).

R8, R13, RDI and R10 are the entry's (ghosts `8`, `13`, `5`, `10`); ghost 33 is the word at
`48(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut frameWords siteRegs xWord cellS cellLoS
  cellHiS)

@[expose] public section

/-- Where the piece writes: a callee's return slot (`R - 8`), `48(%rsp)`, the tag at `112`, the
error at `192`, the fault's tag at `528`. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 120, 121), (0, 200, 304), (0, 536, 540)]

/-- What the piece writes on its way to `back`: `ac` at `48(%rsp)`, the tag at `112`. -/
def cw : List (Nat × Nat) := [(48, 8), (112, 1)]

/-- The tag, DIL. -/
def tagS : Sym := .un .trunc .W8 (.var 5)

/-- `.LBB520_809`, the entry: R8 `a`, R13 the op's word at `8`, DIL the tag, R10 the segment,
`48(%rsp)` the op's `c`; `ExecError::new` returns to `4523`. -/
def entry : Cut2 :=
  mkCut dirtyRs 4510
    [(.rsp, .ptr 0 8), (.r8, .var 8), (.r13, .var 13), (.rdi, .var 5), (.r10, .var 10)]
    (frameWords ++ [xWord 48]) 4523

/-- `.LBB520_813`, `aa` below `MAX_CELLS`: R12 `aa`, the tag at `112`, the site's arguments;
`ExecError::new` returns to `4541`. -/
def cutB : Cut2 :=
  mkCut dirtyRs 4531 ([(.rsp, .ptr 0 8), (.r12, cellS 8), (.r13, .var 13), (.rdi, .var 5),
    (.r10, .var 10)] ++ siteRegs)
    (frameWords ++ [xWord 48, ⟨0, 120, 1, tagS⟩]) 4541

/-- `.LBB520_817`, `ab` too: RBP `ab`; `ExecError::new` returns to `4560`. -/
def cutC : Cut2 :=
  mkCut dirtyRs 4549 ([(.rsp, .ptr 0 8), (.r12, cellS 8), (.rbp, cellLoS 13), (.rdi, .var 5),
    (.r10, .var 10)] ++ siteRegs)
    (frameWords ++ [xWord 48, ⟨0, 120, 1, tagS⟩]) 4560

/-- `.LBB520_821`, `back`'s entry: R12 `aa`, RBP `ab`, `ac` at `48(%rsp)`, DIL and `112` the
tag, R10 the segment. -/
def exitBack : Cut2 :=
  mkCut dirtyRs 4567 [(.rsp, .ptr 0 8), (.r12, cellS 8), (.rbp, cellLoS 13), (.rdi, .var 5),
    (.r10, .var 10)]
    [⟨0, 56, 8, cellHiS 33⟩, ⟨0, 120, 1, tagS⟩]

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4517, 4531), (4526, 9660), (4535, 4549), (4544, 9927), (4554, 4567), (4564, 9884)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
