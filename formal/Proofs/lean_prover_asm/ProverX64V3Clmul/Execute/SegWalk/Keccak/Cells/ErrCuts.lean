module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Call
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the error paths' cuts

A cell past `MAX_CELLS`: from 4756 (the first `at`) `ExecError::new` of `OutOfMemory` with the
error at `528(%rsp)` and the fault at `1536(%rsp)`, back at 4761, the niche's `jne` to
`.LBB520_1551` (9604); from 4771 (the second `at`) the error at `848(%rsp)` and the fault at
`528(%rsp)`, back at 4776, the niche's `je .LBB520_846` (4742) or the `jmp` to `.LBB520_854`
(9616). RSI and EDX, `ExecError::new`'s site arguments, are loaded before the cuts
(`CellsKit.siteRegs`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut siteRegs)

@[expose] public section

/-- The first path's writes (region 0 from `R - 8`): the return slot, the error at `528(%rsp)`,
the fault's tag at `1536(%rsp)`. -/
def dl1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 640), (0, 1544, 1548)]

/-- The second path's writes: the return slot, the fault's tag at `528(%rsp)`, the error at
`848(%rsp)`. -/
def dl2 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540), (0, 856, 960)]

/-- The paths' jumps: the niche's `jne .LBB520_1551` (4764), `je .LBB520_846` (4779),
`jmp .LBB520_854` (4780). -/
def jtE : List (Nat × Nat) := [(4764, 9604), (4779, 4742), (4780, 9616)]

/-- **The first `at` past `MAX_CELLS`** (4756): RSI, RDX the site's; `ExecError::new` returns to
4761. -/
abbrev E1 : Cut2 := mkCut dl1 4756 ((.rsp, .ptr 0 8) :: siteRegs) [] 4761

/-- **After the first path's `ExecError::new`** (4761), the error at `528(%rsp)`. -/
abbrev A1 : Cut2 := ErrKit.afterErrAt dl1 4761 528

/-- **The second `at` past `MAX_CELLS`** (4771); `ExecError::new` returns to 4776. -/
abbrev E2 : Cut2 := mkCut dl2 4771 ((.rsp, .ptr 0 8) :: siteRegs) [] 4776

/-- **After the second path's `ExecError::new`** (4776), the error at `848(%rsp)`. -/
abbrev A2 : Cut2 := ErrKit.afterErrAt dl2 4776 848

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
