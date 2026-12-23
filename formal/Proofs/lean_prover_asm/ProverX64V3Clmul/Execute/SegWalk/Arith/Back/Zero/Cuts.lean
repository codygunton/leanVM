module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s zero error: the cuts

`MUL`'s back-solve through a zero word (`.LBB520_1270`, directive 10497): the fault's tag `4`
(`BackSolveThroughZero`) to `528(%rsp)`, then `ExecError::new(192(%rsp), program, pc, 528(%rsp))`
(10504), the program the word at `88(%rsp)`, the pc the `u32` at `12(%rsp)`; after the call
(10505) `jmp .LBB520_1575`, the back-solve's error exit (9807).

The cuts are the cells kit's (`CellsKit.mkCut`): region 0 the frame below the loop's RSP `R`
(ghost 17),
ghosts `31` the program, `32` the pc.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `.LBB520_1270`: the program at `88(%rsp)`, the pc at `12(%rsp)`; `ExecError::new` returns to
`10505`. -/
def entry : Cut2 :=
  CellsKit.mkCut Cells.dirtyRs 10497 [(.rsp, .ptr 0 8)] [⟨0, 96, 8, .var 31⟩, ⟨0, 20, 4, .var 32⟩]
    10505

/-- The jump after the call: `jmp .LBB520_1575` (10505). -/
def jt : List (Nat × Nat) := [(10505, 9807)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero
