module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a3`: the cuts

`a3 = cell_at(fp, o3)?` (6485 to 6503), on the cells kit's frame (`CellsKit.mkCut`): `o3` the
word at `48(%rsp)` (ghost 33, `xWord 48`), `fp` the word at `64(%rsp)`. Below `MAX_CELLS` the
cell is stored back at `48(%rsp)` and the write's entry (6503) follows; past it, `ExecError::new`
returns to 6498, which stores the error's `u32` at `48(%rsp)` and jumps to the error exit 9884.
RBP (the pc's `pc + 2`) is kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut frameWords xWord cellHiS)

@[expose] public section

/-- Where the piece writes: a callee's return slot (`R - 8`), `48(%rsp)`, the error at `192`,
the fault's tag at `528`. -/
def dirtyA3 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 56, 64), (0, 200, 304), (0, 536, 540)]

/-- What the piece writes on its way to the write: `a3` at `48(%rsp)`. -/
def cw : List (Nat × Nat) := [(48, 8)]

/-- The registers the piece keeps: RSP, RBP. -/
def keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx)]

/-- `.LBB520_1050`, the entry: `o3` at `48(%rsp)`; `ExecError::new` returns to 6498. -/
def entry : Cut2 := mkCut dirtyA3 6485 keepR (frameWords ++ [xWord 48]) 6498

/-- `.LBB520_1053`, the write's entry: `a3 = o3 + fp` at `48(%rsp)`. -/
def exitW : Cut2 := mkCut dirtyA3 6503 keepR [⟨0, 56, 8, cellHiS 33⟩]

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) := [(6490, 6503), (6502, 9884)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A3
