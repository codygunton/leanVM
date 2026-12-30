module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the cell `a1`'s cuts

From the handler's entry (4602, `.LBB520_829`) on the cells kit's frame (`CellsKit.mkCut`): the
mode byte (R11B) stored at `144(%rsp)`, `a1 = fp + o1` (R8 `o1`) into R12 and tested against
`MAX_CELLS`; below, the read's entry (4620); past it, `ExecError::new` returns to 4615, which
copies the error's `u32` into R12D and jumps to the error exit 9660.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (mkCut frameWords cellS)

@[expose] public section

/-- Where the piece writes: a callee's return slot (`R - 8`), the mode byte at `144(%rsp)`, the
error at `192`, the fault's tag at `528`. -/
def dl0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 153), (0, 200, 304), (0, 536, 540)]

/-- What the piece writes on its way to the read: the mode byte. -/
def cw0 : List (Nat × Nat) := [(144, 1)]

/-- The mode byte's store. -/
def limMode : List (Nat × Nat × Nat) := [(0, 152, 153)]

/-- The entry's registers the read keeps: `o2`'s word (R13), `pc + 2` (RBP), the segment (R10). -/
def entKeep : List (Reg64 × Sym) :=
  [(.r13, .var Reg64.r13.idx), (.rbp, .var Reg64.rbp.idx), (.r10, .var Reg64.r10.idx)]

/-- `.LBB520_829`, the handler's entry: R8 `o1`, R11 the mode byte; `ExecError::new` returns to
4615. -/
def ent : Cut2 :=
  mkCut dl0 4602 ([(.rsp, .ptr 0 8), (.r8, .var Reg64.r8.idx), (.r11, .var Reg64.r11.idx)] ++
    entKeep) frameWords 4615

/-- `.LBB520_833`, the read's entry: R12 `a1`, the mode byte at `144(%rsp)`. -/
def entB : Cut2 :=
  mkCut dl0 4620 ([(.rsp, .ptr 0 8), (.r12, cellS Reg64.r8.idx)] ++ entKeep)
    [⟨0, 152, 1, .un .trunc .W8 (.var Reg64.r11.idx)⟩]

/-- The directives the jumps of the piece's paths go to. -/
def jt0 : List (Nat × Nat) := [(4607, 4620), (4618, 9660)]

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
