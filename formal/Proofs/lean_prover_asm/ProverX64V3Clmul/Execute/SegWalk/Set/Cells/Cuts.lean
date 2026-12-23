module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `cells`: the cuts

`cell_at(fp, o)?` (`execute.rs`), inlined: the cell `c = fp + o` (`fp` the word at `64(%rsp)`,
`o` R8), stored back to `64(%rsp)`; past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory`. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4650` (`.LBB520_838`): the entry; `c` to `64(%rsp)`, the test;
- `4669` (`.LBB520_842`): `put`'s entry;
- after `ExecError::new` (`4663`): the error's `u32` at `200(%rsp)` to `64(%rsp)`, the `Ok` niche
  test (never `-1`) to the error exit `10452` (`.LBB520_1667`).

The piece reads and writes only its frame: region 0 is the frame below the loop's RSP `R` (the
return slot, then 2792 bytes; its `8` is `R`). R8, R13, R12, R14 and R10 are the entry's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The one region: the frame (ghost 17). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8)]

/-- `fp`, the word at `64(%rsp)` (ghost 30). -/
def fpS : Sym := .var 30

/-- `c = o + fp`: R8 (the op's `u32` at `4`) plus `fp`. -/
def acS : Sym := .bin .add .W64 (.var 8) fpS

/-- The loop's locals the error path reads: the program (`128`) and the pc (`136`) for
`ExecError::new`. -/
def frameWords : List Write := [⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩]

/-- Where the piece writes: a callee's return slot (`R - 8`), `64(%rsp)`, the error at `192`,
the fault's tag at `528`. -/
def dirtyRs : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 80), (0, 200, 304), (0, 536, 540)]

/-- A cut of the piece at `i`. -/
def mkCut (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  dirty := dirtyRs
  ret := ret

/-- The entry's registers `put` reads: the value's lanes (R13, R12, R14), the segment (R10). -/
def valRegs : List (Reg64 × Sym) :=
  [(.r13, .var 13), (.r12, .var 12), (.r14, .var 14), (.r10, .var 10)]

/-- `.LBB520_838`, the entry: R8 `o`; `ExecError::new` returns to `4663`. -/
def entry : Cut2 :=
  mkCut 4650 ((.rsp, .ptr 0 8) :: (.r8, .var 8) :: valRegs) (⟨0, 72, 8, fpS⟩ :: frameWords) 4663

/-- `.LBB520_842`, `put`'s entry: `c` at `64(%rsp)`. -/
def exitPut : Cut2 := mkCut 4669 ((.rsp, .ptr 0 8) :: valRegs) [⟨0, 72, 8, acS⟩]

/-- After `ExecError::new`: the error's site capacity (ghost 40) at `192(%rsp)`. -/
def afterErr : Cut2 := mkCut 4663 [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- The error exit `.LBB520_1667`, the error at `192(%rsp)`. -/
def exitErr : Cut2 := mkCut 10452 [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- **What the exit's leaf `S` holds of the registers it copies the error from**
(`ErrExitRegs` at 10452): RAX the error's word at `192(%rsp)` (ghost 40), and the `u32` at
`200(%rsp)` stored at `64(%rsp)`. -/
def exitSyms (S : SState) : Bool :=
  S.reg .rax == some (.var 40) &&
    (List.range 8).all fun i ↦ findWrite 0 (72 + i) S.mem == some (.load 0 208 4, i)

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) := [(4655, 4669), (4667, 10452)]

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Cells
