module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: the cuts

`cell_at(fp, a)?`, `cell_at(fp, b)?`, `cell_at(fp, c)?` (`execute.rs`), inlined: each cell
`fp + o` (`fp` the word at `64(%rsp)`), past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory`. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4510` (`.LBB520_809`): the entry; `aa = fp + a` (R8) in R12, the tag (DIL) to `112(%rsp)`;
- `4531` (`.LBB520_813`): `ab = fp + b` (R13D) in RBP;
- `4549` (`.LBB520_817`): `ac = fp + c` (`48(%rsp)`) back to `48(%rsp)`;
- `4567` (`.LBB520_821`): `back`'s entry;
- after each `ExecError::new` (`4523`, `4541`, `4560`): the `Ok` niche test (never `-1`) to the
  error exit `9660` (`.LBB520_1555`), `9927` (`_1587`), `9884` (`_1583`).

The cells piece reads and writes only its frame: region 0 is the frame below the loop's RSP `R`
(the return slot, then 2792 bytes; its `8` is `R`). R8, R13, RDI and R10 are the entry's
(ghosts `8`, `13`, `5`, `10`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The one region: the frame (ghost 17). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8)]

/-- `fp`, the word at `64(%rsp)` (ghost 30). -/
def fpS : Sym := .var 30

/-- `aa = fp + a`: R8 (the op's `u32` at `4`) plus `fp`. -/
def aaS : Sym := .bin .add .W64 (.var 8) fpS

/-- `ab = fp + b`: R13D (the low `u32` of the op's word at `8`) plus `fp`. -/
def abS : Sym := .bin .add .W64 fpS (.un .trunc .W32 (.var 13))

/-- `ac = fp + c`: the word at `48(%rsp)` (ghost 33, the op's `u32` at `12`) plus `fp`. -/
def acS : Sym := .bin .add .W64 fpS (.var 33)

/-- The tag, DIL. -/
def tagS : Sym := .un .trunc .W8 (.var 5)

/-- The loop's locals the piece reads: `fp` (`64`), the program (`128`) and the pc (`136`) for
`ExecError::new`. -/
def frameWords : List Write :=
  [⟨0, 72, 8, fpS⟩, ⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩]

/-- Where the piece writes: a callee's return slot (`R - 8`), `48(%rsp)`, the tag at `112`, the
error at `192`, the fault's tag at `528`. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 120, 121), (0, 200, 304), (0, 536, 540)]

/-- `ExecError::new`'s site arguments, loaded at the entry and kept: RSI the program, EDX the
pc. -/
def siteRegs : List (Reg64 × Sym) := [(.rsi, .var 31), (.rdx, .un (.bytes 0 4) .W64 (.var 32))]

/-- A cut of the piece at `i`. -/
def mkCut (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  dirty := dirtyRs
  ret := ret

/-- `.LBB520_809`, the entry: R8 `a`, R13 the op's word at `8`, DIL the tag, R10 the segment,
`48(%rsp)` the op's `c`; `ExecError::new` returns to `4523`. -/
def entry : Cut2 :=
  mkCut 4510 [(.rsp, .ptr 0 8), (.r8, .var 8), (.r13, .var 13), (.rdi, .var 5), (.r10, .var 10)]
    (frameWords ++ [⟨0, 56, 8, .var 33⟩]) 4523

/-- `.LBB520_813`, `aa` below `MAX_CELLS`: R12 `aa`, the tag at `112`, the site's arguments;
`ExecError::new` returns to `4541`. -/
def cutB : Cut2 :=
  mkCut 4531 ([(.rsp, .ptr 0 8), (.r12, aaS), (.r13, .var 13), (.rdi, .var 5), (.r10, .var 10)] ++
    siteRegs)
    (frameWords ++ [⟨0, 56, 8, .var 33⟩, ⟨0, 120, 1, tagS⟩]) 4541

/-- `.LBB520_817`, `ab` too: RBP `ab`; `ExecError::new` returns to `4560`. -/
def cutC : Cut2 :=
  mkCut 4549 ([(.rsp, .ptr 0 8), (.r12, aaS), (.rbp, abS), (.rdi, .var 5), (.r10, .var 10)] ++
    siteRegs)
    (frameWords ++ [⟨0, 56, 8, .var 33⟩, ⟨0, 120, 1, tagS⟩]) 4560

/-- `.LBB520_821`, `back`'s entry: R12 `aa`, RBP `ab`, `ac` at `48(%rsp)`, DIL and `112` the
tag, R10 the segment. -/
def exitBack : Cut2 :=
  mkCut 4567 [(.rsp, .ptr 0 8), (.r12, aaS), (.rbp, abS), (.rdi, .var 5), (.r10, .var 10)]
    [⟨0, 56, 8, acS⟩, ⟨0, 120, 1, tagS⟩]

/-- After `ExecError::new` at `ret`: the error's site capacity (ghost 40) at `192(%rsp)`. -/
def afterErr (ret : Nat) : Cut2 := mkCut ret [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- The error exit `i`, the error at `192(%rsp)`. -/
def exitErr (i : Nat) : Cut2 := mkCut i [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- **What the exit `e`'s leaf `S` holds of the registers it copies the error from**
(`ErrExitRegs`): RAX the error's word at `192(%rsp)` (ghost 40, `afterErr`'s), and the `u32` at
`200(%rsp)` in R12 (9660), at `48(%rsp)` (9884) or in RBP (9927). -/
def exitSyms (e : Nat) (S : SState) : Bool :=
  match e with
  | 9660 => S.reg .rax == some (.var 40) && S.reg .r12 == some (.load 0 208 4)
  | 9884 => S.reg .rax == some (.var 40) &&
      (List.range 8).all fun i ↦ findWrite 0 (56 + i) S.mem == some (.load 0 208 4, i)
  | 9927 => S.reg .rax == some (.var 40) && S.reg .rbp == some (.load 0 208 4)
  | _ => true

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4517, 4531), (4526, 9660), (4535, 4549), (4544, 9927), (4554, 4567), (4564, 9884)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Cells
