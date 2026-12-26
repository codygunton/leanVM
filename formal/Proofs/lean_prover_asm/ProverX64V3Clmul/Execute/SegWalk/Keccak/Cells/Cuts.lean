module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the cuts

From the entry `.LBB520_845` (directive 4689) the handler spills the op's ten offsets to
`1744(%rsp)` in `KeccakOp::offsets`' order (the op's bytes read through RAX plus RCX, region 2),
the flags' bytes to `1784` (and R13), `1080`, `1320` (and RBP), `out` to `1800`, zeroes the reads'
scratch, and enters the cells' loop `.LBB520_847` (4747, RBX `4 j`, R12 `cell_parts`' table,
region 1). Cell `j` is `at(at(fp, offset)?, step)?` (`cellA j`, `cellB j`), stored to
`2240 + 4 j` at `.LBB520_846`; after the last the loop leaves to `.LBB520_887` (4950). Past
`MAX_CELLS` the first `at` goes to 4756 and the second to 4771, each before its
`ExecError::new` (`errLeafOk`: nothing written yet, RSI the program, EDX the pc).

Ghosts: 17 the frame's base `R - 8`, 18 the table's (`WalkMem.cellPartsLabel`), 19 the op's
(entry only); 30 to 33 `CellsKit`'s (`fp`, the program, the pc, the word at `48(%rsp)`); `34 + i`
offset `i < 8`, 42 the offsets `8` and `9` as one word; `44 + j` cell `j`; 61 R13 (the op's bytes
`1` to `4`), 62 RBP (its `u32` at `4` shifted by `8`); 63, 64, 65 the words at `1080`, `1320`,
`1800`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (frameWords cellLt)
open ProverAsm.Model.Execute (keccakCells)

@[expose] public section

/-- The loop's regions: the frame (ghost 17) and `cell_parts`' table (ghost 18, 272 bytes). -/
def rsL : List (Nat × Nat) := [(17, CellsKit.frameBytes + 8), (18, 272)]

/-- The entry's regions: the loop's and the op's 48 bytes (ghost 19). -/
def rsE : List (Nat × Nat) := rsL ++ [(19, 48)]

/-- Cell `j`'s operand index in `cell_parts`. -/
def cellOp (j : Nat) : Nat := (keccakCells.getD j (0, 0)).1

/-- Cell `j`'s step in `cell_parts`. -/
def cellStep (j : Nat) : Nat := (keccakCells.getD j (0, 0)).2

/-- `cell_parts`' 17 entries as the table's words: the operand's index at `16 j`, the step at
`16 j + 8`. -/
def partsWords : List Write :=
  (List.range 17).flatMap fun j ↦
    [⟨1, 16 * j, 8, .lit (cellOp j)⟩, ⟨1, 16 * j + 8, 8, .lit (cellStep j)⟩]

/-- Offsets `0` to `7` at `1744 + 4 i` (ghost `34 + i`), offsets `8` and `9` at `1776`
(ghost 42). -/
def offWords : List Write :=
  (List.range 8).map (fun i ↦ ⟨0, 1752 + 4 * i, 4, .var (34 + i)⟩) ++ [⟨0, 1784, 8, .var 42⟩]

/-- Cells `0` to `j - 1` at `2240 + 4 i` (ghost `44 + i`). -/
def cellWords (j : Nat) : List Write :=
  (List.range j).map fun i ↦ ⟨0, 2248 + 4 * i, 4, .var (44 + i)⟩

/-- The words at `1080`, `1320`, `1800` (ghosts 63, 64, 65). -/
def keptWords : List Write :=
  [⟨0, 1088, 4, .var 63⟩, ⟨0, 1328, 8, .var 64⟩, ⟨0, 1808, 8, .var 65⟩]

/-- The row's 30 counts zeroed: `2112..2232`. -/
def zeroWords : List Write := (List.range 15).map fun i ↦ ⟨0, 2120 + 8 * i, 8, .lit 0⟩

/-- What the piece writes on its way through, ranges `(offset, bytes)` from `R`: the rounds'
scratch `192..464`, the flags' words at `1080`, `1320`, the offsets and flags `1744..1791`, `out`
at `1800`, the reads' scratch `2112..2232`, the cells `2240..2308`. -/
def cw : List (Nat × Nat) :=
  [(192, 272), (1080, 4), (1320, 8), (1744, 47), (1800, 8), (2112, 120), (2240, 68)]

/-- `cw` as region 0's ranges, the cuts' dirty ranges. -/
def dirtyK : List (Nat × Nat × Nat) := cw.map fun q ↦ (0, q.1 + 8, q.1 + 8 + q.2)

/-- The table's label as region 1. -/
def labs : List (Label × Nat) := [(WalkMem.cellPartsLabel, 1)]

/-- **The entry** (4689): RAX plus RCX the op (region 2), the dispatch's registers the entry's
(ghosts by index), R15 the entry's; the loop's locals, the word at `48(%rsp)`, the table. -/
def entryCut : Cut2 where
  i := 4689
  rs := rsE
  regs := [(.rsp, .ptr 0 8), (.rax, .var 0), (.rcx, .var 2), (.r8, .var 8), (.r11, .var 11),
    (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  words := frameWords ++ [CellsKit.xWord 48] ++ partsWords
  aliases := [(.bin .add .W64 (.var 0) (.var 2), 2, 0)]
  ro := [1, 2]
  labels := labs
  dirty := dirtyK

/-- **The loop's head at cell `j`** (4747, `.LBB520_847`): RBX `4 j`, R12 the table's label, R13
and RBP ghosts 61, 62; the offsets, cells `0` to `j - 1`, the kept words. -/
def loopCut (j : Nat) : Cut2 where
  i := 4747
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit (4 * j)), (.r12, .label WalkMem.cellPartsLabel),
    (.r13, .var 61), (.rbp, .var 62), (.r15, .var 15)]
  words := frameWords ++ partsWords ++ offWords ++ cellWords j ++ zeroWords ++ keptWords
  ro := [1]
  labels := labs
  dirty := dirtyK

/-- **After the cells** (4950, `.LBB520_887`): the frame alone; R13, RBP; the 17 cells, the
offsets, the zeroed counts and the kept words. -/
def doneCut : Cut2 :=
  CellsKit.mkCut dirtyK 4950 [(.rsp, .ptr 0 8), (.r13, .var 61), (.rbp, .var 62)]
    (frameWords ++ offWords ++ cellWords 17 ++ zeroWords ++ keptWords)

/-- The cut after cell `j`: the loop's head at `j + 1`, after the last `doneCut`. -/
def nextCut (j : Nat) : Cut2 := if j < 16 then loopCut (j + 1) else doneCut

/-- The jumps of the piece's walks. -/
def jt : List (Nat × Nat) :=
  [(4740, 4747), (4746, 4950), (4755, 4767), (4764, 9604), (4770, 4742), (4779, 4742),
    (4780, 9616)]

/-- The loop walks' cuts. -/
def cutsL : List Nat := [4747, 4950, 4756, 4771]

/-! ## The values the walks compute -/

/-- Offset `i` as the loop loads it (`movl 1744(%rsp,%rax,4)`). -/
def offS (i : Nat) : Sym :=
  if i < 8 then .un (.bytes 0 4) .W64 (.var (34 + i))
  else if i = 8 then .un (.bytes 0 4) .W64 (.var 42) else .un (.bytes 4 4) .W64 (.var 42)

/-- `fp + offset` of cell `j`. -/
def cellA (j : Nat) : Sym := .bin .add .W64 (.var 30) (offS (cellOp j))

/-- `fp + offset + step` of cell `j`. -/
def cellB (j : Nat) : Sym :=
  if cellStep j = 0 then cellA j else .bin .add .W64 (cellA j) (.lit (cellStep j))

/-- R13 at the entry's end: the op's byte `1` (R11B), bytes `2`, `3` (`movzwl 2(%rdx)`) and
byte `4` (R8B), through `1784(%rsp)`. -/
def r13S : Sym :=
  .un .trunc .W32 (.bin .add .W64 (.un (.bytes 0 1) .W64 (.un .trunc .W8 (.var 11)))
    (.bin .shl .W64 (.bin .add .W64
      (.un (.bytes 0 1) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 2 2 2))))
      (.bin .shl .W64 (.bin .add .W64
        (.un (.bytes 1 1) .W64 (.un .trunc .W16 (.un (.zext .W16) .W32 (.load 2 2 2))))
        (.bin .shl .W64 (.un (.bytes 0 1) .W64 (.un .trunc .W32 (.var 8))) (.lit 8))) (.lit 8)))
      (.lit 8)))

/-- **The entry's ghosts for the loop's head**: the offsets, R13, RBP and the kept words. -/
def σE : List (Nat × Sym) :=
  [(34, .un .trunc .W32 (.var 13)), (35, .un .trunc .W32 (.var 33)),
    (36, .un .trunc .W32 (.var 12)), (37, .un .trunc .W32 (.bin .shr .W64 (.var 12) (.lit 32))),
    (38, .un .trunc .W32 (.var 14)), (39, .un .trunc .W32 (.bin .shr .W64 (.var 14) (.lit 32))),
    (40, .load 2 32 4), (41, .load 2 36 4), (42, .load 2 40 8), (61, r13S),
    (62, .bin .shr .W32 (.un .trunc .W32 (.var 8)) (.lit 8)),
    (63, .bin .shr .W32 (.un .trunc .W32 (.var 8)) (.lit 16)),
    (64, .bin .shr .W32 (.var 8) (.lit 24)), (65, .load 2 36 4)]

/-- Cell `j`'s ghost after its store. -/
def σL (j : Nat) : List (Nat × Sym) := [(44 + j, .un .trunc .W32 (cellB j))]

/-- The entry's writes. -/
def limE : List (Nat × Nat × Nat) := dirtyK

/-- Cell `j`'s store. -/
def limL (j : Nat) : List (Nat × Nat × Nat) := [(0, 2248 + 4 * j, 2252 + 4 * j)]

/-- Each range of `lim` lies in one of `cw`'s. -/
def limIn (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 == 0 && cw.any fun w ↦ decide (w.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ w.1 + 8 + w.2)

/-- **A leaf to the next cut** `B` under `σ`: the edge, the covering, the writes in `cw`. -/
def edgeChk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) :
    Bool :=
  edgeOk2 σ A B B.rs.length S lim && (A.dirty ++ lim).all (covered σ [] A B) && limIn lim

/-- **A leaf before `ExecError::new`'s arguments are set**: nothing written, RSP `R`, RSI the
program, RDX the pc, R15 the entry's. -/
def errLeafOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .rsi == some (.var 31) &&
    S.reg .rdx == some (.un (.bytes 0 4) .W64 (.var 32)) && S.reg .r15 == some (.var 15) &&
    writesWithin S []

/-- The checks of cell `j`'s three leaves. -/
def loopChk (j : Nat) (S0 S1 S2 : SState) : Bool :=
  edgeChk (σL j) (loopCut j) (nextCut j) S0 (limL j) && errLeafOk S1 && errLeafOk S2

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
