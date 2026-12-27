module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.LoopWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: the walks of its loops over tasks and blocks

A pass with no stage tag (`cmpq $0, 32(pass)`) reads its rows from the window. The code has a second set of loops for
it, from 134. The jump table `.LJTI627_0` takes the source's tag: 461 for a source in place, 178 for replicas. These
are the walks for a source in place.

- `wWin`: from 87 to the head of the first task (166). `wWNext`: from a task's end (160) to the next task, or to the end
  of the loop (1516).
- `wWTask`: from a task's head to the jump through the table.
- `wWStage`: from 461 to the division of the stage's words by a row's words, 64 bits wide (476) or 32 (481).
- `wWQuot`: from the quotient (482) to the loop that gathers the task's rows (497), or past it (511).
- `wWRow`, `wWRowBack`: a turn of that loop, to its call of `memcpy` and from its return.
- `wWBlocks`: from the gathered stage to the first block (528). `wWStep`: from a block's end (522) to the next block.
- `wWHead`: from a block's head to its layers: to 547 for the window's first block, to 590 for the others.
- `wWFirst`, `wWOther`: to the calls of `run_layers`. `wWFirstBack`, `wWOtherBack`: from its returns to the copies.

Region `0` is the frame, region `1` the pass, region `2` the window's record, region `3` the word with the window's
address, region `4` the jump table. In the walks around the calls of `run_layers` region `0` starts 48 bytes below the
frame, for the arguments that the code pushes. In `wWin` the regions are those of `wH`.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jump table's label. -/
def srcJt : Label := ".LJTI627_0"

/-- The jumps of these loops, each with its target. -/
def jtW : List (Nat × Nat) :=
  [(89, 1571), (92, 1578), (103, 134), (137, 1516), (158, 166), (165, 1516), (466, 1550), (473, 478), (477, 482),
    (487, 511), (510, 497), (518, 160), (521, 528), (527, 160), (546, 590), (568, 635), (571, 1532), (574, 1558),
    (580, 714), (613, 654), (616, 1532), (619, 1558), (625, 760)]

/-- The cuts of these loops. -/
def cutsW : List Nat :=
  [104, 160, 166, 476, 481, 482, 497, 511, 528, 547, 583, 590, 628, 635, 654, 717, 763, 1516, 1532, 1550, 1558, 1571,
    1578]

/-- The state at a task's head. The tag is below the table's four entries. -/
def sTaskW : SState :=
  initRo [1, 2, 3, 4] [520, 193, 40, 8, 16] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [(srcJt, 4)] [(.load 1 0 8, 4)]
    [(.load 0 224 8, 2, 0), (.load 0 200 8, 3, 0)]

/-- The state at the start of the gathering: RAX is the address of the word with the window's address. -/
def sStageW : SState :=
  initRo [1, 2, 3] [520, 193, 40, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rax, .ptr 3 0)]

/-- The state after the division: region `1` is `memcpy`'s GOT slot. -/
def sQuotW : SState := initRo [1] [520, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)]

/-- The state in the loops, with the pass's address in the frame only. -/
def sSaved : SState := initRo [1] [520, 193] [(.rsp, .ptr 0 8)] [] [] [(.load 0 32 8, 1, 0)]

/-- The state at a return of `run_layers`, the frame from 48 bytes below. -/
def sBackW : SState := initRo [0, 1] [568, 193] [(.rsp, .ptr 0 8)] [] [] [(.load 0 80 8, 1, 0)]

sym_walk wWin := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 87 sH

sym_walk wWNext := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 160 sLoop

sym_walk wWTask := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 166 sTaskW

sym_walk wWStage := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 461 sStageW

sym_walk wWQuot := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 482 sQuotW

sym_walk wWRow := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 497 sHeadC

sym_walk wWRowBack := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 506 sHeadC

sym_walk wWBlocks := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 511 sSaved

sym_walk wWStep := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 522 sSaved

sym_walk wWHead := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 528 sLoop

sym_walk wWFirst := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 547 sOther

sym_walk wWOther := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 590 sOther

sym_walk wWFirstBack := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 565 sBackW

sym_walk wWOtherBack := run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 610 sBackW

/-! ## The conditions -/

/-- 87: the need is more words than the lines hold; the need is below the stage; the pass has no stage tag; the claim is
empty. -/
def cOverW : SBool :=
  .and (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rbx))) (.not (.cmp .eq .W64 (.reg .rsi) (.reg .rbx)))
def cLessW : SBool := .cmp .ult .W64 (.reg .rsi) stageS
def cWinW : SBool := .cmp .eq .W64 (.load 2 32 8) (.lit 0)
def cEmptyW : SBool := .not (.cmp .ult .W64 (.load 0 64 8) (.load 0 216 8))

/-- 160: the next task, and the test that it is the claim's stop. -/
def nextW : Sym := .bin .add .W64 (.load 0 64 8) (.lit 1)
def cStopW : SBool := .cmp .eq .W64 nextW (.load 0 216 8)

/-- 166: the jump's target: the table's address and its entry at the tag. -/
def srcTarget : Sym :=
  .bin .add .W64 (.label srcJt) (.un (.sext .W32) .W64 (.loadx 4 0 (.bin .mul .W64 (.load 1 0 8) (.lit 4)) 4))

/-- 461: a row has no word; the stage's words and a row's words are below `2 ^ 32`. -/
def rowS : Sym := .load 1 96 8
def cNoRowW : SBool := .cmp .eq .W64 (.bin .and .W64 rowS rowS) (.lit 0)
def cThinW : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 0 80 8) rowS) (.lit 32)) (.lit 0)

/-- 482: the stage's words, less the division's remainder; a row has more words than that. -/
def leftW : Sym := .bin .sub .W64 (.reg .r9) (.reg .rdx)
def cShortW : SBool :=
  .and (.not (.cmp .ult .W64 (.load 0 24 8) leftW)) (.not (.cmp .eq .W64 (.load 0 24 8) leftW))

/-- 506: the words left hold a row. -/
def cMoreW : SBool :=
  .or (.cmp .ult .W64 (.reg .r14) (.reg .rbp)) (.cmp .eq .W64 (.reg .r14) (.reg .rbp))

/-- 522: the block was the window's first. -/
def cOutW : SBool := .not (.cmp .ult .W64 (.load 0 160 8) (.load 0 112 8))

/-- 528: the block at this head, its first word in the window, and the test that it is not the window's first block. -/
def blkW : Sym := .bin .sub .W64 (.reg .r11) (.lit 1)
def srcPlaceW : Sym :=
  .bin .mul .W64 (.bin .sub .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.load 1 128 8) blkW)) (.load 2 24 8))
    (.load 2 16 8)
def cOtherW : SBool := .not (.cmp .eq .W64 blkW (.load 1 112 8))

/-- After `run_layers`, `oa` and `on` the offsets of the group's alignment word and of its number of lines: the pass
does not stream; the group is off its alignment; a row has no line; the numbers of lines are below `2 ^ 32`. -/
def cPlainW : SBool := .cmp .eq .W8 (.load 0 71 1) (.lit 0)
def cOffW (oa : Nat) : SBool := .not (.cmp .eq .W64 (.load 0 oa 8) (.lit 0))
def linesW : Sym := .bin .shr .W64 (.load 1 144 8) (.lit 3)
def cNoLinesW : SBool := .cmp .eq .W64 linesW (.lit 0)
def cSmallW (on : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.load 0 on 8) linesW) (.lit 2305843004918726656)) (.lit 0)

/-! ## The leaves -/

/-- **What the code leaves in the frame at 166**, by offset. -/
def winSyms : List (Nat × Sym) :=
  [(56, ptrS), (72, scrS), (80, stageS), (104, restS), (176, .ptr 2 8), (184, .bin .shr .W64 restS (.lit 3)),
    (192, alignS restS scrS), (248, .bin .shr .W64 stageS (.lit 3)), (256, alignS stageS ptrS)]

/-- The bytes that `wWin` writes at 166. -/
def winRanges : List (Nat × Nat) := (23, 24) :: winSyms.map fun w => (w.1, w.1 + 8)

/-- **A leaf that writes the slots `ws` of the frame**, a region of `n` bytes, each with its value, and the bytes `rs`.
It writes nothing else. -/
def slotsOk (n : Nat) (rs : List (Nat × Nat)) (ws : List (Nat × Sym)) (S : SState) : Bool :=
  ws.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) && ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 n (rs ++ ws.map fun w => (w.1, w.1 + 8)) S.mem

/-- The registers at the division of the stage's words, `ax` the dividend. -/
def divRegsW (ax : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, ax), (.rdx, .lit 0), (.r8, .load 3 0 8), (.rsi, .load 1 136 8), (.r9, .load 0 80 8),
    (.rcx, .reg .rcx), (.rdi, .reg .rdi), (.r10, .reg .r10)]

/-- The arguments that both calls of `run_layers` push, by offset, and the registers that they keep. -/
def layerArgsW : List (Nat × Sym) :=
  [(8, .load 1 144 8), (16, .load 1 80 8), (24, .load 1 80 8), (32, .reg .r11), (40, .lit 0)]
def layerRegsW : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.r15, .load 1 96 8), (.rbx, .load 1 136 8), (.r12, .reg .r12), (.r13, .reg .r13),
    (.r14, .reg .r14), (.rdi, .reg .r12), (.r9, .bin .add .W64 (.load 1 80 8) (.load 1 88 8))]

/-- The registers after `run_layers`: RBX is the row's stride in words. -/
def backRegsW : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 56), (.rbx, .bin .mul .W64 (.reg .rbx) (.reg .r15)), (.r12, .reg .r12), (.r13, .reg .r13),
    (.r14, .reg .r14)]

/-- The registers at the division of a group's lines, `ax` the dividend, `on` the offset of their number. -/
def lineRegsW (on : Nat) (ax : Sym) : List (Reg64 × Sym) :=
  (.rax, ax) :: (.rdx, .lit 0) :: (.rcx, linesW) :: (.rsi, .load 0 on 8) :: backRegsW

end

public section

theorem wWin_run : ∃ S0 S1 S2 S3 S4, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 87 sH =
      some [⟨[(cOverW, true)], S0, .at 1571⟩, ⟨[(cLessW, true), (cOverW, false)], S1, .at 1578⟩,
        ⟨[(cEmptyW, true), (cWinW, true), (cLessW, false), (cOverW, false)], S2, .at 1516⟩,
        ⟨[(cEmptyW, false), (cWinW, true), (cLessW, false), (cOverW, false)], S3, .at 166⟩,
        ⟨[(cWinW, false), (cLessW, false), (cOverW, false)], S4, .at 104⟩] ∧
    slotsOk 520 [(23, 24)] winSyms S3 = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 23 1 streamS S3.mem = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 2 0), (.r12, .reg .r12)] S3 = true :=
  ⟨_, _, _, _, _, wWin, by decide +kernel⟩

theorem wWNext_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 160 sLoop =
      some [⟨[(cStopW, true)], S, .at 1516⟩, ⟨[(cStopW, false)], S, .at 166⟩] ∧
    slotsOk 520 [] [(64, nextW)] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r12, .reg .r12)] S = true :=
  ⟨_, wWNext, by decide +kernel⟩

theorem wWTask_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 166 sTaskW =
      some [⟨[], S, .jmpAt srcTarget⟩] ∧
    slotsOk 520 [] [] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r12, .reg .r12), (.rax, .load 0 200 8), (.rcx, .load 2 16 8),
      (.r10, .load 2 24 8), (.rdi, .bin .mul .W64 (.load 1 104 8) (.load 1 128 8))] S = true :=
  ⟨_, wWTask, by decide +kernel⟩

theorem wWStage_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 461 sStageW =
      some [⟨[(cNoRowW, true)], S0, .at 1550⟩, ⟨[(cThinW, true), (cNoRowW, false)], S1, .at 481⟩,
        ⟨[(cThinW, false), (cNoRowW, false)], S2, .at 476⟩] ∧
    (slotsOk 520 [] [(24, rowS)] S1 = true ∧ regsOk (divRegsW (.un .trunc .W32 (.load 0 80 8))) S1 = true) ∧
    slotsOk 520 [] [(24, rowS)] S2 = true ∧ regsOk (divRegsW (.load 0 80 8)) S2 = true :=
  ⟨_, _, _, wWStage, by decide +kernel⟩

theorem wWQuot_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 482 sQuotW =
      some [⟨[(cShortW, true)], S0, .at 511⟩, ⟨[(cShortW, false)], S1, .at 497⟩] ∧
    slotsOk 520 [] [(40, .bin .shl .W64 (.bin .mul .W64 (.reg .rsi) (.load 0 24 8)) (.lit 3))] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .load 1 0 8), (.r13, .load 0 56 8), (.rbp, leftW),
      (.r15, .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (.bin .sub .W64
        (.bin .add .W64 (.load 0 64 8) (.reg .rdi)) (.reg .r10))) (.lit 8)))] S1 = true :=
  ⟨_, _, wWQuot, by decide +kernel⟩

theorem wWRow_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 497 sHeadC =
      some [⟨[], S, .callAt (.reg .r12) 506⟩] ∧
    slotsOk 520 [(0, 8)] [] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.r13, .reg .r13), (.r15, .reg .r15), (.r14, .load 0 24 8),
      (.rbp, .bin .sub .W64 (.reg .rbp) (.load 0 24 8)), (.rbx, .bin .mul .W64 (.load 0 24 8) (.lit 8)),
      (.rdi, .reg .r13), (.rsi, .reg .r15), (.rdx, .bin .mul .W64 (.load 0 24 8) (.lit 8))] S = true :=
  ⟨_, wWRow, by decide +kernel⟩

theorem wWRowBack_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 506 sHeadC =
      some [⟨[(cMoreW, true)], S, .at 497⟩, ⟨[(cMoreW, false)], S, .at 511⟩] ∧
    slotsOk 520 [] [] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.rbp, .reg .rbp), (.r13, .bin .add .W64 (.reg .rbx) (.reg .r13)),
      (.r15, .bin .add .W64 (.load 0 40 8) (.reg .r15))] S = true :=
  ⟨_, wWRowBack, by decide +kernel⟩

theorem wWBlocks_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 511 sSaved =
      some [⟨[(cNoLeft, true)], S0, .at 160⟩, ⟨[(cNoLeft, false)], S1, .at 528⟩] ∧
    slotsOk 520 [] [(88, .bin .add .W64 (.load 1 120 8) (.lit 18446744073709551615)), (160, .load 1 112 8)] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .load 0 32 8), (.r12, .load 0 168 8), (.r11, .load 1 120 8)] S1 = true :=
  ⟨_, _, wWBlocks, by decide +kernel⟩

theorem wWStep_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 522 sSaved =
      some [⟨[(cOutW, true)], S, .at 160⟩, ⟨[(cOutW, false)], S, .at 528⟩] ∧
    slotsOk 520 [] [(88, .bin .sub .W64 (.load 0 88 8) (.lit 1))] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .load 0 32 8), (.r12, .reg .r12), (.r11, .load 0 112 8)] S = true :=
  ⟨_, wWStep, by decide +kernel⟩

theorem wWHead_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 528 sLoop =
      some [⟨[(cOtherW, true)], S, .at 590⟩, ⟨[(cOtherW, false)], S, .at 547⟩] ∧
    slotsOk 520 [] [(24, .load 3 0 8), (40, .load 2 16 8), (48, .load 2 24 8), (112, blkW)] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r12, .reg .r12), (.r13, .load 1 128 8), (.r14, srcPlaceW),
      (.r11, blkW)] S = true :=
  ⟨_, wWHead, by decide +kernel⟩

/-- The call for the window's first block: it transforms the stage, with no source. -/
theorem wWFirst_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 547 sOther =
      some [⟨[], S, .call layersL 565⟩] ∧
    slotsOk 568 [(0, 8)] layerArgsW S = true ∧
    regsOk ((.rsi, .load 0 104 8) :: (.rdx, .load 0 128 8) :: (.rcx, .lit 0) :: layerRegsW) S = true :=
  ⟨_, wWFirst, by decide +kernel⟩

/-- The call for another block: it transforms the scratch, from the stage. -/
theorem wWOther_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 590 sOther =
      some [⟨[], S, .call layersL 610⟩] ∧
    slotsOk 568 [(0, 8)] layerArgsW S = true ∧
    regsOk ((.rsi, .load 0 120 8) :: (.rdx, .load 0 152 8) :: (.rcx, .load 0 104 8) :: (.r8, .load 0 128 8) ::
      layerRegsW) S = true :=
  ⟨_, wWOther, by decide +kernel⟩

theorem wWFirstBack_run : ∃ S0 S1 S2 S3 S4, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 565 sBackW =
      some [⟨[(cPlainW, true)], S0, .at 635⟩, ⟨[(cOffW 304, true), (cPlainW, false)], S1, .at 1532⟩,
        ⟨[(cNoLinesW, true), (cOffW 304, false), (cPlainW, false)], S2, .at 1558⟩,
        ⟨[(cSmallW 296, true), (cNoLinesW, false), (cOffW 304, false), (cPlainW, false)], S3, .at 717⟩,
        ⟨[(cSmallW 296, false), (cNoLinesW, false), (cOffW 304, false), (cPlainW, false)], S4, .at 583⟩] ∧
    (S0.mem = [] ∧ regsOk backRegsW S0 = true) ∧
    (S3.mem = [] ∧ regsOk (lineRegsW 296 (.un .trunc .W32 (.load 0 296 8))) S3 = true) ∧
    S4.mem = [] ∧ regsOk (lineRegsW 296 (.load 0 296 8)) S4 = true :=
  ⟨_, _, _, _, _, wWFirstBack, by decide +kernel⟩

theorem wWOtherBack_run : ∃ S0 S1 S2 S3 S4, run ProverX64V3Clmul.Ntt.RunClosure0.code jtW cutsW 610 sBackW =
      some [⟨[(cPlainW, true)], S0, .at 654⟩, ⟨[(cOffW 240, true), (cPlainW, false)], S1, .at 1532⟩,
        ⟨[(cNoLinesW, true), (cOffW 240, false), (cPlainW, false)], S2, .at 1558⟩,
        ⟨[(cSmallW 232, true), (cNoLinesW, false), (cOffW 240, false), (cPlainW, false)], S3, .at 763⟩,
        ⟨[(cSmallW 232, false), (cNoLinesW, false), (cOffW 240, false), (cPlainW, false)], S4, .at 628⟩] ∧
    (S0.mem = [] ∧ regsOk backRegsW S0 = true) ∧
    (S3.mem = [] ∧ regsOk (lineRegsW 232 (.un .trunc .W32 (.load 0 232 8))) S3 = true) ∧
    S4.mem = [] ∧ regsOk (lineRegsW 232 (.load 0 232 8)) S4 = true :=
  ⟨_, _, _, _, _, wWOtherBack, by decide +kernel⟩

end

end ProverX64V3Clmul.Ntt.GatheredRun
