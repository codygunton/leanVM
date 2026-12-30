module

public import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks of its loops over lane groups, tasks and blocks

The code has three loops: over the groups of eight lanes (from 941), the claim's tasks (from 956), and the window's
blocks, the last one first (from 982).

- `wOct`: from a group's head to its first task. `wTask`: from a task to the call of `Stage::fill`.
- `wFill`: from `fill`'s return to the first block, or to the next task if the window has no block.
- `wHead`: from a block's head to its layers: to 1002 for the first block, to 1159 for the others.
- `wOther`: to the call of `run_layers`. `wBack`: from its return to the write-back (1180).
- `wStep`: from the end of a block (976) to the next block, or to the end of the task (951).
- `wNext`: from the end of a task to the next task, the next group (941), or the loop's end (1516).

Region `0` is the frame, region `1` the pass, region `2` the window's record, region `3` the word with the window's
address. In `wOther` region `0` starts 48 bytes below the frame, for the arguments that the code pushes.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- `Stage::fill`'s label, and `run_layers`'s. -/
def fillL : Label := "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt5stageNtB2_5Stage4fill"
def layersL : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB4_8twiddles14AdditiveNttF6410run_layers"

/-- The jumps of the loops, each with its target. -/
def jtB : List (Nat × Nat) :=
  [(940, 1516), (949, 956), (955, 935), (971, 951), (974, 982), (981, 951), (1001, 1159)]

/-- The cuts of the loops. -/
def cutsB : List Nat := [941, 951, 956, 976, 982, 1002, 1159, 1180, 1516]

/-- The state in the loops. -/
def sLoop : SState :=
  initRo [1, 2, 3] [520, 193, 40, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] []
    [(.load 0 224 8, 2, 0), (.load 0 200 8, 3, 0)]

/-- The state before the call of `run_layers`, the frame from 48 bytes below. -/
def sOther : SState := initRo [1] [568, 193] [(.rsp, .ptr 0 56), (.r15, .ptr 1 0)]

sym_walk wOct := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 941 sLoop

sym_walk wNext := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 951 sLoop

sym_walk wTask := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 956 sLoop

sym_walk wFill := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 967 sLoop

sym_walk wStep := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 976 sLoop

sym_walk wHead := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 982 sLoop

sym_walk wOther := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 1159 sOther

sym_walk wBack := run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 1178 (initRo [] [])

/-- The task after this one, and the test that it is the claim's stop. -/
def nextS : Sym := .bin .add .W64 (.load 0 408 8) (.lit 1)
def cStop : SBool := .cmp .eq .W64 nextS (.load 0 216 8)

/-- The next group is the last one's successor. -/
def cLast : SBool := .cmp .eq .W64 (.load 0 384 8) (.load 0 376 8)

/-- The window has no block. -/
def cNoLeft : SBool := .not (.cmp .ult .W64 (.load 1 112 8) (.load 1 120 8))

/-- The block was the window's first. -/
def cOut : SBool := .not (.cmp .ult .W64 (.load 0 256 8) (.load 0 112 8))

/-- The block at this head, and the test that it is not the window's first. -/
def blkS : Sym := .bin .sub .W64 (.reg .r14) (.lit 1)
def cOther : SBool := .not (.cmp .eq .W64 blkS (.load 1 112 8))

/-- The word of the window at which the block's first line starts. -/
def placeS : Sym :=
  .bin .add .W64 (.load 0 248 8) (.bin .mul .W64 (.bin .sub .W64 (.bin .add .W64 (.load 0 88 8)
    (.bin .mul .W64 (.load 1 128 8) blkS)) (.load 2 24 8)) (.load 2 16 8))

/-- The first residue of the task. -/
def residS : Sym := .bin .mul .W64 (.load 1 152 8) (.reg .rax)

/-- **A leaf in the loop** that writes the slots `ws` of the frame, each with its value: RSP, R15, and memory. A call
also writes its return address, at offset 0. -/
def loopOk (ws : List (Nat × Sym)) (S : SState) : Bool :=
  decide (S.reg .r15 = some (.ptr 1 0)) && ws.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) &&
    ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 520 ((0, 8) :: ws.map fun w => (w.1, w.1 + 8)) S.mem

/-- The leaf has these registers. -/
def regsOk (rs : List (Reg64 × Sym)) (S : SState) : Bool := rs.all fun p => decide (S.reg p.1 = some p.2)

/-- **The call of `run_layers`**: its arguments, in the registers and on the stack. -/
def otherOk (S : SState) : Bool :=
  regsOk [(.rsp, .ptr 0 0), (.r15, .ptr 1 0), (.r13, .reg .r13), (.rbx, .load 1 96 8), (.rbp, .load 1 136 8),
      (.rdi, .reg .r12), (.rsi, .load 0 120 8), (.rdx, .load 0 152 8), (.rcx, .load 0 104 8), (.r8, .load 0 128 8),
      (.r9, .bin .add .W64 (.load 1 80 8) (.load 1 88 8))] S &&
    ([(8, .load 1 144 8), (16, .load 1 80 8), (24, .load 1 80 8), (32, .reg .r14), (40, .lit 0)] :
      List (Nat × Sym)).all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) &&
    ProverX64V3Clmul.Trace.writesIn [0] S && ProverX64V3Clmul.Runtime.keepsOff 0 568 [(0, 48)] S.mem

/-- **After `run_layers`**: the frame's RSP, the row's stride in words in RBP. -/
def backOkL (S : SState) : Bool :=
  regsOk [(.rsp, .bin .add .W64 (.lit 48) (.reg .rsp)), (.r15, .reg .r15), (.r13, .reg .r13),
      (.rbp, .bin .mul .W64 (.reg .rbp) (.reg .rbx))] S && ProverX64V3Clmul.Trace.writesIn [] S

/-- What the head of a block writes. -/
def headWs : List (Nat × Sym) :=
  [(48, .load 1 128 8), (184, .load 2 24 8), (192, .load 2 16 8), (40, placeS), (112, blkS)]

end

public section

theorem wOct_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 941 sLoop = some [⟨[], S, .at 956⟩] ∧
    loopOk [(384, .bin .add .W64 (.reg .rax) (.lit 1)), (400, .reg .rax), (248, .bin .mul .W64 (.reg .rax) (.lit 8))]
      S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.rax, .load 0 64 8)] S = true :=
  ⟨_, wOct, by decide +kernel⟩

theorem wTask_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 956 sLoop =
      some [⟨[], S, .call fillL 967⟩] ∧
    loopOk [(408, .reg .rax), (88, residS)] S = true ∧
    regsOk [(.rsp, .ptr 0 0), (.r12, .reg .r12), (.rdi, .load 0 392 8), (.rsi, .load 0 56 8), (.rdx, .load 0 80 8),
      (.rcx, residS), (.r8, .load 0 400 8)] S = true :=
  ⟨_, wTask, by decide +kernel⟩

theorem wFill_run : ∃ S0 S1, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 967 sLoop =
      some [⟨[(cNoLeft, true)], S0, .at 951⟩, ⟨[(cNoLeft, false)], S1, .at 982⟩] ∧
    (loopOk [(256, .load 1 112 8)] S0 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12)] S0 = true) ∧
    loopOk [(256, .load 1 112 8), (160, .bin .add .W64 (.load 1 120 8) (.lit 18446744073709551615))] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r14, .load 1 120 8)] S1 = true :=
  ⟨_, _, wFill, by decide +kernel⟩

theorem wStep_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 976 sLoop =
      some [⟨[(cOut, true)], S, .at 951⟩, ⟨[(cOut, false)], S, .at 982⟩] ∧
    loopOk [(160, .bin .sub .W64 (.load 0 160 8) (.lit 1))] S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .load 0 168 8), (.r14, .load 0 112 8)] S = true :=
  ⟨_, wStep, by decide +kernel⟩

theorem wHead_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 982 sLoop =
      some [⟨[(cOther, true)], S, .at 1159⟩, ⟨[(cOther, false)], S, .at 1002⟩] ∧
    loopOk headWs S = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.r13, .load 3 0 8), (.r14, blkS)] S = true :=
  ⟨_, wHead, by decide +kernel⟩

theorem wNext_run : ∃ S0 S1 S2, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 951 sLoop =
      some [⟨[(cLast, true), (cStop, true)], S0, .at 1516⟩, ⟨[(cLast, false), (cStop, true)], S1, .at 941⟩,
        ⟨[(cStop, false)], S2, .at 956⟩] ∧
    (loopOk [(240, .bin .add .W64 (.lit 64) (.load 0 240 8))] S0 = true ∧ regsOk [(.rsp, .ptr 0 8)] S0 = true) ∧
    (loopOk [(240, .bin .add .W64 (.lit 64) (.load 0 240 8))] S1 = true ∧
      regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.rax, .load 0 384 8)] S1 = true) ∧
    loopOk [] S2 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r12, .reg .r12), (.rax, nextS)] S2 = true :=
  ⟨_, _, _, wNext, by decide +kernel⟩

theorem wOther_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 1159 sOther =
    some [⟨[], S, .call layersL 1178⟩] ∧ otherOk S = true :=
  ⟨_, wOther, by decide +kernel⟩

theorem wBack_run : ∃ S, run ProverX64V3Clmul.Ntt.RunClosure0.code jtB cutsB 1178 (initRo [] []) =
    some [⟨[], S, .at 1180⟩] ∧ backOkL S = true :=
  ⟨_, wBack, by decide +kernel⟩

end

end ProverX64V3Clmul.Ntt.GatheredRun
