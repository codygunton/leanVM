module

public import ProverX64V3Clmul.Ntt.Deep.IpWalks
public meta import ProverX64V3Clmul.Ntt.Deep.IpWalks
public import Bridge.ProverX64V3Clmul.Code.Ntt.WithMessageClosure1
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.WithMessageClosure1
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s closure: the walks of a claim

Region `0` is the frame, 248 bytes from the return address of a callee to the entry's RSP. The cell is the worker's `SCRATCH`, 40 bytes.

- `wE`: from the entry to the call of `__tls_get_addr` (it returns to 36). `wT`: from there to the borrow (42), or to the call of `register` (it returns to 355). `wA`: from that return to the borrow.
- `wB`: from the borrow to 97, to the resize (67), or to the call of `do_reserve_and_handle` (it returns to 370).
- `wC`, `wD`, `wZ`, `wF`: the resize: 370 to 67, 67 to `memset` or to 86, `memset`'s return (80) to 86, and 86 to 97.
- `wL`: from 97 to the head of the loop over the tasks (134). Region `1` is the output's record, whose byte at 8 is 2: no output.
- `wH`: from the head to a division. `w64`, `w32`: from the division to 196, or to the loop that copies the message (158). `wK`, `wM`: a turn of that loop, to `memcpy` and from its return (169).
- `wG`: from 196 to the call of `run_layers`. Region `0` starts 48 bytes lower, for the callee's arguments. `wI`: from its return (214) to the sink's call.
- `wR`: from the sink's return (227) to the head, or to the end (290). `wX`: from there to the caller.
-/

namespace ProverX64V3Clmul.Ntt.DeepMsg

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk reserveSym)
open ProverX64V3Clmul.Ntt.Deep (slotsOk cellV regL layL lenV len8V freeV)

set_option Elab.async false

@[expose] public section

/-- The jumps, each with its target. -/
def jtM : List (Nat × Nat) :=
  [(39, 349), (41, 358), (50, 97), (59, 93), (66, 364), (73, 86), (99, 341), (104, 290), (115, 134), (133, 290), (138, 373), (146, 178), (151, 184), (154, 193), (163, 306), (171, 158), (176, 196), (183, 152),
    (187, 323), (189, 317), (192, 196), (218, 227), (229, 129), (292, 294), (351, 361), (357, 42), (372, 67)]

/-- The state byte's address, as the code writes it. -/
def cell32V : Sym := .bin .add .W64 (.reg .rax) (.bin .add .W64 (.label scratchDtpoffLabel) (.lit 32))

def sE : SState := initRo [1, 2] [248, 96, 8] [(.rsp, .ptr 0 240), (.rdi, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]
def sT : SState := initRo [1] [248, 40] [(.rsp, .ptr 0 8)] [] [] [(cellV, 1, 0), (cell32V, 1, 32)]
def sA : SState := initRo [] [248, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def sC : SState := initRo [0, 1] [248, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]
def sD : SState := initRo [1, 2] [248, 40, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [(gotLabel "memset", 2)]
def sZ : SState := initRo [0] [248] [(.rsp, .ptr 0 8)]
def sF : SState := initRo [0] [248, 40, 64] [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)] [] [alignFactAt 2 0 32] [(.load 0 16 8, 1, 0)]
def sL : SState := (initRo [1, 2] [248, 16, 40] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [] [(.load 0 16 8, 2, 0)]).withKnownBytes 1 8 1 (.lit 2)
def sH : SState := initRo [1, 2] [248, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 168 8, 1, 0), (.load 0 160 8, 2, 0)]
def sK : SState := initRo [1] [248, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)]
def sM : SState := initRo [0] [248] [(.rsp, .ptr 0 8)]
def sG : SState := initRo [1, 2, 3, 4] [296, 8, 8, 8, 8] [(.rsp, .ptr 0 56)] [] [] [(.load 0 192 8, 1, 0), (.load 0 168 8, 2, 0), (.load 0 176 8, 3, 0), (.load 0 184 8, 4, 0)]
def sI : SState := initRo [1, 2, 3] [296, 16, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 128 8, 1, 0), (.load 0 160 8, 2, 0), (.load 1 8 8, 3, -40)]
def sR : SState := (initRo [1] [248, 16] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]).withKnownBytes 1 8 1 (.lit 2)
def sX : SState := (initRo [] [248, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]).withKnownBytes 0 15 1 (.lit 2)

sym_walk wE := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [42] 0 sE

sym_walk wT := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [42, 358, 361] 36 sT

sym_walk wA := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [42, 358] 355 sA

sym_walk wB := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [67, 93, 97] 42 sA

sym_walk wC := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [67] 370 sC

sym_walk wD := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [86] 67 sD

sym_walk wZ := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [86] 80 sZ

sym_walk wF := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [97] 86 sF

sym_walk wL := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [134, 290, 341] 97 sL

sym_walk wH := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [373] 134 sH

sym_walk w64 := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [158, 193, 196, 317, 323] 150 (afterDiv 0 1 wH.S2)

sym_walk w32 := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [158, 193, 196, 317, 323] 182 (afterDiv 0 1 wH.S1)

sym_walk wK := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [306] 158 sK

sym_walk wM := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [158, 196] 169 sM

sym_walk wG := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [] 196 sG

sym_walk wI := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [227] 214 sI

sym_walk wR := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [134, 230, 290] 227 sR

sym_walk wX := run ProverX64V3Clmul.Ntt.WithMessageClosure1.code jtM [] 290 sX

/-! ## The values -/

/-- The cell's state byte, and its tests. -/
def stateM : Sym := .un (.zext .W8) .W32 (.load 1 32 1)
def cFirstM : SBool := .not (.cmp .eq .W32 (.bin .and .W32 stateM stateM) (.lit 0))
def cDeadM : SBool := .not (.cmp .eq .W32 stateM (.lit 1))
def cBusyM : SBool := .not (.cmp .eq .W64 (.load 1 0 8) (.lit 0))

/-- The lines that a task needs, for its words in RBP, and the tests on them. -/
def linesM : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .rbp) (.lit 3)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.reg .rbp)) (.lit 7)) (.lit 1)) (.lit 1) (.lit 0))
def addM : Sym := .bin .sub .W64 linesM lenV
def cEnoughM : SBool := .not (.cmp .ult .W64 len8V (.reg .rbp))
def cNoneM : SBool := .or (.cmp .ult .W64 linesM lenV) (.cmp .eq .W64 linesM lenV)
def cRoomM : SBool := .and (.not (.cmp .ult .W64 addM freeV)) (.not (.cmp .eq .W64 addM freeV))

/-- The first new line, `memset`'s length, and after it the last line and its index. -/
def newM : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .r14) (.lit 6))
def zeroM : Sym := .bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .r15)) (.reg .rbx)) (.lit 6)
def lastM : Sym :=
  .bin .add .W64 (.lit 18446744073709551552)
    (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r14) (.reg .r12)) (.lit 6)) (.reg .r13))
def incM : Sym := .bin .add .W64 (.reg .r14) (.lit 1)

/-- The lines are shorter than a task. The claim is empty. -/
def cShortM : SBool :=
  .and (.not (.cmp .ult .W64 (.reg .rbp) (.reg .rbx))) (.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx)))
def cEmptyM : SBool := .not (.cmp .ult .W64 (.load 0 32 8) (.load 0 64 8))

/-- The message is empty. The 32-bit division. The task's first word. -/
def startM : Sym := .bin .mul .W64 (.load 2 0 8) (.reg .rbx)
def cZeroM : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)
def cSmallM : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 startM (.load 1 0 8)) (.lit 32)) (.lit 0)

/-- The task is not longer than the message, or it is. The task's words pass the message's end. -/
def cOneM : SBool := .or (.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8)) (.cmp .eq .W64 (.load 2 0 8) (.load 1 0 8))
def cManyM : SBool :=
  .and (.not (.cmp .ult .W64 (.load 2 0 8) (.load 1 0 8))) (.not (.cmp .eq .W64 (.load 2 0 8) (.load 1 0 8)))
def cOffM : SBool := .cmp .ult .W64 (.load 0 40 8) (.var 1)
def restM : Sym := .bin .sub .W64 (.load 0 40 8) (.var 1)
def cPastM : SBool := .and (.not (.cmp .ult .W64 (.load 2 0 8) restM)) (.not (.cmp .eq .W64 (.load 2 0 8) restM))
def cNoWordsM : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbp) (.reg .rbp)) (.lit 0)
def srcM : Sym := .bin .add .W64 (.load 0 88 8) (.bin .mul .W64 (.var 1) (.lit 8))

/-- The words of a turn of the copy, and the test that the message has them. The copy is not done. -/
def turnM : Sym := .ite (.cmp .ult .W64 (.reg .r14) (.reg .rbp)) (.reg .r14) (.reg .rbp)
def cLongM : SBool := .and (.not (.cmp .ult .W64 turnM (.load 0 40 8))) (.not (.cmp .eq .W64 turnM (.load 0 40 8)))
def cMoreM : SBool := .not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx))

/-- The sink is null. The claim's last task is done. -/
def cNullM : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)
def nextM : Sym := .bin .add .W64 (.reg .rbx) (.lit 1)
def cLastM : SBool := .cmp .eq .W64 nextM (.load 0 64 8)

/-- **A leaf of `wB`** writes three words of the frame and the cell's borrow flag. -/
def takenM (S : SState) : Bool :=
  [(16, Sym.ptr 1 0), (32, .reg .rbx), (48, .reg .r13)].all
      (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) && ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 248 [(0, 8), (16, 24), (32, 40), (48, 56)] S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(0, 8)] S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit 18446744073709551615) S.mem

/-- The prologue's words. -/
def proS : List (Nat × Sym) :=
  [(64, .reg .rdx), (160, .load 1 0 8), (168, .load 1 16 8), (88, .load 1 24 8), (40, .load 1 32 8), (152, .load 1 40 8),
    (144, .load 1 48 8), (136, .load 1 56 8), (128, .load 1 64 8), (120, .load 1 72 8), (80, .load 1 80 8),
    (112, .load 1 88 8), (192, .reg .rbx), (200, .reg .r12), (208, .reg .r13), (216, .reg .r14), (224, .reg .r15),
    (232, .reg .rbp)]

/-- The words that the code writes before the loop, and `run_layers`' arguments on the stack. -/
def loopS : List (Nat × Sym) :=
  [(24, .load 2 16 8), (104, .reg .rbp), (56, .bin .mul .W64 (.reg .rbp) (.lit 8)),
    (72, .bin .mul .W64 (.load 0 32 8) (.lit 8)), (96, .bin .add .W64 (.lit 32) (.load 2 16 8))]
def argS : List (Nat × Sym) :=
  [(8, .load 4 0 8), (16, .load 3 0 8), (24, .load 2 0 8), (32, .reg .rbx), (40, .lit 0)]

end

public section

open ProverX64V3Clmul.Ntt.WithMessageClosure1 (code)

theorem wE_ok : slotsOk 248 0 proS wE.S0 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .label scratchTlsIndexLabel), (.rbx, .reg .rsi), (.rbp, .load 2 0 8),
      (.r13, .load 1 8 8)] wE.S0 = true := by
  decide +kernel

theorem wT_run : run code jtM [42, 358, 361] 36 sT = some
    [⟨[(cDeadM, true), (cFirstM, true)], wT.S0, .at 361⟩, ⟨[(cDeadM, false), (cFirstM, true)], wT.S1, .call regL 355⟩,
      ⟨[(cBusyM, true), (cFirstM, false)], wT.S2, .at 358⟩, ⟨[(cBusyM, false), (cFirstM, false)], wT.S2, .at 42⟩] := wT

theorem wT_ok : (slotsOk 248 0 [] wT.S1 = true ∧ regsOk [(.rsp, .ptr 0 0), (.rdi, cellV), (.r14, cellV),
      (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)] wT.S1 = true) ∧
    slotsOk 248 0 [] wT.S2 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r14, cellV), (.rbx, .reg .rbx), (.rbp, .reg .rbp),
      (.r13, .reg .r13)] wT.S2 = true := by
  decide +kernel

theorem wA_ok : regsOk [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)]
      wA.S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1] wA.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(32, 33)] wA.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 32 1 (.lit 0) wA.S0.mem = true := by
  decide +kernel

theorem wB_run : run code jtM [67, 93, 97] 42 sA = some [⟨[(cEnoughM, true)], wB.S0, .at 97⟩,
    ⟨[(cNoneM, true), (cEnoughM, false)], wB.S1, .at 93⟩,
    ⟨[(cRoomM, true), (cNoneM, false), (cEnoughM, false)], wB.S2, .call reserveSym 370⟩,
    ⟨[(cRoomM, false), (cNoneM, false), (cEnoughM, false)], wB.S3, .at 67⟩] := wB

theorem wB_ok : (takenM wB.S0 = true ∧
      regsOk [(.rsp, .ptr 0 8), (.rbx, len8V), (.rbp, .reg .rbp), (.r13, .reg .r13)] wB.S0 = true) ∧
    (takenM wB.S2 = true ∧ regsOk [(.rsp, .ptr 0 0), (.rdi, .ptr 1 8), (.rsi, lenV), (.rdx, addM), (.rcx, .lit 64),
      (.r8, .lit 64), (.rbx, linesM), (.r12, addM), (.r15, lenV), (.rbp, .reg .rbp)] wB.S2 = true) ∧
    takenM wB.S3 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0), (.r14, lenV), (.rbx, linesM), (.r12, addM),
      (.r15, lenV), (.rbp, .reg .rbp)] wB.S3 = true := by
  decide +kernel

theorem wC_ok : wC.S0.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.rcx, .load 0 16 8), (.r14, .load 1 24 8), (.rbx, .reg .rbx),
    (.r12, .reg .r12), (.r15, .reg .r15), (.rbp, .reg .rbp)] wC.S0 = true := by
  decide +kernel

theorem wD_ok : (wD.S0.mem = [] ∧
      regsOk [(.rsp, .ptr 0 8), (.rdi, newM), (.r14, .reg .r14), (.rbp, .reg .rbp)] wD.S0 = true) ∧
    slotsOk 248 0 [] wD.S1 = true ∧ regsOk [(.rsp, .ptr 0 0), (.rdi, newM), (.rsi, .lit 0), (.rdx, zeroM),
      (.r13, .load 1 16 8), (.r14, .reg .r14), (.r12, .reg .r12), (.rbp, .reg .rbp)] wD.S1 = true := by
  decide +kernel

theorem wZ_ok : wZ.S0.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.rdi, lastM),
    (.r14, .bin .sub .W64 (.bin .add .W64 (.reg .r12) (.reg .r14)) (.lit 1)), (.rbp, .reg .rbp)] wZ.S0 = true := by
  decide +kernel

theorem wF_ok : regsOk [(.rsp, .ptr 0 8), (.rbx, .bin .shl .W64 incM (.lit 3)), (.r13, .load 0 48 8), (.rbp, .reg .rbp)]
      wF.S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1, 2] wF.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(24, 32)] wF.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 24 8 incM wF.S0.mem = true := by
  decide +kernel

theorem wL_run : run code jtM [134, 290, 341] 97 sL = some [⟨[(cShortM, true)], wL.S0, .at 341⟩,
    ⟨[(cEmptyM, true), (cShortM, false)], wL.S1, .at 290⟩, ⟨[(cEmptyM, false), (cShortM, false)], wL.S2, .at 134⟩] := wL

theorem wL_ok : loopS.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 wL.S2.mem) = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 15 1 (.lit 2) wL.S2.mem = true ∧
    ProverX64V3Clmul.Trace.writesIn [0] wL.S2 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 0 248 ((15, 16) :: loopS.map fun w => (w.1, w.1 + 8)) wL.S2.mem = true ∧
    regsOk [(.rsp, .ptr 0 8), (.rbx, .load 0 32 8), (.rbp, .reg .rbp), (.r13, .ptr 1 0)] wL.S2 = true := by
  decide +kernel

/-- The two divisions. -/
theorem code_149 : ProverX64V3Clmul.Ntt.WithMessageClosure1.code[149]? = some (divDir .W64 .r14) := by decide +kernel
theorem code_181 : ProverX64V3Clmul.Ntt.WithMessageClosure1.code[181]? = some (divDir .W32 .r14) := by decide +kernel

theorem wH_run : run code jtM [373] 134 sH = some [⟨[(cZeroM, true)], wH.S0, .at 373⟩,
    ⟨[(cSmallM, true), (cZeroM, false)], wH.S1, .stuck 181⟩, ⟨[(cSmallM, false), (cZeroM, false)], wH.S2, .stuck 149⟩] := wH

theorem wH_ok : (wH.S1.reg .rax = some (.un .trunc .W32 startM) ∧ wH.S1.reg .r14 = some (.load 1 0 8) ∧
      wH.S1.reg .rdx = some (.lit 0)) ∧
    wH.S2.reg .rax = some startM ∧ wH.S2.reg .r14 = some (.load 1 0 8) ∧ wH.S2.reg .rdx = some (.lit 0) := by
  decide +kernel

theorem w64_run : run code jtM [158, 193, 196, 317, 323] 150 (afterDiv 0 1 wH.S2) = some
    [⟨[(cOffM, true), (cOneM, true)], w64.S0, .at 323⟩, ⟨[(cPastM, true), (cOffM, false), (cOneM, true)], w64.S1, .at 317⟩,
      ⟨[(cPastM, false), (cOffM, false), (cOneM, true)], w64.S2, .at 196⟩,
      ⟨[(cNoWordsM, true), (cOneM, false)], w64.S3, .at 193⟩, ⟨[(cNoWordsM, false), (cOneM, false)], w64.S4, .at 158⟩] := w64

theorem w32_run : run code jtM [158, 193, 196, 317, 323] 182 (afterDiv 0 1 wH.S1) = some
    [⟨[(cNoWordsM, true), (cManyM, true)], w32.S0, .at 193⟩, ⟨[(cNoWordsM, false), (cManyM, true)], w32.S1, .at 158⟩,
      ⟨[(cOffM, true), (cManyM, false)], w32.S2, .at 323⟩, ⟨[(cPastM, true), (cOffM, false), (cManyM, false)], w32.S3, .at 317⟩,
      ⟨[(cPastM, false), (cOffM, false), (cManyM, false)], w32.S4, .at 196⟩] := w32

/-- The source is the message. -/
theorem wOne_ok : (slotsOk 248 0 [] w64.S2 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rbx, .reg .rbx), (.rbp, .reg .rbp),
      (.r13, .reg .r13), (.r15, .load 2 0 8), (.rcx, srcM)] w64.S2 = true) ∧
    slotsOk 248 0 [] w32.S4 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rbx, .reg .rbx), (.rbp, .reg .rbp),
      (.r13, .reg .r13), (.r15, .load 2 0 8), (.rcx, srcM)] w32.S4 = true := by
  decide +kernel

/-- Before the copy. -/
theorem wMany_ok : (slotsOk 248 0 [(32, .reg .rbx)] w64.S4 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rbp, .reg .rbp),
      (.r13, .load 0 24 8), (.r14, .load 1 0 8), (.r15, .load 2 0 8)] w64.S4 = true) ∧
    slotsOk 248 0 [(32, .reg .rbx)] w32.S1 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rbp, .reg .rbp),
      (.r13, .load 0 24 8), (.r14, .load 1 0 8), (.r15, .load 2 0 8)] w32.S1 = true := by
  decide +kernel

theorem wK_run : run code jtM [306] 158 sK = some [⟨[(cLongM, true)], wK.S0, .at 306⟩,
    ⟨[(cLongM, false)], wK.S1, .callAt (.load 1 0 8) 169⟩] := wK

theorem wK_ok : slotsOk 248 0 [] wK.S1 = true ∧ regsOk [(.rsp, .ptr 0 0), (.rbx, turnM), (.rdi, .reg .r13),
    (.rsi, .load 0 88 8), (.rdx, .bin .mul .W64 turnM (.lit 8)), (.rbp, .reg .rbp), (.r13, .reg .r13),
    (.r14, .reg .r14), (.r15, .reg .r15)] wK.S1 = true := by
  decide +kernel

theorem wM_run : run code jtM [158, 196] 169 sM = some [⟨[(cMoreM, true)], wM.S0, .at 158⟩,
    ⟨[(cMoreM, false)], wM.S1, .at 196⟩] := wM

theorem wM_ok : (wM.S0.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.rbp, .bin .sub .W64 (.reg .rbp) (.reg .rbx)),
      (.r13, .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 8))), (.r14, .reg .r14),
      (.r15, .reg .r15)] wM.S0 = true) ∧
    wM.S1.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.rbx, .load 0 32 8), (.rcx, .lit 0), (.rbp, .load 0 104 8),
      (.r13, .load 0 48 8), (.r15, .reg .r15)] wM.S1 = true := by
  decide +kernel

/-- At the call of `run_layers`: its five arguments on the stack, and the zero for no live rows. -/
theorem wG_ok : slotsOk 296 0 argS wG.S0 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .load 0 200 8), (.rsi, .load 0 72 8), (.rdx, .reg .rbp), (.rcx, .reg .rcx),
      (.r8, .reg .r15), (.r9, .load 1 0 8), (.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13)] wG.S0 = true := by
  decide +kernel

theorem wI_run : run code jtM [227] 214 sI = some [⟨[(cNullM, true)], wI.S0, .at 227⟩,
    ⟨[(cNullM, false)], wI.S1, .callAt (.load 3 0 8) 227⟩] := wI

theorem wI_ok : slotsOk 296 48 [] wI.S1 = true ∧
    regsOk [(.rsp, .ptr 0 48), (.rdi, .load 1 0 8), (.rsi, .bin .shl .W64 (.reg .rbx)
      (.un (.zext .W8) .W32 (.load 2 0 1))), (.rdx, .load 0 72 8), (.rcx, .reg .rbp), (.rbx, .reg .rbx),
      (.rbp, .reg .rbp), (.r13, .reg .r13)] wI.S1 = true := by
  decide +kernel

theorem wR_run : run code jtM [134, 230, 290] 227 sR = some [⟨[(cLastM, true)], wR.S0, .at 290⟩,
    ⟨[(cLastM, false)], wR.S0, .at 134⟩] := wR

theorem wR_ok : slotsOk 248 0 [(72, .bin .add .W64 (.lit 8) (.load 0 72 8))] wR.S0 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.rbx, nextM), (.rbp, .reg .rbp), (.r13, .ptr 1 0)] wR.S0 = true := by
  decide +kernel

/-- The borrow is given back. At the return the registers are the caller's. -/
theorem wX_ok : wX.S0.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧
    ProverX64V3Clmul.Trace.writesIn [1] wX.S0 = true ∧
    regsOk [(.rsp, .ptr 0 248), (.rbx, .load 0 192 8), (.r12, .load 0 200 8), (.r13, .load 0 208 8),
      (.r14, .load 0 216 8), (.r15, .load 0 224 8), (.rbp, .load 0 232 8)] wX.S0 = true := by
  decide +kernel

end

#guard_axioms wT_run
#guard_axioms wB_run
#guard_axioms wL_run
#guard_axioms wH_run
#guard_axioms w64_run
#guard_axioms w32_run
#guard_axioms wK_run
#guard_axioms wM_run
#guard_axioms wI_run
#guard_axioms wR_run

end ProverX64V3Clmul.Ntt.DeepMsg
