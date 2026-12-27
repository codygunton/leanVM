module

public import ProverX64V3Clmul.Ntt.GatheredRun.GrowWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure: the walks of a deferred task

Region `0` is the frame, 168 bytes from the return address of a callee to the entry's RSP. The cell is the worker's
`SCRATCH`, 40 bytes.

- `wE`: from the entry to the call of `__tls_get_addr` (it returns to 16). `wT`: from there to the head (29).
- `wH`: from the head to a division. `w64`, `w32`: from the division to the borrow (99), or to the call of `register`.
  Regions `1` to `7` are the job's words, each at the address that a load gives: the environment's two words, the view,
  the word with the captures' address, the captures, the first task, the plan, and a task's words. Region `8` is the
  cell. The plan's byte at 80 is 1: the task is deferred.
- `wA`: from the return of `register` (229) to the borrow.
- `wB`: from the borrow to 157, to the resize (122), or to the call of `do_reserve_and_handle` (it returns to 240).
- `wC`, `wD`, `wZ`, `wF`: the resize, as in `GatheredPass::run`: 240 to 122, 122 to `memset` or to 146, `memset`'s
  return (139) to 146, and 146 to 157.
- `wG`: from 157 to the call of `run_layers`. Region `0` starts 48 bytes lower, for the callee's arguments.
- `wI`: from the return of `run_layers` (180) to the sink's call.
- `wN`: from the sink's return (192) to the head, or to the caller.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk)

set_option Elab.async false

@[expose] public section

/-- The jumps, each with its target. -/
def jtI : List (Nat × Nat) :=
  [(10, 244), (20, 29), (28, 244), (34, 267), (40, 58), (47, 66), (56, 69), (65, 48), (77, 194), (96, 223), (98, 261),
    (106, 157), (115, 152), (121, 233), (129, 146), (159, 253), (184, 22), (192, 22), (225, 264), (231, 99), (232, 261),
    (243, 122)]

/-- The head's words: each region from `1` to `8` is at the address that a load gives. -/
def headA : List (Sym × Nat × Int) :=
  [(.load 0 96 8, 1, 0), (.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0), (.load 4 0 8, 5, 0),
    (.load 4 8 8, 6, 0), (.load 4 16 8, 7, 0), (.load 0 8 8, 8, 0)]

def sE : SState := initRo [1] [168, 8] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]
def sT : SState := initRo [] [168] [(.rsp, .ptr 0 8)]
def sH : SState :=
  (initRo [1, 2, 3, 4, 5, 6, 7, 8] [168, 16, 24, 8, 80, 8, 81, 8, 40] [(.rsp, .ptr 0 8)] [] [] headA).withKnownBytes
    6 80 1 (.lit 1)
def sA : SState := initRo [] [168, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def sB : SState :=
  initRo [] [168, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.load 0 8 8, 1, 0), (.load 0 32 8, 1, 8)]
def sC : SState := initRo [0, 1] [168, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0)]
def sD : SState := initRo [1, 2] [168, 40, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memset", 2)] [] [(.load 0 8 8, 1, 0)]
def sZ : SState := initRo [0] [168] [(.rsp, .ptr 0 8)]
def sF : SState := initRo [0] [168, 40, 64] [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)] [] [alignFactAt 2 0 32]
  [(.load 0 8 8, 1, 0)]
def sG : SState := initRo [1, 2, 3, 4, 5] [216, 8, 8, 8, 8, 40] [(.rsp, .ptr 0 56)] [] []
  [(.load 0 104 8, 1, 0), (.load 0 96 8, 2, 0), (.load 0 120 8, 3, 0), (.load 0 128 8, 4, 0), (.load 0 56 8, 5, 0)]
def sI : SState := initRo [1, 2, 3] [216, 16, 8, 8] [(.rsp, .ptr 0 8)] [] []
  [(.load 0 136 8, 1, 0), (.load 0 88 8, 2, 0), (.load 1 8 8, 3, -40)]
def sN : SState := initRo [] [168, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 8 8, 1, 0)]

sym_walk wE := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [244] 0 sE

sym_walk wT := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [29] 16 sT

sym_walk wH := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [267] 29 sH

sym_walk w64 := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [66, 99, 261, 264] 44 (afterDiv 0 1 wH.S2)

sym_walk w32 := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [66, 99, 261, 264] 62 (afterDiv 0 1 wH.S1)

sym_walk wA := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [99, 261] 229 sA

sym_walk wB := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [122, 152, 157] 99 sB

sym_walk wC := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [122] 240 sC

sym_walk wD := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [146] 122 sD

sym_walk wZ := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [146] 139 sZ

sym_walk wF := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [157] 146 sF

sym_walk wG := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [253] 157 sG

sym_walk wI := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [22] 180 sI

sym_walk wN := run ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code jtI [29] 192 sN

/-! ## The values -/

/-- `register`, `do_reserve_and_handle` and `run_layers`. -/
def regL : Label :=
  "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register"
def layL : Label :=
  "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB4_8twiddles14AdditiveNttF6410run_layers"

/-- The cell's address and the address of its capacity, from `__tls_get_addr`'s result. -/
def cellV : Sym := .bin .add .W64 (.reg .rax) (.label scratchDtpoffLabel)
def cell8V : Sym := .bin .add .W64 (.reg .rax) (.bin .add .W64 (.label scratchDtpoffLabel) (.lit 8))

/-- The task's words are 0. The 32-bit division. -/
def cZeroI : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)
def cSmallI : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 16 8) (.load 2 8 8)) (.lit 32)) (.lit 0)

/-- The number of tasks, from the division's results, and the test that the task is one of them. -/
def cntI : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))
def cInI : SBool := .cmp .ult .W64 (.reg .r15) cntI

/-- The cell's state byte, and its tests. -/
def stateI : Sym := .un (.zext .W8) .W32 (.load 8 32 1)
def cFirstI : SBool := .not (.cmp .eq .W32 (.bin .and .W32 stateI stateI) (.lit 0))
def cDeadI : SBool := .not (.cmp .eq .W32 stateI (.lit 1))
def cBusyI : SBool := .not (.cmp .eq .W64 (.load 8 0 8) (.lit 0))

/-- The offset of the task's rows, their address, their words, and the task's number in the domain. -/
def offI : Sym := .bin .mul .W64 (.load 2 8 8) (.reg .r15)
def rowI : Sym := .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 offI (.lit 3))
def lenI : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) offI) (.load 2 8 8))) (.load 2 8 8)
    (.bin .sub .W64 (.load 2 16 8) offI)
def taskI : Sym := .bin .add .W64 (.reg .r15) (.load 5 0 8)

/-- The task's words of the frame, and its registers. -/
def taskWs : List (Nat × Sym) :=
  [(24, .load 7 0 8), (56, .load 4 32 8), (88, .load 4 64 8), (40, .load 4 72 8), (80, .load 4 40 8),
    (72, .load 4 48 8), (64, .load 4 24 8)]
def taskRs : List (Reg64 × Sym) :=
  [(.rbx, .load 0 8 8), (.r12, .load 4 56 8), (.r13, rowI), (.rbp, lenI), (.r14, taskI), (.r15, .reg .r15)]

/-- The registers that hold the task from the borrow on. -/
def keepRs : List (Reg64 × Sym) :=
  [(.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15), (.rbp, .reg .rbp)]

/-- The lines of the cell, the lines that a task needs, and the tests on them. -/
def lenV : Sym := .load 1 24 8
def needV : Sym := .load 0 24 8
def len8V : Sym := .bin .mul .W64 lenV (.lit 8)
def linesV : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 needV (.lit 3)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 needV (.lit 7)) (.lit 1)) (.lit 1) (.lit 0))
def addV : Sym := .bin .sub .W64 linesV lenV
def freeV : Sym := .bin .sub .W64 (.load 1 8 8) lenV
def cEnoughV : SBool := .not (.cmp .ult .W64 len8V needV)
def cNoneV : SBool := .or (.cmp .ult .W64 linesV lenV) (.cmp .eq .W64 linesV lenV)
def cRoomV : SBool := .and (.not (.cmp .ult .W64 addV freeV)) (.not (.cmp .eq .W64 addV freeV))

/-- The first new line, `memset`'s length, and after it the last line and its index. -/
def newV : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rcx) (.lit 6))
def zeroV : Sym := .bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .rbx)) (.reg .r12)) (.lit 6)
def endV : Sym := .bin .add .W64 (.reg .r12) (.reg .rbx)
def lastV : Sym :=
  .bin .add .W64 (.lit 18446744073709551552) (.bin .add .W64 (.load 0 16 8) (.bin .shl .W64 endV (.lit 6)))
def incV : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)

/-- The scratch is shorter than the task. The sink is null. The claim's last task is done. -/
def cShortV : SBool :=
  .and (.not (.cmp .ult .W64 (.reg .rsi) (.reg .r12))) (.not (.cmp .eq .W64 (.reg .rsi) (.reg .r12)))
def cNullV : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)
def cLastV : SBool := .cmp .eq .W64 (.load 0 104 8) (.bin .add .W64 (.reg .r15) (.lit 1))

/-- **A leaf that writes the slots `ws`** of region `0`, `n` bytes, each with its value, and at most a callee's return
address at `r`. -/
def slotsOk (n r : Nat) (ws : List (Nat × Sym)) (S : SState) : Bool :=
  ws.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) && ProverX64V3Clmul.Trace.writesIn [0] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 n ((r, r + 8) :: ws.map fun w => (w.1, w.1 + 8)) S.mem

/-- **A leaf of `wB`** writes the slots `ws` and the cell's borrow flag. -/
def takenOk (ws : List (Nat × Sym)) (S : SState) : Bool :=
  ws.all (fun w => ProverX64V3Clmul.Runtime.wroteAt 0 w.1 8 w.2 S.mem) && ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 168 ((0, 8) :: ws.map fun w => (w.1, w.1 + 8)) S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(0, 8)] S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit 18446744073709551615) S.mem

end

public section

open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0 (code)

/-- The prologue's words. -/
theorem wE_ok : slotsOk 168 0 [(96, .load 1 0 8), (104, .reg .rdx), (112, .reg .rbx), (120, .reg .r12),
      (128, .reg .r13), (136, .reg .r14), (144, .reg .r15), (152, .reg .rbp)] wE.S1 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .label scratchTlsIndexLabel), (.r15, .reg .rsi)] wE.S1 = true := by
  decide +kernel

theorem wT_ok : slotsOk 168 0 [(8, cellV), (32, cell8V)] wT.S0 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .reg .r15)] wT.S0 = true := by
  decide +kernel

/-- The two divisions. -/
theorem code_43 : ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code[43]? = some (divDir .W64 .rdi) := by decide +kernel
theorem code_61 : ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code[61]? = some (divDir .W32 .rdi) := by decide +kernel

theorem wH_run : run code jtI [267] 29 sH = some [⟨[(cZeroI, true)], wH.S0, .at 267⟩,
    ⟨[(cSmallI, true), (cZeroI, false)], wH.S1, .stuck 61⟩,
    ⟨[(cSmallI, false), (cZeroI, false)], wH.S2, .stuck 43⟩] := wH

/-- Before a division. -/
theorem wH_ok : (wH.S1.reg .rax = some (.un .trunc .W32 (.load 2 16 8)) ∧ wH.S1.reg .rdi = some (.load 2 8 8) ∧
      wH.S1.reg .rdx = some (.lit 0)) ∧
    wH.S2.reg .rax = some (.load 2 16 8) ∧ wH.S2.reg .rdi = some (.load 2 8 8) ∧ wH.S2.reg .rdx = some (.lit 0) := by
  decide +kernel

theorem w64_run : run code jtI [66, 99, 261, 264] 44 (afterDiv 0 1 wH.S2) = some
    [⟨[(.not cInI, true)], w64.S0, .at 66⟩, ⟨[(cDeadI, true), (cFirstI, true), (.not cInI, false)], w64.S1, .at 264⟩,
      ⟨[(cDeadI, false), (cFirstI, true), (.not cInI, false)], w64.S2, .call regL 229⟩,
      ⟨[(cBusyI, true), (cFirstI, false), (.not cInI, false)], w64.S3, .at 261⟩,
      ⟨[(cBusyI, false), (cFirstI, false), (.not cInI, false)], w64.S3, .at 99⟩] := w64

theorem w32_run : run code jtI [66, 99, 261, 264] 62 (afterDiv 0 1 wH.S1) = some
    [⟨[(cDeadI, true), (cFirstI, true), (cInI, true)], w32.S0, .at 264⟩,
      ⟨[(cDeadI, false), (cFirstI, true), (cInI, true)], w32.S1, .call regL 229⟩,
      ⟨[(cBusyI, true), (cFirstI, false), (cInI, true)], w32.S2, .at 261⟩,
      ⟨[(cBusyI, false), (cFirstI, false), (cInI, true)], w32.S2, .at 99⟩,
      ⟨[(cInI, false)], w32.S3, .at 66⟩] := w32

/-- At the borrow, and at the call of `register`. -/
theorem w64_ok : (slotsOk 168 0 taskWs w64.S3 = true ∧ regsOk ((.rsp, .ptr 0 8) :: taskRs) w64.S3 = true) ∧
    slotsOk 168 0 taskWs w64.S2 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, .load 0 8 8) :: taskRs) w64.S2 = true := by
  decide +kernel

theorem w32_ok : (slotsOk 168 0 taskWs w32.S2 = true ∧ regsOk ((.rsp, .ptr 0 8) :: taskRs) w32.S2 = true) ∧
    slotsOk 168 0 taskWs w32.S1 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, .load 0 8 8) :: taskRs) w32.S1 = true := by
  decide +kernel

theorem wA_ok : regsOk [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14),
      (.r15, .reg .r15), (.rbp, .reg .rbp)] wA.S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1] wA.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(32, 33)] wA.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 32 1 (.lit 0) wA.S0.mem = true := by
  decide +kernel

theorem wB_run : run code jtI [122, 152, 157] 99 sB = some [⟨[(cEnoughV, true)], wB.S0, .at 157⟩,
    ⟨[(cNoneV, true), (cEnoughV, false)], wB.S1, .at 152⟩,
    ⟨[(cRoomV, true), (cNoneV, false), (cEnoughV, false)], wB.S2,
      .call ProverX64V3Clmul.Ntt.GatheredRun.reserveSym 240⟩,
    ⟨[(cRoomV, false), (cNoneV, false), (cEnoughV, false)], wB.S3, .at 122⟩] := wB

theorem wB_ok : (takenOk [(48, .reg .r12)] wB.S0 = true ∧
      regsOk ((.rsp, .ptr 0 8) :: (.r12, len8V) :: (.rsi, needV) :: keepRs) wB.S0 = true) ∧
    (takenOk [(48, .reg .r12), (16, addV)] wB.S2 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, .load 0 32 8) :: (.rsi, lenV) :: (.rdx, addV) :: (.rcx, .lit 64) ::
        (.r8, .lit 64) :: (.rbx, lenV) :: (.r12, linesV) :: keepRs) wB.S2 = true) ∧
    takenOk [(48, .reg .r12)] wB.S3 = true ∧
      regsOk ((.rsp, .ptr 0 8) :: (.rcx, lenV) :: (.rdx, addV) :: (.rbx, lenV) :: (.r12, linesV) :: keepRs) wB.S3 =
        true := by
  decide +kernel

theorem wC_ok : wC.S0.mem = [] ∧ regsOk ((.rsp, .ptr 0 8) :: (.rcx, .load 1 24 8) :: (.rdx, .load 0 16 8) ::
    (.rbx, .reg .rbx) :: (.r12, .reg .r12) :: keepRs) wC.S0 = true := by
  decide +kernel

theorem wD_ok : (wD.S0.mem = [] ∧ regsOk ((.rsp, .ptr 0 8) :: (.rdi, newV) :: (.rcx, .reg .rcx) :: keepRs) wD.S0 =
      true) ∧
    slotsOk 168 0 [(16, .load 1 16 8)] wD.S1 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, newV) :: (.rsi, .lit 0) :: (.rdx, zeroV) :: (.rbx, .reg .rdx) ::
        (.r12, .reg .rcx) :: keepRs) wD.S1 = true := by
  decide +kernel

theorem wZ_ok : wZ.S0.mem = [] ∧ regsOk ((.rsp, .ptr 0 8) :: (.rdi, lastV) ::
    (.rcx, .bin .sub .W64 endV (.lit 1)) :: keepRs) wZ.S0 = true := by
  decide +kernel

theorem wF_ok : regsOk ((.rsp, .ptr 0 8) :: (.r12, .bin .shl .W64 incV (.lit 3)) :: (.rsi, .load 0 24 8) :: keepRs)
      wF.S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1, 2] wF.S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(24, 32)] wF.S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 24 8 incV wF.S0.mem = true := by
  decide +kernel

theorem wG_run : run code jtI [253] 157 sG = some [⟨[(cShortV, true)], wG.S0, .at 253⟩,
    ⟨[(cShortV, false)], wG.S1, .call layL 180⟩] := wG

/-- At the call of `run_layers`: its five arguments on the stack, and the zero for no live rows. -/
theorem wG_ok : slotsOk 216 0 [(8, .load 4 0 8), (16, .load 3 0 8), (24, .load 2 0 8), (32, .reg .r14), (40, .lit 0)]
      wG.S1 = true ∧
    regsOk ((.rsp, .ptr 0 0) :: (.rdi, .load 0 112 8) :: (.rsi, .load 5 16 8) :: (.rdx, .reg .rsi) ::
      (.rcx, .reg .r13) :: (.r8, .reg .rbp) :: (.r9, .load 1 0 8) :: (.rbx, .load 5 16 8) :: keepRs) wG.S1 = true := by
  decide +kernel

theorem wI_run : run code jtI [22] 180 sI = some [⟨[(cNullV, true)], wI.S0, .at 22⟩,
    ⟨[(cNullV, false)], wI.S1, .callAt (.load 3 0 8) 192⟩] := wI

/-- At the sink's call. -/
theorem wI_ok : slotsOk 216 48 [] wI.S1 = true ∧
    regsOk ((.rsp, .ptr 0 48) :: (.rdi, .load 1 0 8) :: (.rsi, .bin .shl .W64 (.reg .r14)
      (.un (.zext .W8) .W32 (.load 2 0 1))) :: (.rdx, .reg .rbx) :: (.rcx, .load 0 72 8) :: (.rbx, .reg .rbx) ::
      keepRs) wI.S1 = true := by
  decide +kernel

/-- The writes at both ends are in the cell. -/
theorem wN_in : ProverX64V3Clmul.Trace.writesIn [1] wN.S0 = true ∧
    ProverX64V3Clmul.Trace.writesIn [1] wN.S1 = true := by
  decide +kernel

theorem wN_run : run code jtI [29] 192 sN = some [⟨[(cLastV, true)], wN.S0, .ret (.load 0 160 8)⟩,
    ⟨[(cLastV, false)], wN.S1, .at 29⟩] := wN

/-- The borrow is given back. At the return the registers are the caller's. -/
theorem wN_ok : (wN.S0.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧
      regsOk [(.rsp, .ptr 0 168), (.rbx, .load 0 112 8), (.r12, .load 0 120 8), (.r13, .load 0 128 8),
        (.r14, .load 0 136 8), (.r15, .load 0 144 8), (.rbp, .load 0 152 8)] wN.S0 = true) ∧
    wN.S1.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧
      regsOk [(.rsp, .ptr 0 8), (.r15, .bin .add .W64 (.reg .r15) (.lit 1))] wN.S1 = true := by
  decide +kernel

end

#guard_axioms wH_run
#guard_axioms w64_run
#guard_axioms w32_run
#guard_axioms wB_run
#guard_axioms wG_run
#guard_axioms wI_run
#guard_axioms wN_run

end ProverX64V3Clmul.Ntt.Deep
