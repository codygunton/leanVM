module

public import ProverX64V3Clmul.Ntt.Deep.IpGrow
public meta import ProverX64V3Clmul.Ntt.Deep.IpWalks
public import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsBuiltRowsClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsBuiltRowsClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsBuiltRowsClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsBuiltRowsClosure02
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the walks

`rows` finishes the opened rows in two ways, and each way has its own copy of `built_rows`' closure. The two codes
differ in the source of a sub-block, in some slots of the frame and in some registers. So one proof serves both: an
`Arm` names the copy, and `Arm.n` picks a directive or a slot.

- `.stage`: the source is a part of the words that a stage kept, read with a wrapping index.
- `.built`: the source is a part of the rows that the first pass of `rows` built, one part for each task.

Region `0` is the frame, 168 bytes from a callee's return address to the entry's RSP. From the source on to the first
division after `run_layers` it starts 48 bytes lower, for the callee's arguments. The cell is the worker's `SCRATCH`.

| walk | from | to |
| --- | --- | --- |
| `wE` | the entry | the call of `__tls_get_addr` |
| `wT` | its return | the head (30) |
| `wH`, `wQ`, `wP` | the head, and its two divisions | the borrow, or the call of `register` |
| `wA` | the return of `register` | the borrow |
| `wB` | the borrow | the source, the resize, or the call of `do_reserve_and_handle` |
| `wC`, `wD`, `wZ`, `wF` | the resize | the source |
| `wG` | the source | the call of `run_layers`, or for `.stage` a division, then `wN`, `wO` |
| `wI`, `wU`, `wV` | the return of `run_layers`, and its two divisions | the loop of copies, or its end |
| `wK`, `wL` | a turn of the loop, and `memcpy`'s return | the next turn, or the end |
| `wM` | the end of a task | the head, or the caller |
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk reserveSym)
open ProverX64V3Clmul.Ntt.Deep (slotsOk takenOk cellV cell8V cZeroI cSmallI cntI lenV needV len8V linesV addV cEnoughV
  cNoneV cRoomV regL layL)

set_option Elab.async false

@[expose] public section

/-- The two copies of the closure. -/
inductive Arm
  | stage
  | built

/-- A number of each copy. -/
def Arm.n {α : Type} (v : Arm) (a b : α) : α :=
  match v with
  | .stage => a
  | .built => b

def Arm.code : Arm → List Directive
  | .stage => ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code
  | .built => ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code

/-- The jumps of the two copies, each with its target. -/
def jtR : List (Nat × Nat) :=
  [(10, 271), (20, 30), (29, 271), (34, 322), (40, 50), (47, 58), (48, 317), (57, 317), (61, 317), (66, 325), (87,
    251), (89, 304), (97, 149), (106, 144), (112, 261), (120, 134), (142, 146), (151, 295), (156, 330), (167, 176),
    (173, 183), (174, 299), (182, 299), (206, 307), (211, 217), (215, 221), (227, 22), (237, 285), (239, 280),
    (249, 231), (250, 22), (253, 314), (259, 90), (260, 304), (270, 113)]
def jtB : List (Nat × Nat) :=
  [(10, 250), (20, 30), (29, 250), (34, 310), (40, 50), (47, 58), (48, 305), (57, 305), (61, 305), (66, 313), (86,
    230), (88, 286), (97, 148), (105, 143), (111, 240), (119, 133), (141, 145), (150, 276), (160, 289), (162, 281),
    (186, 294), (191, 196), (195, 200), (206, 22), (216, 264), (218, 259), (228, 210), (229, 22), (232, 302), (238,
    89), (239, 286), (249, 112)]

def Arm.jt : Arm → List (Nat × Nat)
  | .stage => jtR
  | .built => jtB

/-! ## The states at the walks' starts -/

/-- The offset of part `RBX`, in parts, and its address. -/
def offI : Sym := .bin .mul .W64 (.load 2 8 8) (.reg .rbx)
def partI : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .add .W64 offI (.bin .mul .W64 offI (.lit 2))) (.lit 4))

/-- The address of entry `R13` of the list of live rows. -/
def liveI : Sym := .bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- The head's regions: the environment's two words, the view of the parts, the word with the captures' address, the
captures, the part, its run, the log of a sub-block, the lanes, and the cell. -/
def headA : List (Sym × Nat × Int) :=
  [(partI, 5, 0), (.load 5 16 8, 6, 0), (.load 4 0 8, 7, 0), (.load 4 8 8, 8, 0), (.load 1 8 8, 2, 0),
    (.load 1 0 8, 3, 0), (.load 3 0 8, 4, 0)]

/-- The regions from the source on: `build`'s captures, the source's captures, its words, the words of a sub-block, the
table's dimension, `deep_start`, the lanes, and the cell. -/
def srcA : List (Sym × Nat × Int) :=
  [(.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0), (.load 1 16 8, 5, 0), (.load 1 32 8, 6, 0),
    (.load 1 24 8, 7, 0)]

def sE : SState := initRo [1] [168, 8] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]
def sT : SState := initRo [] [168] [(.rsp, .ptr 0 8)]
def sH : SState := initRo [1, 2, 3, 4, 5, 6, 7, 8, 9] [168, 16, 24, 8, 24, 48, 8, 1, 8, 40]
  [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.r15, .ptr 9 0)] [] [] headA
def sA : SState := initRo [] [168, 40] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def sB : SState :=
  initRo [] [168, 40] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [] [(.load 0 16 8, 1, 0), (.load 0 32 8, 1, 8)]
def sC : SState := initRo [0, 1] [168, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]
def sD : SState := initRo [1, 2] [168, 40, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memset", 2)] [] [(.load 0 16 8, 1, 0)]
def sZ : SState := initRo [0] [168] [(.rsp, .ptr 0 8)]
def sF : SState := initRo [0] [168, 40, 64] [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)] [] [alignFactAt 2 0 32]
  [(.load 0 16 8, 1, 0)]
def sG : SState := initRo [1, 2, 3, 4, 5, 6, 7, 8] [216, 40, 16, 24, 8, 8, 8, 8, 40]
  [(.rsp, .ptr 0 56), (.r12, .ptr 1 0), (.r15, .ptr 8 0)] [] [] srcA
def sI : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 144 8, 1, 0)]
def sK : SState := initRo [1, 2] [168, 8, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)] [] [(liveI, 2, 0)]
def sL : SState := initRo [0] [168] [(.rsp, .ptr 0 8)]
def sM : SState := initRo [] [168, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]

sym_walk rE := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [271] 0 sE

sym_walk bE := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [250] 0 sE

sym_walk rT := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [30] 15 sT

sym_walk bT := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [30] 15 sT

sym_walk rH := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [322] 30 sH

sym_walk bH := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [310] 30 sH

sym_walk rQ := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [90, 304, 314, 317, 325]
  44 (afterDiv 0 1 rH.S2)

sym_walk bQ := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [89, 286, 302, 305, 313]
  44 (afterDiv 0 1 bH.S2)

sym_walk rP := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [90, 304, 314, 317, 325]
  54 (afterDiv 0 1 rH.S1)

sym_walk bP := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [89, 286, 302, 305, 313]
  54 (afterDiv 0 1 bH.S1)

sym_walk rA := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [90, 304] 257 sA

sym_walk bA := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [89, 286] 236 sA

sym_walk rB := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [113, 144, 149] 90 sB

sym_walk bB := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [112, 143, 148] 89 sB

sym_walk rC := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [113] 268 sC

sym_walk bC := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [112] 247 sC

sym_walk rD := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [134] 113 sD

sym_walk bD := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [133] 112 sD

sym_walk rZ := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [134] 128 sZ

sym_walk bZ := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [133] 127 sZ

sym_walk rF := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [149] 134 sF

sym_walk bF := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [148] 133 sF

sym_walk rG := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [295, 299, 330] 149 sG

sym_walk bG := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [276, 281, 289] 148 sG

sym_walk rN := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [299] 170 (afterDiv 0 1 rG.S2)

sym_walk rO := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [299] 179 (afterDiv 0 1 rG.S2)

sym_walk rI := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [307] 202 sI

sym_walk bI := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [294] 182 sI

sym_walk rU := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [22, 231] 214 (afterDiv 0 1 rI.S1)

sym_walk bU := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [22, 210] 194 (afterDiv 0 1 bI.S1)

sym_walk rV := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [22, 231] 220 (afterDiv 0 1 rI.S1)

sym_walk bV := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [22, 210] 199 (afterDiv 0 1 bI.S1)

sym_walk rK := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [280, 285] 231 sK

sym_walk bK := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [259, 264] 210 sK

sym_walk rL := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [22, 231] 246 sL

sym_walk bL := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [22, 210] 225 sL

sym_walk rM := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure0.code jtR [30] 22 sM

sym_walk bM := run ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code jtB [30] 22 sM

/-! ## The values -/

/-- The task is one of the parts. The part is the first past the end. The part has no run. -/
def cInI : SBool := .cmp .ult .W64 (.reg .rbx) cntI
def cEndI : SBool := .cmp .eq .W64 (.load 2 16 8) offI
def cNoRunI : SBool := .cmp .eq .W64 (.load 5 24 8) (.lit 0)

/-- The cell's state byte, and its tests. -/
def stateI : Sym := .un (.zext .W8) .W32 (.load 9 32 1)
def cFirstI : SBool := .not (.cmp .eq .W32 (.bin .and .W32 stateI stateI) (.lit 0))
def cDeadI : SBool := .not (.cmp .eq .W32 stateI (.lit 1))
def cBusyI : SBool := .not (.cmp .eq .W64 (.load 9 0 8) (.lit 0))

/-- The log of a sub-block, its words, and its number. -/
def logI : Sym := .un (.zext .W8) .W32 (.load 7 0 1)
def wordsI : Sym := .bin .shl .W64 (.load 8 0 8) logI
def blockI : Sym := .bin .shr .W64 (.load 6 0 8) logI

/-- The task's words of the frame, and its registers, at the borrow. -/
def taskWs (v : Arm) : List (Nat × Sym) :=
  [(88, .load 5 8 8), (v.n 40 48, .load 5 40 8), (56, .load 5 32 8), (24, wordsI), (96, .load 4 8 8)] ++
    v.n [(104, blockI)] []
def taskRs (v : Arm) : List (Reg64 × Sym) :=
  (.rbx, .reg .rbx) :: (.r12, .load 4 16 8) :: (.r14, .load 5 0 8) :: (.r15, .ptr 9 0) :: v.n [] [(.rbp, blockI)]

/-- The words that the borrow leaves in the frame. -/
def takeWs (v : Arm) : List (Nat × Sym) := v.n [(80, .reg .rbx)] [(40, .reg .rbx), (80, .reg .rbp)]

/-- The registers that hold the task from the borrow on. The register of the sub-block's words at the source. -/
def keepRs : List (Reg64 × Sym) := [(.r12, .reg .r12), (.r14, .reg .r14)]
def Arm.wr (v : Arm) : Reg64 := v.n .rsi .rax

/-- The first new line, `memset`'s length, and after it the last line and its index. -/
def newI : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .r15) (.lit 6))
def zeroI : Sym := .bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .r13)) (.reg .rbp)) (.lit 6)
def lastI : Sym := .bin .add .W64 (.lit 18446744073709551552)
  (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r15) (.reg .rbx)) (.lit 6)) (.reg .r13))
def lastN : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .rbx) (.reg .r15)) (.lit 1)
def incI : Sym := .bin .add .W64 (.reg .r15) (.lit 1)
def cFewI : SBool := .cmp .ult .W64 (.reg .rbx) (.lit 2)

/-- The scratch is shorter than the sub-block. -/
def cShortI (v : Arm) : SBool :=
  .and (.not (.cmp .ult .W64 (.reg v.wr) (.reg .rbp))) (.not (.cmp .eq .W64 (.reg v.wr) (.reg .rbp)))

/-- The words of the source before the sub-block `RBP`, for `.stage` before the wrap; the tests on the source. -/
def atI (v : Arm) : Sym := .bin .mul .W64 (.load 4 0 8) (.load 0 (v.n 152 88) 8)
def cEmptyI : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 16 8) (.load 3 16 8)) (.lit 0)
def cNarrowI : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (atI .stage) (.load 3 16 8)) (.lit 32)) (.lit 0)
def restI (a : Sym) : Sym := .bin .sub .W64 (.load 3 16 8) a
def cPastI (a : Sym) : SBool :=
  .and (.not (.cmp .ult .W64 (.load 4 0 8) (restI a))) (.not (.cmp .eq .W64 (.load 4 0 8) (restI a)))
def cFitI (a : Sym) : SBool := .or (.cmp .ult .W64 (.load 4 0 8) (restI a)) (.cmp .eq .W64 (.load 4 0 8) (restI a))

/-- `run_layers`' arguments, for the source's words from `a` on. -/
def layRs (a : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .load 1 8 8), (.rsi, .load 8 16 8), (.rdx, .load 0 72 8),
    (.rcx, .bin .add .W64 (.load 3 8 8) (.bin .shl .W64 a (.lit 3))), (.r8, .load 4 0 8), (.r9, .load 5 0 8),
    (.r14, .reg .r14)]
def layWs (v : Arm) : List (Nat × Sym) :=
  [(8, .load 7 0 8), (16, .load 6 0 8), (24, .load 6 0 8), (32, .load 0 (v.n 152 128) 8), (40, .load 0 104 8),
    (48, .load 0 (v.n 88 96) 8), (v.n 96 152, .load 8 16 8)]

/-- The rows to copy: the fewer of the live rows and of the part's rows `a`. -/
def rowsI (v : Arm) (a : Sym) : Sym :=
  .ite (.cmp .ult .W64 (.load 0 (v.n 88 96) 8) a) (.load 0 (v.n 88 96) 8) a
def cNoRowI (v : Arm) (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 (rowsI v a) (rowsI v a)) (.lit 0)
def cNoLaneI : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)
def cSmallN : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 0 136 8) (.load 1 0 8)) (.lit 32)) (.lit 0)

/-- A live row's first word in the scratch, and the tests on it. -/
def rowI : Sym := .bin .mul .W64 (.load 2 0 8) (.reg .r15)
def cRowLowI : SBool := .cmp .ult .W64 (.reg .rsi) rowI
def cRowPastI : SBool :=
  .and (.not (.cmp .ult .W64 (.reg .r15) (.bin .sub .W64 (.reg .rsi) rowI)))
    (.not (.cmp .eq .W64 (.reg .r15) (.bin .sub .W64 (.reg .rsi) rowI)))
def cMoreI : SBool := .cmp .ult .W64 (.reg .r13) (.reg .rbx)

/-- The next task. The claim's last task is done. -/
def nextI (v : Arm) : Sym := .bin .add .W64 (.load 0 (v.n 80 40) 8) (.lit 1)
def cLastI (v : Arm) : SBool := .cmp .eq .W64 (nextI v) (.load 0 72 8)

end

public section

/-! ## The leaves -/

/-- The prologue's words. -/
theorem wE_ok (v : Arm) : ∃ S0 S1, run v.code v.jt (v.n [271] [250]) 0 sE = some
      [⟨[(.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx)), true)], S0, .at (v.n 271 250)⟩,
        ⟨[(.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx)), false)], S1, .call "__tls_get_addr@PLT" 15⟩] ∧
    slotsOk 168 0 [(72, .reg .rdx), (112, .reg .rbx), (120, .reg .r12), (128, .reg .r13), (136, .reg .r14),
      (144, .reg .r15), (152, .reg .rbp)] S1 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .label scratchTlsIndexLabel), (.rbx, .reg .rsi), (.r13, .load 1 0 8)] S1 =
      true := by
  cases v
  · exact ⟨rE.S0, rE.S1, rE, by decide +kernel⟩
  · exact ⟨bE.S0, bE.S1, bE, by decide +kernel⟩

theorem wT_ok (v : Arm) : ∃ S0, run v.code v.jt [30] 15 sT = some [⟨[], S0, .at 30⟩] ∧
    slotsOk 168 0 [(16, cellV), (32, cell8V), (64, .reg .r13)] S0 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, cellV), (.rbx, .reg .rbx), (.r13, .reg .r13)] S0 = true := by
  cases v
  · exact ⟨rT.S0, rT, by decide +kernel⟩
  · exact ⟨bT.S0, bT, by decide +kernel⟩

/-- The divisions of the head, and of the rows after `run_layers`. -/
theorem code_43 (v : Arm) : v.code[43]? = some (divDir .W64 .r8) := by cases v <;> decide +kernel
theorem code_53 (v : Arm) : v.code[53]? = some (divDir .W32 .r8) := by cases v <;> decide +kernel
theorem code_213 (v : Arm) : v.code[v.n 213 193]? = some (divDir .W64 .r15) := by cases v <;> decide +kernel
theorem code_219 (v : Arm) : v.code[v.n 219 198]? = some (divDir .W32 .r15) := by cases v <;> decide +kernel
/-- The divisions of the wrap. -/
theorem code_169 : Arm.stage.code[169]? = some (divDir .W64 .rbp) := by decide +kernel
theorem code_178 : Arm.stage.code[178]? = some (divDir .W32 .rbp) := by decide +kernel

/-- **From the head to the borrow or to `register`**, through one of the two divisions. -/
theorem wH_ok (v : Arm) : ∃ S0 S1 S2, run v.code v.jt (v.n [322] [310]) 30 sH = some
      [⟨[(cZeroI, true)], S0, .at (v.n 322 310)⟩, ⟨[(cSmallI, true), (cZeroI, false)], S1, .stuck 53⟩,
        ⟨[(cSmallI, false), (cZeroI, false)], S2, .stuck 43⟩] ∧
    (S1.reg .rax = some (.un .trunc .W32 (.load 2 16 8)) ∧ S1.reg .r8 = some (.load 2 8 8) ∧
      S1.reg .rdx = some (.lit 0)) ∧
    (S2.reg .rax = some (.load 2 16 8) ∧ S2.reg .r8 = some (.load 2 8 8) ∧ S2.reg .rdx = some (.lit 0)) ∧
    (∃ L0 L1 L2 L3 L4 L5, run v.code v.jt (v.n [90, 304, 314, 317, 325] [89, 286, 302, 305, 313]) 44
        (afterDiv 0 1 S2) = some
        [⟨[(cEndI, true), (cInI, true)], L0, .at (v.n 317 305)⟩,
          ⟨[(cNoRunI, true), (cEndI, false), (cInI, true)], L1, .at (v.n 325 313)⟩,
          ⟨[(cDeadI, true), (cFirstI, true), (cNoRunI, false), (cEndI, false), (cInI, true)], L2, .at (v.n 314 302)⟩,
          ⟨[(cDeadI, false), (cFirstI, true), (cNoRunI, false), (cEndI, false), (cInI, true)], L3,
            .call regL (v.n 257 236)⟩,
          ⟨[(cBusyI, true), (cFirstI, false), (cNoRunI, false), (cEndI, false), (cInI, true)], L4,
            .at (v.n 304 286)⟩,
          ⟨[(cBusyI, false), (cFirstI, false), (cNoRunI, false), (cEndI, false), (cInI, true)], L4, .at (v.n 90 89)⟩,
          ⟨[(cInI, false)], L5, .at (v.n 317 305)⟩] ∧
      (slotsOk 168 0 (taskWs v) L4 = true ∧ regsOk ((.rsp, .ptr 0 8) :: taskRs v) L4 = true) ∧
      slotsOk 168 0 (taskWs v) L3 = true ∧
        regsOk ((.rsp, .ptr 0 0) :: (.rdi, .ptr 9 0) :: taskRs v) L3 = true) ∧
    ∃ L0 L1 L2 L3 L4 L5, run v.code v.jt (v.n [90, 304, 314, 317, 325] [89, 286, 302, 305, 313]) 54
        (afterDiv 0 1 S1) = some
        [⟨[(.not cInI, true)], L0, .at (v.n 317 305)⟩, ⟨[(cEndI, true), (.not cInI, false)], L1, .at (v.n 317 305)⟩,
          ⟨[(cNoRunI, true), (cEndI, false), (.not cInI, false)], L2, .at (v.n 325 313)⟩,
          ⟨[(cDeadI, true), (cFirstI, true), (cNoRunI, false), (cEndI, false), (.not cInI, false)], L3,
            .at (v.n 314 302)⟩,
          ⟨[(cDeadI, false), (cFirstI, true), (cNoRunI, false), (cEndI, false), (.not cInI, false)], L4,
            .call regL (v.n 257 236)⟩,
          ⟨[(cBusyI, true), (cFirstI, false), (cNoRunI, false), (cEndI, false), (.not cInI, false)], L5,
            .at (v.n 304 286)⟩,
          ⟨[(cBusyI, false), (cFirstI, false), (cNoRunI, false), (cEndI, false), (.not cInI, false)], L5,
            .at (v.n 90 89)⟩] ∧
      (slotsOk 168 0 (taskWs v) L5 = true ∧ regsOk ((.rsp, .ptr 0 8) :: taskRs v) L5 = true) ∧
      slotsOk 168 0 (taskWs v) L4 = true ∧
        regsOk ((.rsp, .ptr 0 0) :: (.rdi, .ptr 9 0) :: taskRs v) L4 = true := by
  cases v
  · exact ⟨rH.S0, rH.S1, rH.S2, rH, by decide +kernel, by decide +kernel,
      ⟨_, _, _, _, _, _, rQ, by decide +kernel⟩, _, _, _, _, _, _, rP, by decide +kernel⟩
  · exact ⟨bH.S0, bH.S1, bH.S2, bH, by decide +kernel, by decide +kernel,
      ⟨_, _, _, _, _, _, bQ, by decide +kernel⟩, _, _, _, _, _, _, bP, by decide +kernel⟩

theorem wA_ok (v : Arm) : ∃ S0, run v.code v.jt (v.n [90, 304] [89, 286]) (v.n 257 236) sA = some
      [⟨[(.cmp .eq .W64 (.load 1 0 8) (.lit 0), true)], S0, .at (v.n 90 89)⟩,
        ⟨[(.cmp .eq .W64 (.load 1 0 8) (.lit 0), false)], S0, .at (v.n 304 286)⟩] ∧
    regsOk [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r14, .reg .r14),
      (.rbp, .reg .rbp)] S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1] S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(32, 33)] S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 32 1 (.lit 0) S0.mem = true := by
  cases v
  · exact ⟨rA.S0, rA, by decide +kernel⟩
  · exact ⟨bA.S0, bA, by decide +kernel⟩

theorem wB_ok (v : Arm) : ∃ S0 S1 S2 S3, run v.code v.jt (v.n [113, 144, 149] [112, 143, 148]) (v.n 90 89) sB = some
      [⟨[(cEnoughV, true)], S0, .at (v.n 149 148)⟩, ⟨[(cNoneV, true), (cEnoughV, false)], S1, .at (v.n 144 143)⟩,
        ⟨[(cRoomV, true), (cNoneV, false), (cEnoughV, false)], S2, .call reserveSym (v.n 268 247)⟩,
        ⟨[(cRoomV, false), (cNoneV, false), (cEnoughV, false)], S3, .at (v.n 113 112)⟩] ∧
    (takenOk (takeWs v) S0 = true ∧
      regsOk ((.rsp, .ptr 0 8) :: (v.wr, needV) :: (.rbp, len8V) :: (.r15, .ptr 1 0) :: keepRs) S0 = true) ∧
    (takenOk (takeWs v) S2 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, .load 0 32 8) :: (.rsi, lenV) :: (.rdx, addV) :: (.rcx, .lit 64) ::
        (.r8, .lit 64) :: (.rbx, addV) :: (.rbp, linesV) :: (.r13, lenV) :: keepRs) S2 = true) ∧
    takenOk (takeWs v) S3 = true ∧
      regsOk ((.rsp, .ptr 0 8) :: (.rbx, addV) :: (.rbp, linesV) :: (.r13, lenV) :: (.r15, lenV) :: keepRs) S3 =
        true := by
  cases v
  · exact ⟨rB.S0, rB.S1, rB.S2, rB.S3, rB, by decide +kernel⟩
  · exact ⟨bB.S0, bB.S1, bB.S2, bB.S3, bB, by decide +kernel⟩

theorem wC_ok (v : Arm) : ∃ S0, run v.code v.jt (v.n [113] [112]) (v.n 268 247) sC = some
      [⟨[], S0, .at (v.n 113 112)⟩] ∧ S0.mem = [] ∧
    regsOk ((.rsp, .ptr 0 8) :: (.r15, lenV) :: (.rbx, .reg .rbx) :: (.rbp, .reg .rbp) :: (.r13, .reg .r13) ::
      keepRs) S0 = true := by
  cases v
  · exact ⟨rC.S0, rC, by decide +kernel⟩
  · exact ⟨bC.S0, bC, by decide +kernel⟩

theorem wD_ok (v : Arm) : ∃ S0 S1, run v.code v.jt (v.n [134] [133]) (v.n 113 112) sD = some
      [⟨[(cFewI, true)], S0, .at (v.n 134 133)⟩, ⟨[(cFewI, false)], S1, .callAt (.load 2 0 8) (v.n 128 127)⟩] ∧
    (S0.mem = [] ∧ regsOk ((.rsp, .ptr 0 8) :: (.rdi, newI) :: (.r15, .reg .r15) :: keepRs) S0 = true) ∧
    slotsOk 168 0 [] S1 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, newI) :: (.rsi, .lit 0) :: (.rdx, zeroI) :: (.rbx, .reg .rbx) ::
        (.r15, .reg .r15) :: (.r13, .load 1 16 8) :: keepRs) S1 = true := by
  cases v
  · exact ⟨rD.S0, rD.S1, rD, by decide +kernel⟩
  · exact ⟨bD.S0, bD.S1, bD, by decide +kernel⟩

theorem wZ_ok (v : Arm) : ∃ S0, run v.code v.jt (v.n [134] [133]) (v.n 128 127) sZ = some
      [⟨[], S0, .at (v.n 134 133)⟩] ∧ S0.mem = [] ∧
    regsOk ((.rsp, .ptr 0 8) :: (.rdi, lastI) :: (.r15, lastN) :: keepRs) S0 = true := by
  cases v
  · exact ⟨rZ.S0, rZ, by decide +kernel⟩
  · exact ⟨bZ.S0, bZ, by decide +kernel⟩

theorem wF_ok (v : Arm) : ∃ S0, run v.code v.jt (v.n [149] [148]) (v.n 134 133) sF = some
      [⟨[], S0, .at (v.n 149 148)⟩] ∧
    regsOk ((.rsp, .ptr 0 8) :: (v.wr, needV) :: (.rbp, .bin .shl .W64 incI (.lit 3)) :: (.r15, .load 0 16 8) ::
      keepRs) S0 = true ∧ ProverX64V3Clmul.Trace.writesIn [1, 2] S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(24, 32)] S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 24 8 incI S0.mem = true := by
  cases v
  · exact ⟨rF.S0, rF, by decide +kernel⟩
  · exact ⟨bF.S0, bF, by decide +kernel⟩

/-- **`.stage`: from the source to `run_layers`**, through one of the two divisions of the wrap. -/
theorem wG_stage : ∃ S0 S1 S2, run Arm.stage.code Arm.stage.jt [295, 299, 330] 149 sG = some
      [⟨[(cShortI .stage, true)], S0, .at 295⟩, ⟨[(cEmptyI, true), (cShortI .stage, false)], S1, .at 330⟩,
        ⟨[(cNarrowI, true), (cEmptyI, false), (cShortI .stage, false)], S2, .stuck 178⟩,
        ⟨[(cNarrowI, false), (cEmptyI, false), (cShortI .stage, false)], S2, .stuck 169⟩] ∧
    (S2.reg .rax = some (atI .stage) ∧ S2.reg .rbp = some (.load 3 16 8) ∧ S2.reg .rdx = some (.lit 0)) ∧
    (∃ L0 L1, run Arm.stage.code Arm.stage.jt [299] 170 (afterDiv 0 1 S2) = some
        [⟨[(cFitI (.var 1), true)], L0, .call layL 202⟩, ⟨[(cFitI (.var 1), false)], L1, .at 299⟩] ∧
      slotsOk 216 0 (layWs .stage) L0 = true ∧ regsOk (layRs (.var 1)) L0 = true) ∧
    ∃ L0 L1, run Arm.stage.code Arm.stage.jt [299] 179 (afterDiv 0 1 S2) = some
        [⟨[(cPastI (.un .trunc .W32 (.var 1)), true)], L0, .at 299⟩,
          ⟨[(cPastI (.un .trunc .W32 (.var 1)), false)], L1, .call layL 202⟩] ∧
      slotsOk 216 0 (layWs .stage) L1 = true ∧ regsOk (layRs (.un .trunc .W32 (.var 1))) L1 = true :=
  ⟨rG.S0, rG.S1, rG.S2, rG, by decide +kernel, ⟨_, _, rN, by decide +kernel⟩, _, _, rO, by decide +kernel⟩

/-- **`.built`: from the source to `run_layers`.** -/
theorem wG_built : ∃ S0 S1 S2 S3, run Arm.built.code Arm.built.jt [276, 281, 289] 148 sG = some
      [⟨[(cShortI .built, true)], S0, .at 276⟩,
        ⟨[(.cmp .ult .W64 (.load 3 16 8) (atI .built), true), (cShortI .built, false)], S1, .at 289⟩,
        ⟨[(cPastI (atI .built), true), (.cmp .ult .W64 (.load 3 16 8) (atI .built), false), (cShortI .built, false)],
          S2, .at 281⟩,
        ⟨[(cPastI (atI .built), false), (.cmp .ult .W64 (.load 3 16 8) (atI .built), false),
          (cShortI .built, false)], S3, .call layL 182⟩] ∧
    slotsOk 216 0 (layWs .built) S3 = true ∧ regsOk (layRs (atI .built)) S3 = true :=
  ⟨bG.S0, bG.S1, bG.S2, bG.S3, bG, by decide +kernel⟩

/-- **From `run_layers`' return to the loop of copies**, through one of the two divisions. -/
theorem wI_ok (v : Arm) : ∃ S0 S1, run v.code v.jt (v.n [307] [294]) (v.n 202 182) sI = some
      [⟨[(cNoLaneI, true)], S0, .at (v.n 307 294)⟩,
        ⟨[(cSmallN, true), (cNoLaneI, false)], S1, .stuck (v.n 219 198)⟩,
        ⟨[(cSmallN, false), (cNoLaneI, false)], S1, .stuck (v.n 213 193)⟩] ∧
    (S1.reg .rax = some (.load 0 136 8) ∧ S1.reg .r15 = some (.load 1 0 8) ∧ S1.reg .rdx = some (.lit 0)) ∧
    ∀ w : Bool, ∃ L0 L1, run v.code v.jt (v.n [22, 231] [22, 210]) (if w then v.n 214 194 else v.n 220 199)
        (afterDiv 0 1 S1) = some
        [⟨[(cNoRowI v (if w then .var 0 else .un .trunc .W32 (.var 0)), true)], L0, .at 22⟩,
          ⟨[(cNoRowI v (if w then .var 0 else .un .trunc .W32 (.var 0)), false)], L1, .at (v.n 231 210)⟩] ∧
      (L0.mem = [] ∧ regsOk [(.rsp, .ptr 0 56)] L0 = true) ∧ L1.mem = [] ∧
        regsOk [(.rsp, .ptr 0 56), (.rbx, rowsI v (if w then .var 0 else .un .trunc .W32 (.var 0))),
          (.rsi, .load 0 72 8), (.r12, .bin .mul .W64 (.load 1 0 8) (.lit 8)), (.r13, .lit 0), (.r14, .reg .r14),
          (.r15, .load 1 0 8)] L1 = true := by
  cases v
  · refine ⟨rI.S0, rI.S1, rI, by decide +kernel, fun w => ?_⟩
    cases w
    · exact ⟨_, _, rV, by decide +kernel⟩
    · exact ⟨_, _, rU, by decide +kernel⟩
  · refine ⟨bI.S0, bI.S1, bI, by decide +kernel, fun w => ?_⟩
    cases w
    · exact ⟨_, _, bV, by decide +kernel⟩
    · exact ⟨_, _, bU, by decide +kernel⟩

/-- **A turn of the loop**, up to `memcpy`. -/
theorem wK_ok (v : Arm) : ∃ S0 S1 S2, run v.code v.jt (v.n [280, 285] [259, 264]) (v.n 231 210) sK = some
      [⟨[(cRowLowI, true)], S0, .at (v.n 285 264)⟩, ⟨[(cRowPastI, true), (cRowLowI, false)], S1, .at (v.n 280 259)⟩,
        ⟨[(cRowPastI, false), (cRowLowI, false)], S2, .callAt (.load 1 0 8) (v.n 246 225)⟩] ∧
    slotsOk 168 0 [] S2 = true ∧
      regsOk [(.rsp, .ptr 0 0), (.rdi, .reg .r14),
        (.rsi, .bin .add .W64 (.load 0 (v.n 48 104) 8) (.bin .mul .W64 rowI (.lit 8))), (.rdx, .reg .r12),
        (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .bin .add .W64 (.reg .r13) (.lit 1)), (.r14, .reg .r14),
        (.r15, .reg .r15)] S2 = true := by
  cases v
  · exact ⟨rK.S0, rK.S1, rK.S2, rK, by decide +kernel⟩
  · exact ⟨bK.S0, bK.S1, bK.S2, bK, by decide +kernel⟩

theorem wL_ok (v : Arm) : ∃ S0, run v.code v.jt (v.n [22, 231] [22, 210]) (v.n 246 225) sL = some
      [⟨[(cMoreI, true)], S0, .at (v.n 231 210)⟩, ⟨[(cMoreI, false)], S0, .at 22⟩] ∧ S0.mem = [] ∧
    regsOk [(.rsp, .ptr 0 8), (.rsi, .load 0 24 8), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13),
      (.r14, .bin .add .W64 (.reg .r12) (.reg .r14)), (.r15, .reg .r15)] S0 = true := by
  cases v
  · exact ⟨rL.S0, rL, by decide +kernel⟩
  · exact ⟨bL.S0, bL, by decide +kernel⟩

/-- **The end of a task.** The borrow is given back. At the return the registers are the caller's. -/
theorem wM_ok (v : Arm) : ∃ S0 S1, run v.code v.jt [30] 22 sM = some
      [⟨[(cLastI v, true)], S0, .ret (.load 0 160 8)⟩, ⟨[(cLastI v, false)], S1, .at 30⟩] ∧
    (S0.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [1] S0 = true ∧
      regsOk [(.rsp, .ptr 0 168), (.rbx, .load 0 112 8), (.r12, .load 0 120 8), (.r13, .load 0 128 8),
        (.r14, .load 0 136 8), (.r15, .load 0 144 8), (.rbp, .load 0 152 8)] S0 = true) ∧
    S1.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧ ProverX64V3Clmul.Trace.writesIn [1] S1 = true ∧
      regsOk [(.rsp, .ptr 0 8), (.rbx, nextI v), (.r13, .load 0 64 8), (.r15, .load 0 16 8)] S1 = true := by
  cases v
  · exact ⟨rM.S0, rM.S1, rM, by decide +kernel⟩
  · exact ⟨bM.S0, bM.S1, bM, by decide +kernel⟩

end

#guard_axioms wH_ok
#guard_axioms wG_stage
#guard_axioms wK_ok

end ProverX64V3Clmul.Ntt.BuiltRows
