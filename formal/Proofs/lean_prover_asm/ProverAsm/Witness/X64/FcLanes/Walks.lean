module

public import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.LoopWalks
public meta import ProverAsm.Witness.X64.Lanes.LoopWalks
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure12
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure12

/-!
# The walks of `from_committed`'s `lanes` closure

`Witness::from_committed`'s `lanes` closure (`fcLanesLabel`, ingested as
`ProverX64V3Clmul.KeccakGkr.Closure0Closure12`) transposes, for each lane `l < 25` and word `w < 8`,
the 64 rows `state[64·l + z][w]` (RDI the state) in a 640-byte frame below RSP aligned to 32 bytes,
as `run`'s closure does (`ProverAsm.Witness.X64.Lanes`), but its `commit` does nothing: the result
stays in the frame. The frame pointers RCX, RDX, RSI and R8 (`ptrRegs`) are set once; R9 is the next
lane, R10 the lane's rows' offset `4096·l`, R11 the word.

The walks, cut at the word loop's head (`wordAt`), the heads of the swap loops for `j = 4, 2, 1`
(`s4At`, `s2At`, `s1At`) and the word loop's latch (`nextAt`):
- `wP`, from the entry (template `pT`): the pushes, the frame and the frame pointers, through the
  lane loop's head to the word loop's head for lane `0`;
- `wW`, from the word loop's head (`wS`, the rows region 5 at the address the code forms): the
  gather and the swap loop for `j = 8`, unrolled;
- `wS4`, `wS2`, `wS1`: the swap loops for `j = 4, 2, 1`, unrolled, as stages of
  `ProverAsm.Witness.X64.Transpose` over the setting `fcT` (template `sS`);
- `wB`, from the latch (`bT`): the next word, the next lane, or the epilogue and the return.

The leaves' checks follow, here where the walks' states are defined.
-/

namespace ProverAsm.Witness.X64.FcLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure12
open ProverAsm.Witness.X64.Lanes (Tpl fcLanesTables andS M32)

@[expose] public section

/-- The word loop's head, `.LClosure0Closure12_4`. -/
def wordAt : Nat := 27

/-- The heads of the swap loops for `j = 4, 2, 1` (`.LClosure0Closure12_11`, `_18`, `_25`). -/
def s4At : Nat := 225
def s2At : Nat := 255
def s1At : Nat := 286

/-- The word loop's latch, `.LClosure0Closure12_3`. -/
def nextAt : Nat := 24

/-- The frame's size from the aligned RSP. -/
def frameSize : Nat := 640

/-- **The closure's transpose's setting.** -/
def fcT : Transpose.Setting where
  code := code
  frameSize := frameSize
  tables := fcLanesTables

/-- The four frame pointers the prologue sets: RCX, RDX, RSI and R8. -/
def ptrRegs : List (Reg64 × Sym) :=
  [(.rcx, .ptr 0 352), (.rdx, .ptr 0 224), (.rsi, .ptr 0 160), (.r8, .ptr 0 128)]

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- The rows' address, as the code forms it: R10 plus the state's address plus `8·R11`. -/
def rowsAddr : Sym :=
  .bin .add .W64 (.var 19) (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 20) (.lit 8)))

/-- **The word's template**: the frame and the constants, the frame pointers, RDI the state (ghost
`18`), R10 `4096·l` (ghost `19`), R11 the word (ghost `20`), and region 5 the rows, read only. -/
def wS : SState :=
  (fcT.tpl (ptrRegs ++ [(.rdi, .var 18), (.r10, .var 19), (.r11, .var 20)]) [] [rowsSize]
    [(rowsAddr, 5, 0)]).S

/-- A swap loop's template: the frame, the constants and the frame pointers. -/
def sS : SState := Transpose.stageS fcT ptrRegs

/-- The prologue's template: region 0 the frame from the aligned RSP, region 1 the pushes and the
return address; RDI the state, ghost `80`. -/
def pT : Tpl where
  sizes := [640, 24]
  regs := [(.rsp, .ptr 1 16), (.rdi, .var 80)]
  bounds := [alignFact 0 16, alignFact 0 32]
  aliases := [(andS, 0, 640), (.bin .sub .W64 andS (.lit 640), 0, 0)]

/-- The latch's template: region 0 the frame, region 1 the pushes and the return address, RBP the
pushed RBP's address. -/
def bT : Tpl where
  sizes := [640, 24]
  ro := [1]
  regs := [(.rsp, .ptr 0 0), (.rbp, .ptr 1 8)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wP := run code (jumpTable code) [wordAt] 0 pT.S

sym_walk wW := run code (jumpTable code) [s4At] wordAt wS

sym_walk wS4 := run code (jumpTable code) [s2At] s4At sS

sym_walk wS2 := run code (jumpTable code) [s1At] s2At sS

sym_walk wS1 := run code (jumpTable code) [nextAt] s1At sS

sym_walk wB := run code (jumpTable code) [wordAt] nextAt bT.S

end

/-! ## The leaves

The leaves' registers and writes, checked here where the walks' states are defined. -/

@[expose] public section

/-- RSP after the prologue's `andq $-32` and `subq $640`: the frame's base. -/
def subF : Sym := .bin .sub .W64 andS (.lit 640)

/-- The registers the transpose's stages keep. -/
def fcKeep : List Reg64 := [.rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

end

/-- The prologue's leaf, at the word loop's head for lane `0` and word `0`: RSP the frame, the
frame pointers, RDI the state, RBP the pushed RBP's address, R9 `1`, R10 and R11 `0`, R12 to R15
kept, the writes in the pushes. -/
public theorem wP_leaf : wP.S0.reg .rsp = some subF ∧
    wP.S0.reg .rcx = some (.bin .add .W64 subF (.lit 352)) ∧
    wP.S0.reg .rdx = some (.bin .add .W64 subF (.lit 224)) ∧
    wP.S0.reg .rsi = some (.bin .add .W64 subF (.lit 160)) ∧
    wP.S0.reg .r8 = some (.bin .add .W64 subF (.lit 128)) ∧
    wP.S0.reg .rdi = some (.var 80) ∧ wP.S0.reg .rbp = some (.ptr 1 8) ∧
    wP.S0.reg .r9 = some (.lit 1) ∧ wP.S0.reg .r10 = some (.lit 0) ∧ wP.S0.reg .r11 = some (.lit 0) ∧
    Transpose.Keeps wP.S0 [.r12, .r13, .r14, .r15] = true ∧
    writesWithin wP.S0 [(1, 0, 16)] = true := by heavy_decide

/-- The prologue's pushes: RBX at `0` and RBP at `8` of region 1. -/
public theorem wP_pushes : (∀ i < 8, findWrite 1 (0 + i) wP.S0.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wP.S0.mem = some (.reg .rbp, i)) := by heavy_decide

/-- The gather and the swap loop for `j = 8`: the next stage's start, RDI, R10 the ghosts, R11 the
next word, RBP, R9 and R12 to R15 kept. -/
public theorem wW_leaf : Transpose.NextOk fcT wW.S0 ptrRegs [] 0 640 = true ∧
    wW.S0.reg .rdi = some (.var 18) ∧ wW.S0.reg .r10 = some (.var 19) ∧
    wW.S0.reg .r11 = some (.bin .add .W64 (.var 20) (.lit 1)) ∧
    Transpose.Keeps wW.S0 [.rbp, .r9, .r12, .r13, .r14, .r15] = true := by heavy_decide

/-- The swap loops for `j = 4, 2, 1`: each the next stage's start, `fcKeep` kept. -/
public theorem wS4_leaf : Transpose.NextOk fcT wS4.S0 ptrRegs [] 0 640 = true ∧
    Transpose.Keeps wS4.S0 fcKeep = true := by heavy_decide

public theorem wS2_leaf : Transpose.NextOk fcT wS2.S0 ptrRegs [] 0 640 = true ∧
    Transpose.Keeps wS2.S0 fcKeep = true := by heavy_decide

public theorem wS1_leaf : Transpose.NextOk fcT wS1.S0 ptrRegs [] 0 640 = true ∧
    Transpose.Keeps wS1.S0 fcKeep = true := by heavy_decide

/-- The return's leaf: RBX and RBP popped, RSP past the return address, R12 to R15 kept, no
writes. -/
public theorem wB_ret : wB.S0.reg .rsp = some (.ptr 1 24) ∧ wB.S0.reg .rbx = some (.load 1 0 8) ∧
    wB.S0.reg .rbp = some (.load 1 8 8) ∧ Transpose.Keeps wB.S0 [.r12, .r13, .r14, .r15] = true ∧
    writesWithin wB.S0 [] = true := by heavy_decide

/-- The back edge to the next lane: R9 stepped, R10 its rows' offset, R11 `0`, the rest kept, no
writes. -/
public theorem wB_lane : wB.S1.reg .rsp = some (.ptr 0 0) ∧ wB.S1.reg .rbp = some (.ptr 1 8) ∧
    wB.S1.reg .r9 = some (.bin .add .W64 (.reg .r9) (.lit 1)) ∧
    wB.S1.reg .r10 = some (.bin .shl .W64 (.bin .shl .W64 (.reg .r9) (.lit 6)) (.lit 6)) ∧
    wB.S1.reg .r11 = some (.lit 0) ∧
    Transpose.Keeps wB.S1 [.rdi, .rcx, .rdx, .rsi, .r8, .r12, .r13, .r14, .r15] = true ∧
    writesWithin wB.S1 [] = true := by heavy_decide

/-- The back edge to the next word: every register but RSP and RBP kept, no writes. -/
public theorem wB_word : wB.S2.reg .rsp = some (.ptr 0 0) ∧ wB.S2.reg .rbp = some (.ptr 1 8) ∧
    Transpose.Keeps wB.S2 [.rdi, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] =
      true ∧
    writesWithin wB.S2 [] = true := by heavy_decide

end ProverAsm.Witness.X64.FcLanes
