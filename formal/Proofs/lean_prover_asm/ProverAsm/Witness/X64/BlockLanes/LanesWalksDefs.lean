module

public import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.LoopWalks
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure1

/-!
# The templates and source functions of `block_lanes_into`'s `lanes` closure

The definitions `ProverAsm.Witness.X64.BlockLanes.LanesWalks` runs its walks from and reads its
leaves with, apart from the walks: the cuts, the templates (`pT`, `lT`, `gS`, `sS`, `fS`, `bT`), and
the sources of a leaf's frame words and destination run (`gatherSrc`, `srcW`, `dstSrcW`) with their
tests. `cli/GenerateSrcTables.lean` imports this module, not the walks', so that it runs when the
committed source tables are stale.
-/

namespace ProverAsm.Witness.X64.BlockLanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure0Closure1
open ProverAsm.Witness.X64.Lanes (Tpl Table qwordBytes M32 mask8 mask8Lanes)

@[expose] public section

/-- The lane loop's head, `.LBB209_1`. -/
def laneAt : Nat := 19

/-- The word loop's head, `.LBB209_2`. -/
def wordAt : Nat := 29

/-- The heads of the swap loops for `j = 8, 4, 2, 1` (`.LBB209_4`, `_11`, `_19`, `_26`). -/
def s8At : Nat := 206
def s4At : Nat := 235
def s2At : Nat := 277
def s1At : Nat := 308

/-- The bounds check, the fix and the stores, `.LBB209_29`. -/
def fixAt : Nat := 317

/-- The word loop's latch: the stores done, `movq %r9, %rax`. -/
def latchAt : Nat := 462

/-- The failed bounds checks' blocks, `.LBB209_34` and `.LBB209_35`. -/
def fail1At : Nat := 476
def fail2At : Nat := 482

/-- The frame's size from the aligned RSP. -/
def frameSize : Nat := 672

/-- The closure's constants: the `vpshufb` mask of the fix, the swap masks for `j = 4, 2, 1` and
the 16-bit mask for `j = 8`. -/
def blTables : List Table :=
  [(".LCPI209_4", [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28,
      29, 22, 23, 30, 31, 22, 23, 30, 31], 32),
    (".LCPI209_1", qwordBytes 1085102592571150095, 1),
    (".LCPI209_2", qwordBytes 3689348814741910323, 1),
    (".LCPI209_3", qwordBytes 6148914691236517205, 1),
    (".LCPI209_5", [255, 0], 1)]

/-- **The closure's transpose's setting.** -/
def blT : Transpose.Setting where
  code := code
  frameSize := frameSize
  tables := blTables

/-- The four frame pointers the prologue sets. -/
def ptrRegs : List (Reg64 × Sym) :=
  [(.r10, .ptr 0 384), (.r11, .ptr 0 256), (.rbx, .ptr 0 192), (.r14, .ptr 0 160)]

/-- A swap loop's registers at its head: the frame pointers, RDX the loop's pointer at frame offset
`rd`, R8 `0`. -/
def stageRegs (rd : Int) : List (Reg64 × Sym) := ptrRegs ++ [(.rdx, .ptr 0 rd), (.r8, .lit 0)]

/-- YMM4 at the head of the swap loop for `j = 8`: the 16-bit mask. -/
def vregs8 : List (RegMm × List Sym) := [(.mm4, mask8Lanes)]

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- The rows' region: after the frame and the constants. -/
def rowsRegion : Nat := 6

/-- The rows' address, as the code forms it: R13 plus the state's address plus `8·RAX`. -/
def rowsAddr : Sym :=
  .bin .add .W64 (.var 19) (.bin .add .W64 (.var 27) (.bin .mul .W64 (.var 18) (.lit 8)))

/-- **The gather's template**: the frame and the constants, the frame pointers, RAX the word (ghost
`18`), R13 the lane's rows' offset (ghost `19`), RCX the state (ghost `27`), and the rows, read
only, at the address the code forms. -/
def gS : SState :=
  (blT.tpl (ptrRegs ++ [(.rax, .var 18), (.r13, .var 19), (.rcx, .var 27)]) [] [rowsSize]
    [(rowsAddr, rowsRegion, 0)]).S

/-- A swap loop's template. -/
def sS (rd : Int) (vregs : List (RegMm × List Sym) := []) : SState :=
  Transpose.stageS blT (stageRegs rd) vregs

/-- The destination run's region: after the frame and the constants. -/
def dstRegion : Nat := 6

/-- The destination run's address, as the code forms it: RDI plus `8·(R12 + 64·RAX)`. -/
def dstAddr : Sym :=
  .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 20)
    (.bin .shl .W64 (.var 18) (.lit 6))) (.lit 8))

/-- **The fix's template**: the frame and the constants, the frame pointers, RAX the word (ghost
`18`), R12 `(25·mm + l)·512` (ghost `20`), RDI the lanes' buffer (ghost `21`), RSI its length
(ghost `22`), and the destination run, 512 bytes, writable, at the address the code forms. -/
def fT : Tpl :=
  { blT.tpl (ptrRegs ++ [(.rax, .var 18), (.r12, .var 20), (.rdi, .var 21), (.rsi, .var 22)])
      [] [512] [(dstAddr, dstRegion, 0)] with ro := List.range' 1 blTables.length }

/-- The fix's start state. -/
def fS : SState := fT.S

/-- RSP after `andq $-32`: the pushes' base masked. -/
def andS : Sym := .bin .and .W64 (.ptr 1 0) (.lit M32)

/-- RSP after `subq $672`. -/
def subS : Sym := .bin .sub .W64 andS (.lit 672)

/-- The prologue's template: region 0 the frame from the aligned RSP, region 1 the pushes and the
return address; the arguments ghosts `80` to `83`. -/
def pT : Tpl where
  sizes := [672, 56]
  regs := [(.rsp, .ptr 1 48), (.rdi, .var 80), (.rsi, .var 81), (.rdx, .var 82), (.rcx, .var 83)]
  bounds := [alignFact 0 16, alignFact 0 32]
  aliases := [(andS, 0, 672), (subS, 0, 0)]

/-- The lane loop's head: region 0 the frame; R15 the lane, ghost `84`. -/
def lT : Tpl where
  sizes := [672]
  regs := [(.rsp, .ptr 0 0), (.r15, .var 84)]

/-- The latch: region 0 the frame, region 1 the pushes and the return address, RBP the pushed
RBP's address. -/
def bT : Tpl where
  sizes := [672, 56]
  ro := [1]
  regs := [(.rsp, .ptr 0 0), (.rbp, .ptr 1 40)]

end

/-! ## The transpose's sources -/

@[expose] public section

/-- `GSrcAll`'s test of bit `c` of frame word `z` from `128`: its source a bit of a row. -/
def gOk (S : SState) (z c : Nat) : Bool :=
  match Transpose.srcOf S (128 + 8 * z) c with
  | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
  | none => false

/-- Every bit of the 64 frame words from `128` in the gather's leaf `S` has a source, a row. -/
def GSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match Transpose.srcOf S (128 + 8 * z) c with
    | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
    | none => false

/-- The gather's source of bit `c` of frame word `z` from `128`: a row and a bit. -/
def gatherSrc (S : SState) (z c : Nat) : Nat × Nat :=
  match Transpose.srcOf S (128 + 8 * z) c with
  | some (_, o', c') => (o' / 64, c')
  | none => (0, 0)

/-- The source of bit `c` of the destination run's word at `o` in the leaf `S`: bit `c'` of the
word at `o'` of region `r` at the start, when the leaf's form is that one bit. -/
def dstSrcOf (S : SState) (o c : Nat) : Option (Nat × Nat × Nat) :=
  match (bitsOf (loadSym S.mem dstRegion o 8)).at c with
  | [(.load r o' n, c')] => if n = 8 then some (r, o', c') else none
  | _ => none

/-- `DstSrcAll`'s test of bit `c` of the destination run's word `z`. -/
def dstOk (S : SState) (z c : Nat) : Bool :=
  match dstSrcOf S (8 * z) c with
  | some (r, o', c') => r == 0 && decide (128 ≤ o') && decide (o' < 640) &&
      (o' - 128) % 8 == 0 && decide (c' < 64)
  | none => false

/-- Every bit of the destination run's 64 words in the fix's leaf `S` has a source, a bit of one of
the 64 frame words from `128` at the start. -/
def DstSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match dstSrcOf S (8 * z) c with
    | some (r, o', c') => r == 0 && decide (128 ≤ o') && decide (o' < 640) &&
        (o' - 128) % 8 == 0 && decide (c' < 64)
    | none => false

/-- The fix's source of bit `c` of the destination run's word `z`, as a word from `128` and a
bit. -/
def dstSrcW (S : SState) (z c : Nat) : Nat × Nat :=
  match dstSrcOf S (8 * z) c with
  | some (_, o', c') => ((o' - 128) / 8, c')
  | none => (0, 0)

/-- A swap loop's source, as a word index from `128` and a bit. -/
def srcW (S : SState) (z c : Nat) : Nat × Nat := Transpose.srcW S 128 128 z c

end

end ProverAsm.Witness.X64.BlockLanes
