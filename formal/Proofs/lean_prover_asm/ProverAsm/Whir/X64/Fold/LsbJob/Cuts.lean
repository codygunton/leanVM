module

public import ProverAsm.Whir.X64.Fold.Leaf
public import ProverAsm.Field.F192Lanes

/-!
# `fold_lsb`'s pool job: its cuts

`whir::fold_lsb` halves a table of `F192` elements: output `i` is `x[2 i] + (x[2 i] + x[2 i + 1]) · r`. Its pool job
(`ProverX64V3Clmul.Whir.Closure0Closure0Closure0.code`, 494 directives) writes the outputs of the tasks `[lo, hi)`,
    each
a chunk of `2048` outputs: eight at a time, then one at a time. The regions: the frame (`0`), the closure (`1`), the
chunks' closure (`2`: the captures and the view), the view of the output (`3`), the chunk function's reference (`4`),
its
captures (`5`), the challenge (`6`), the two tables of the reduction (`7`,
    `8`); in the loops the input window (`9`) and
the output window (`10`).

The ghosts below `40` are the entry's. A task has the ghosts `50` to `53` (its index and three cursors), a chunk `54`
(its address), `55` (its length) and `56` (its blocks). The window bases are `40` and `41`.
-/

namespace ProverAsm.Whir.X64.Fold.LsbJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes

@[expose] public section

/-- What the cuts have in common. -/
def sh : Shape where
  F := 760
  ro := [(5, 8), (20, 16), (21, 24), (22, 8), (23, 24), (24, 24), (18, 32), (19, 16)]
  labels := [(".LCPI723_0", 7), (".LCPI723_1", 8)]
  al := [(0, 16), (7, 32), (8, 16)]
  n := 40

/-- The words the entry knows. -/
def envW : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 30⟩, ⟨3, 8, 8, .var 31⟩,
    ⟨3, 16, 8, .var 32⟩, ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .var 33⟩, ⟨5, 8, 8, .var 34⟩, ⟨5, 16, 8, .ptr 6 0⟩,
    ⟨6, 0, 8, .var 35⟩, ⟨6, 8, 8, .var 36⟩, ⟨6, 16, 8, .var 37⟩, ⟨7, 0, 8, .lit tab0⟩, ⟨7, 8, 8, .lit tab1⟩,
    ⟨7, 16, 8, .lit tab0⟩, ⟨7, 24, 8, .lit tab1⟩, ⟨8, 0, 8, .lit tab0⟩, ⟨8, 8, 8, .lit tab1⟩]

/-- The saved registers and the return address. -/
def savedW : List Write :=
  [⟨0, 760, 8, .var 16⟩, ⟨0, 752, 8, .var 7⟩, ⟨0, 744, 8, .var 15⟩, ⟨0, 736, 8, .var 14⟩, ⟨0, 728, 8, .var 13⟩,
    ⟨0, 720, 8, .var 12⟩, ⟨0, 712, 8, .var 1⟩]

/-- The frame's words in a task. -/
def baseW : List Write := savedW ++ ⟨0, 8, 8, .var 3⟩ :: envW

/-- A cut of the body: windows `ws`. -/
def mk (i : Nat) (ws : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym))
    (words : List Write) (aliases : List (Sym × Nat × Int)) : Cut2 where
  i := i
  rs := sh.rs ++ ws
  regs := (.rsp, .ptr 0 0) :: regs
  vregs := vregs
  words := words
  bounds := sh.al.map fun q => alignFact q.1 q.2
  aliases := aliases
  ro := if ws.isEmpty then [1, 2, 3, 4, 5, 6, 7, 8] else [1, 2, 3, 4, 5, 6, 7, 8, 9]
  labels := sh.labels
  dirty := [(0, 0, 760)]
  born := if ws.isEmpty then [] else [10]

def entry : Cut2 := sh.entry envW

/-- The registers of a task: its index and the cursors. -/
def taskR : List (Reg64 × Sym) := [(.rsi, .var 50), (.r9, .ptr 2 0), (.r10, .var 51), (.r11, .var 52), (.rbx,
    .var 53)]

/-- A task's head. -/
def th : Cut2 := mk 28 [] taskR [] baseW []

/-- The count of the chunks: the `64`-bit division and the `32`-bit one, before and after. -/
def d64 : Cut2 := mk 41 [] (taskR ++ [(.r14, .ptr 3 0), (.r12, .var 31), (.rdi, .ptr 4 0), (.r8, .var 32), (.rax,
    .var 32),
  (.rdx, .lit 0)]) [] baseW []

def a64 : Cut2 := mk 42 [] (taskR ++ [(.r14, .ptr 3 0), (.r12, .var 31), (.rdi, .ptr 4 0), (.r8, .var 32), (.rax,
    .var 60),
  (.rdx, .var 61)]) [] baseW []

def d32 : Cut2 := mk 60 [] (taskR ++ [(.r14, .ptr 3 0), (.r12, .var 31), (.rdi, .ptr 4 0), (.r8, .var 32),
  (.rax, .un .trunc .W32 (.var 32)), (.rdx, .lit 0)]) [] baseW []

def a32 : Cut2 := mk 61 [] (taskR ++ [(.r14, .ptr 3 0), (.r12, .var 31), (.rdi, .ptr 4 0), (.r8, .var 32), (.rax,
    .var 60),
  (.rdx, .var 61)]) [] baseW []

/-- The chunk is known: its address and its length. -/
def ch : Cut2 := mk 68 [] (taskR ++ [(.rdi, .ptr 4 0), (.r12, .var 54), (.r8, .var 55)]) [] baseW []

/-- The registers of a chunk's loops. -/
def chunkR : List (Reg64 × Sym) := taskR ++ [(.rdi, .var 37), (.r12, .var 54), (.r8, .var 55), (.r14, .var 56),
    (.rax, .var 33)]

/-- The challenge in the frame. -/
def rW : List Write := [⟨0, 128, 8, .var 35⟩, ⟨0, 136, 8, .var 36⟩, ⟨0, 144, 8, .lit 0⟩, ⟨0, 152, 8, .lit 0⟩, ⟨0,
    16, 8, .var 37⟩,
  ⟨0, 24, 8, .lit 0⟩]

/-- Four lanes of one value. -/
def rep (off : Nat) (v : Sym) : List Write := (List.range 4).map fun j => ⟨0, off + 8 * j, 8, v⟩

def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The challenge's limbs and their sums, spread over four lanes. -/
def spreadW : List Write :=
  rep 416 (.var 35) ++ rep 160 (.var 36) ++ rep 384 (.var 37) ++ rep 352 (xo (.var 36) (.var 35)) ++
    rep 320 (xo (.var 37) (.var 35)) ++ rep 288 (xo (.var 37) (.var 36))

/-- The loop of blocks of eight outputs: `rbp` steps by `192`, RDX counts down. -/
def b0 : Cut2 := mk 105 [(40, 384), (41, 192)] (chunkR ++ [(.r13, .var 57), (.rbp, .var 58), (.rdx, .var 59)]) []
  (baseW ++ rW ++ spreadW)
  [(.bin .add .W64 (.var 57) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 368), (.bin .add .W64 (.var 54) (.var 58), 10,
    184)]

/-- A vector register, or a frame vector, whose four lanes are the ghosts from `g`. -/
def vg (r : RegMm) (g : Nat) : RegMm × List Sym := (r, (List.range 4).map fun j => .var (g + j))
def wg (off g : Nat) : List Write := (List.range 4).map fun j => ⟨0, off + 8 * j, 8, .var (g + j)⟩

/-- The block's products are computed: each half's three coefficients, the even lanes' products and the odd ones'
(ghosts `68` on), and the elements `x[2 i]` (ghosts `120` on). -/
def b1 : Cut2 := mk 283 [(40, 384), (41, 192)] (chunkR ++ [(.r13, .var 57), (.rbp, .var 58), (.rdx, .var 59)])
  [vg .mm7 96, vg .mm6 108, vg .mm5 112, vg .mm11 116]
  (baseW ++ rW ++ spreadW ++ wg 544 68 ++ wg 576 72 ++ wg 512 76 ++ wg 480 80 ++ wg 448 84 ++ wg 64 88 ++ wg 32 92 ++
    wg 96 100 ++ wg 608 120 ++ wg 640 124 ++ wg 672 128 ++ wg 256 132 ++ wg 224 136 ++ wg 192 140)
  [(.bin .add .W64 (.var 57) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 368), (.bin .add .W64 (.var 54) (.var 58), 10,
    184)]

/-- The blocks are done. -/
def tl : Cut2 := mk 393 [] chunkR [] (baseW ++ rW) []

/-- The registers of the scalar loop. -/
def tailR : List (Reg64 × Sym) := taskR ++ [(.r8, .var 62), (.rdi, .var 63), (.rax, .var 64), (.r14, .var 65),
    (.rdx, .var 66)]

def tailV : List (RegMm × List Sym) :=
  [(.mm10, [.lit tab0, .lit tab1]), (.mm11, [.var 35, .var 36]), (.mm3, [xo (.var 35) (.var 37),
    xo (.var 36) (.var 37)]),
    (.mm4, [.var 37, xo (.var 36) (.var 35)])]

def tailA : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 62) (.bin .mul .W64 (.var 65) (.lit 2)), 9, 40),
    (.bin .add .W64 (.var 63) (.bin .mul .W64 (.var 65) (.lit 2)), 9, 24), (.bin .add .W64 (.var 64) (.var 65), 10,
      16)]

/-- The loop over the last outputs. -/
def s0 : Cut2 := mk 421 [(40, 48), (41, 24)] tailR tailV baseW tailA

/-- An output's products are computed. -/
def s1 : Cut2 := mk 445 [(40, 48), (41, 24)] (tailR ++ [(.r12, .var 72)])
  (tailV ++ [(.mm0, [.var 70, .var 71]), (.mm6, [.var 73, .var 74]), (.mm1, [.var 75, .var 76]), (.mm2, [.var 77,
    .var 78])])
  baseW tailA

/-- The tasks are done. -/
def ex : Cut2 := mk 475 [] [] [] savedW []

/-- The stops of the walks; `485` and `490` are the panics. -/
def cuts : List Nat := [28, 41, 42, 60, 61, 68, 105, 283, 393, 421, 445, 475, 485, 490]

end

end ProverAsm.Whir.X64.Fold.LsbJob
