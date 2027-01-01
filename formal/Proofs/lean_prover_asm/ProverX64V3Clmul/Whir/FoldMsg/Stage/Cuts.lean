module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `fold_and_msg_lsb`'s inner closure: its cuts (x86-64)

The code has two halves with one text, for `f` (`h = false`) and for `b` (`h = true`): eight pairs at a time (`cV`, with the products at `cP` and the folds at `cO`), then the
last `k % 8` pairs one by one (`cT`, `cS`, with the product at `cM`). `cN` is between the halves, `cX` after both; there the code jumps to `adjacent_dots`.

The frame has `824` bytes below the return address: six pushed registers and `776` bytes. The regions: `0` the frame, `1` the environment, `2` the range's ends, above the return
address, `3` the scalar, `4` and `5` the reduction's tables; then `6` the inputs of a block or of a pair and `7` its outputs, or `6` the outputs alone.

Ghosts: `18` to `21` the bases of `2` to `5`; `30`, `31` the addresses of `f` and `b`, `32` their length, `33`, `34` the range; `35` to `37` the scalar's limbs. Then `55` the
block's index register, `59` its end, `56` and `57` the places of a block's (a pair's) inputs and outputs, `58` the pair's offset, `62` to `65` the registers of the loop over the last pairs;
from `100` on the limbs that a block computes.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Stage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1 tabV tabV4)

@[expose] public section

abbrev fsz : Nat := 824

def tab4L : Label := ".LCPI720_0"
def tab2L : Label := ".LCPI720_1"

def rsB : List (Nat × Nat) := [(17, 832), (4, 40), (18, 16), (19, 24), (20, 32), (21, 16)]
def roB : List Nat := [1, 2, 3, 4, 5]
def labsB : List (Label × Nat) := [(tab4L, 4), (tab2L, 5)]
def bdB : List (Sym × Nat) := [alignFact 0 16, alignFact 4 32, alignFact 5 16]

/-- The words that the function finds. -/
def inW : List Write :=
  [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 32⟩, ⟨1, 16, 8, .ptr 3 0⟩, ⟨1, 24, 8, .var 31⟩, ⟨1, 32, 8, .var 32⟩, ⟨2, 0, 8, .var 33⟩, ⟨2, 8, 8, .var 34⟩,
    ⟨3, 0, 8, .var 35⟩, ⟨3, 8, 8, .var 36⟩, ⟨3, 16, 8, .var 37⟩, ⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩, ⟨4, 16, 8, .lit tab0⟩, ⟨4, 24, 8, .lit tab1⟩,
    ⟨5, 0, 8, .lit tab0⟩, ⟨5, 8, 8, .lit tab1⟩]

def savedW : List Write :=
  [⟨0, 824, 8, .var 16⟩, ⟨0, 816, 8, .var 7⟩, ⟨0, 808, 8, .var 15⟩, ⟨0, 800, 8, .var 14⟩, ⟨0, 792, 8, .var 13⟩, ⟨0, 784, 8, .var 12⟩, ⟨0, 776, 8, .var 1⟩]

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 824)]

/-- The code finds the range's ends by the stack pointer. -/
def argA : List (Sym × Nat × Int) := [(.ptr 0 832, 2, 0), (.ptr 0 840, 2, 8)]

/-- **The entry.** -/
def cE : Cut2 :=
  { Cut2.entry fsz rsB.tail [] inW 0 roB bdB with labels := labsB, aliases := argA }

/-- A cut past the entry, its regions past the tables `more`, of which the last is written. -/
def mk (i : Nat) (more : List (Nat × Nat)) (al : List (Sym × Nat × Int)) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsB ++ more, ro := roB ++ (if more.length = 2 then [6] else []), born := if more.length = 2 then [7] else if more.length = 1 then [6] else []
    labels := labsB, dirty := dirtyF, bounds := bdB, aliases := al, regs := (.rsp, .ptr 0 0) :: regs, vregs, words := words ++ (savedW ++ inW) }

/-- The words of the frame in both halves. -/
def frameW : List Write :=
  [⟨0, 88, 8, .var 5⟩, ⟨0, 96, 8, .var 2⟩, ⟨0, 104, 8, .ptr 3 0⟩, ⟨0, 112, 8, .var 9⟩, ⟨0, 120, 8, .var 34⟩]

/-- `r` in the frame, as two vectors. -/
def rW : List Write := [⟨0, 16, 8, .var 37⟩, ⟨0, 24, 8, .lit 0⟩, ⟨0, 128, 8, .var 35⟩, ⟨0, 136, 8, .var 36⟩, ⟨0, 144, 8, .lit 0⟩, ⟨0, 152, 8, .lit 0⟩]

def lenS : Sym := .bin .sub .W64 (.var 34) (.var 33)
/-- The blocks of eight pairs of the inputs, and of an output of `k` elements. -/
def halfS : Sym := .bin .shr .W64 lenS (.lit 4)
def blocksS (h : Bool) : Sym := .bin .shr .W64 (.var (if h then 9 else 2)) (.lit 3)
def less (a b : Sym) : Sym := .ite (.cmp .ult .W64 a b) a b
def minS (h : Bool) : Sym := if h then .ite (.not (.cmp .ult .W64 halfS (blocksS true))) (blocksS true) halfS else less halfS (blocksS false)
/-- The last pairs, and the same by the length of the inputs. -/
def low7 (h : Bool) : Sym := .bin .and .W32 (.un .trunc .W32 (if h then .var 9 else .var 2)) (.lit 7)
def pairR : List (Reg64 × Sym) := [(.r12, .bin .and .W32 (.bin .shr .W32 (.un .trunc .W32 lenS) (.lit 1)) (.lit 7))]

/-- Twice the count of pairs in the blocks, in bytes of the output. -/
def endS (h : Bool) : Sym := x3 (shl (minS h) 6)

/-- The registers of a half's two loops. -/
def halfR (h : Bool) : List (Reg64 × Sym) :=
  if h then [(.rdx, .var 3), (.r8, .var 8), (.rbx, .var 33), (.rdi, .var 31), (.r11, .var 37), (.r15, .var 9), (.rcx, blocksS true)]
  else [(.rdx, .var 3), (.r8, .var 8), (.rbx, .var 33), (.r10, .ptr 1 0), (.r11, .var 30), (.rbp, .var 37), (.r15, lenS), (.rcx, blocksS false), (.r14, halfS)]

/-- `v` in the four lanes from byte `o` of the frame. -/
def splatW (o : Nat) (v : Sym) : List Write := (List.range 4).map fun j ↦ ⟨0, o + 8 * j, 8, v⟩

/-- `r`'s limbs and their sums, each in four lanes. -/
def splats : List Write :=
  splatW 160 (.var 35) ++ splatW 416 (.var 36) ++ splatW 384 (.var 37) ++ splatW 352 (xo (.var 36) (.var 35)) ++
    splatW 320 (xo (.var 37) (.var 35)) ++ splatW 288 (xo (.var 37) (.var 36))

/-- The first byte of the inputs, and where the outputs go. -/
def xA (h : Bool) : Sym := .var (if h then 31 else 30)
def oA (h : Bool) : Sym := .var (if h then 8 else 3)
def inA (h : Bool) : Sym := add (xA h) (shl (x3 (.var 33)) 3)

/-- The block's inputs and outputs, as the code finds them. -/
def blockA (h : Bool) : List (Sym × Nat × Int) :=
  [(add (add (.lit 376) (add (xA h) (mul (x3 (.var 33)) 8))) (mul (.var 55) 2), 6, 376), (add (oA h) (.var 55), 7, 0)]

/-- The registers of the loop over the blocks. -/
def blockR (h : Bool) : List (Reg64 × Sym) :=
  halfR h ++ [(.rax, add (.lit 376) (add (xA h) (mul (x3 (.var 33)) 8))), (.r9, .var 55), (if h then .r14 else .r12, .var 59), (if h then .r10 else .r13, low7 h)] ++ (if h then pairR else [])

/-- The words that a half keeps. -/
def halfW (h : Bool) : List Write := frameW ++ rW ++ (if h then [⟨0, 40, 8, lenS⟩] else [])

/-- The offset of the second half in the code. -/
def at2 (h : Bool) (i : Nat) : Nat := if h then i + 414 else i

/-- **A block's start.** -/
def cV (h : Bool) : Cut2 := mk (at2 h 64) [(56, 384), (57, 192)] (blockA h) (blockR h) [] (halfW h ++ splats)

/-- Limb `l` of a block's input `i`, and of its output `e`. -/
def xS (i l : Nat) : Sym := .var (100 + 3 * i + l)
def oS (e l : Nat) : Sym := .var (200 + 3 * e + l)

/-- The low (`h = 0`) or high word of coefficient `l` of the product at pair `e`. -/
def pS (e l h : Nat) : Sym := .var (150 + 6 * e + 2 * l + h)

/-- The products of pairs `e` and `e + 2`, as one register has them. -/
def pV (e l : Nat) : List Sym := [pS e l 0, pS e l 1, pS (e + 2) l 0, pS (e + 2) l 1]

def vecW (o : Nat) (ls : List Sym) : List Write := ls.zipIdx.map fun p ↦ ⟨0, o + 8 * p.2, 8, p.1⟩

/-- Limb `l` of the first inputs of four pairs from `e`. -/
def xV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ xS (2 * (e + j)) l

/-- **A block's products.** -/
def cP (h : Bool) : Cut2 :=
  mk (at2 h 237) [(56, 384), (57, 192)] (blockA h) (blockR h)
    [(.mm2, pV 4 0), (.mm10, pV 5 0), (.mm5, pV 4 1), (.mm4, pV 5 1), (.mm12, pV 4 2), (.mm7, pV 5 2)]
    (halfW h ++ splats ++ vecW 608 (pV 0 0) ++ vecW 480 (pV 1 0) ++ vecW 640 (pV 0 1) ++ vecW 544 (pV 1 1) ++ vecW 576 (pV 0 2) ++ vecW 48 (pV 1 2) ++
      vecW 672 (xV 0 0) ++ vecW 704 (xV 0 1) ++ vecW 736 (xV 0 2) ++ vecW 256 (xV 4 0) ++ vecW 224 (xV 4 1) ++ vecW 192 (xV 4 2))

/-- Limb `l` of four outputs from `e`. -/
def oV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ oS (e + j) l

/-- **A block's outputs**, before their store. -/
def cO (h : Bool) : Cut2 :=
  mk (at2 h 310) [(56, 384), (57, 192)] (blockA h) (blockR h) [(.mm3, oV 0 0), (.mm6, oV 0 1), (.mm8, oV 0 2), (.mm0, oV 4 0), (.mm2, oV 4 1), (.mm1, oV 4 2)]
    (halfW h ++ splats)

/-- **The half's last pairs.** -/
def cT (h : Bool) : Cut2 :=
  mk (at2 h 345) [] [] (halfR h ++ (if h then pairR else []) ++ [(if h then .r10 else .r13, low7 h)]) [] (halfW h)

/-- The registers that the last pairs keep. -/
def restR (h : Bool) : List (Reg64 × Sym) :=
  if h then [(.rdx, .var 3), (.r8, .var 8), (.r15, .var 9)] else [(.rdx, .var 3), (.r8, .var 8), (.rbx, .var 33), (.r10, .ptr 1 0), (.r14, halfS)] ++ pairR
def restW (h : Bool) : List Write := if h then frameW else frameW ++ [⟨0, 40, 8, lenS⟩]

/-- The offset register and the end's register of the loop over the last pairs. -/
def offR (h : Bool) : Reg64 := if h then .rdi else .r11
def stopR (h : Bool) : Reg64 := if h then .rsi else .r9

def scalarV : List (RegMm × List Sym) :=
  [(.mm11, [.var 35, .var 36]), (.mm2, [.var 37, xo (.var 36) (.var 35)]), (.mm1, [xo (.var 35) (.var 37), xo (.var 36) (.var 37)]), (.mm3, tabV)]

/-- **One of the last pairs.** -/
def cS (h : Bool) : Cut2 :=
  mk (at2 h (if h then 374 else 378)) [(56, 48), (57, 24)]
    [(add (.var 62) (mul (.var 58) 2), 6, 40), (add (.var 64) (.var 58), 7, 16)]
    (restR h ++ [(.rax, .var 62), (.rcx, .var 64), (stopR h, .var 65), (offR h, .var 58)]) scalarV (restW h)

/-- The low (`h = 0`) or high word of coefficient `l` of the pair's product. -/
def qS (l h : Nat) : Sym := .var (150 + 2 * l + h)

/-- **The pair's product.** -/
def cM (h : Bool) : Cut2 :=
  mk (at2 h (if h then 400 else 404)) [(56, 48), (57, 24)]
    [(add (.var 62) (mul (.var 58) 2), 6, 40), (add (.var 64) (.var 58), 7, 16)]
    (restR h ++ [(.rax, .var 62), (.rcx, .var 64), (stopR h, .var 65), (offR h, .var 58), (if h then .r9 else .r13, xS 0 2)])
    (scalarV ++ [(.mm0, [xS 0 0, xS 0 1]), (.mm6, [qS 0 0, qS 1 0]), (.mm4, [qS 0 1, qS 1 1]), (.mm5, [qS 2 0, qS 2 1])]) (restW h)

/-- **Between the halves.** -/
def cN : Cut2 := mk 431 [] [] (restR false) [] (restW false)

/-- **Both folds done.** -/
def cX : Cut2 := mk 841 [] [] (restR true) [] (restW true)

def cuts : List Nat := [64, 237, 310, 345, 378, 404, 431, 478, 651, 724, 759, 788, 814, 841, 856, 861, 869]

end

end ProverX64V3Clmul.Whir.FoldMsg.Stage
