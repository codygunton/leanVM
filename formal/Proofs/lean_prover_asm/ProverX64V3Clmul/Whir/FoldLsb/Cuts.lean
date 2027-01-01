module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.ChunkWalk.Words

/-!
# `fold_lsb`'s job: the trampoline's cuts

For each chunk `t` of the claim (`cH`) the code counts the chunks (`cD`, `cQ`), finds the chunk's bounds (`cC`, then `cK` with the count `m` and the
chunk's place), folds eight pairs at a time (`cV`, with the products at `cP` and the folds at `cO`), then the last `m % 8` pairs one by one (`cT`, `cS`), and
goes to the next chunk (`cN`) or to the epilogue (`cX`).

The frame (region `0`) has `760` bytes below the return address: `712` of locals and six pushes. Its locals: `stop` (`8`), `r`'s third limb as a vector
(`16`), `r`'s first two limbs (`128`), the six splats of the vector product (`160` to `447`), and the spilled vectors of a block.

Ghosts: `18` and `19` the product's tables; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the length; `26`, `27` the
closure and its captures; `28`, `29` the inputs and their number; `30` the scalar's place; `31` to `33` its limbs. Then `50` the chunk, `51` its inputs' offset,
`52` its length, `53` its place, `54` the blocks left, `55` the block's index register, `56` and `57` the places of a block's (a pair's) inputs and outputs, `58`
the pair's offset; from `100` on the limbs that a block computes.
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Field.Lanes (tab0 tab1 tabV tabV4)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 760
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 24), (30, 24), (18, 32), (19, 16)]
  labs := [(".LCPI723_0", 7), (".LCPI723_1", 8)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .var 28⟩, ⟨5, 8, 8, .var 29⟩, ⟨5, 16, 8, .ptr 6 0⟩, ⟨6, 0, 8, .var 31⟩, ⟨6, 8, 8, .var 32⟩, ⟨6, 16, 8, .var 33⟩,
    ⟨7, 0, 8, .lit tab0⟩, ⟨7, 8, 8, .lit tab1⟩, ⟨7, 16, 8, .lit tab0⟩, ⟨7, 24, 8, .lit tab1⟩, ⟨8, 0, 8, .lit tab0⟩, ⟨8, 8, 8, .lit tab1⟩]
  N := 40

/-- The bounds that the aligned accesses ask, of the frame and of the tables. -/
def tabB : List (Sym × Nat) := [alignFact 0 16, alignFact 7 32, alignFact 8 16]

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 760, 8, .var 16⟩, ⟨0, 752, 8, .var 7⟩, ⟨0, 744, 8, .var 15⟩, ⟨0, 736, 8, .var 14⟩, ⟨0, 728, 8, .var 13⟩, ⟨0, 720, 8, .var 12⟩, ⟨0, 712, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] tabB

def loopW : List Write := pushW ++ [⟨0, 8, 8, .var 3⟩]

def add (a b : Sym) : Sym := .bin .add .W64 a b

/-- The registers of the loop over the chunks. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rsi, .var 50), (.r9, .ptr 2 0), (.r10, .var 51), (.r11, add (.var 51) (.lit 40)), (.rbx, add (.var 51) (.lit 24))]

/-- **A chunk's start.** -/
def cH : Cut2 := L.cut 28 [] none loopR [] loopW [] tabB

def divR : List (Reg64 × Sym) := loopR ++ [(.rdi, .ptr 4 0), (.r8, .var 25), (.r12, .var 24), (.r14, .ptr 3 0)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD (b : Bool) : Cut2 :=
  L.cut (if b then 60 else 41) [] none (divR ++ [(.rax, if b then .un .trunc .W32 (.var 25) else .var 25), (.rdx, .lit 0)]) [] loopW

/-- **After a division.** -/
def cQ (b : Bool) : Cut2 := L.cut (if b then 61 else 42) [] none (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) [] loopW

/-- **The chunk is one of the count's.** -/
def cC : Cut2 := L.cut 46 [] none divR [] loopW

/-- **The chunk's bounds.** -/
def cK : Cut2 := L.cut 68 [] none (loopR ++ [(.rdi, .ptr 4 0), (.r8, .var 52), (.r12, .var 53)]) [] loopW [] tabB

/-- The registers of a chunk's folds. -/
def foldR : List (Reg64 × Sym) :=
  loopR ++ [(.rax, .var 28), (.r8, .var 52), (.r12, .var 53), (.rdi, .var 33), (.r14, .bin .shr .W64 (.var 52) (.lit 3))]

/-- `v` in the four lanes from byte `o` of the frame. -/
def splatW (o : Nat) (v : Sym) : List Write := (List.range 4).map fun j ↦ ⟨0, o + 8 * j, 8, v⟩

/-- `r` in the frame. -/
def rW : List Write := loopW ++ [⟨0, 16, 8, .var 33⟩, ⟨0, 24, 8, .lit 0⟩, ⟨0, 128, 8, .var 31⟩, ⟨0, 136, 8, .var 32⟩, ⟨0, 144, 8, .lit 0⟩, ⟨0, 152, 8, .lit 0⟩]

def xo (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `r`'s limbs and their sums, each in four lanes. -/
def splats : List Write :=
  splatW 416 (.var 31) ++ splatW 160 (.var 32) ++ splatW 384 (.var 33) ++ splatW 352 (xo (.var 32) (.var 31)) ++
    splatW 320 (xo (.var 33) (.var 31)) ++ splatW 288 (xo (.var 33) (.var 32))

/-- The registers of the loop over the blocks of eight pairs. -/
def blockR : List (Reg64 × Sym) := foldR ++ [(.rdx, .var 54), (.rbp, .var 55), (.r13, add (.var 28) (.var 51))]

/-- The block's inputs and outputs, as the code finds them. -/
def blockA : List (Sym × Nat × Int) :=
  [(add (add (.var 28) (.var 51)) (.bin .mul .W64 (.var 55) (.lit 2)), 9, 368), (add (.var 53) (.var 55), 10, 184)]

/-- **A block's start.** -/
def cV : Cut2 := L.cut 105 [(56, 384)] (some (57, 192)) blockR [] (rW ++ splats) blockA tabB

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
def cP : Cut2 :=
  L.cut 283 [(56, 384)] (some (57, 192)) blockR [(.mm11, pV 5 2), (.mm7, pV 4 1), (.mm6, pV 5 0), (.mm5, pV 5 1)]
    (rW ++ splats ++ vecW 544 (pV 0 0) ++ vecW 480 (pV 1 0) ++ vecW 576 (pV 0 1) ++ vecW 448 (pV 1 1) ++ vecW 512 (pV 0 2) ++ vecW 64 (pV 1 2) ++
      vecW 32 (pV 4 0) ++ vecW 96 (pV 4 2) ++
      vecW 608 (xV 0 0) ++ vecW 640 (xV 0 1) ++ vecW 672 (xV 0 2) ++ vecW 256 (xV 4 0) ++ vecW 224 (xV 4 1) ++ vecW 192 (xV 4 2)) blockA tabB

/-- Limb `l` of four outputs from `e`. -/
def oV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ oS (e + j) l

/-- **A block's outputs**, before their store. -/
def cO : Cut2 :=
  L.cut 358 [] (some (57, 192)) blockR [(.mm9, oV 0 0), (.mm8, oV 0 1), (.mm3, oV 0 2), (.mm0, oV 4 0), (.mm2, oV 4 1), (.mm1, oV 4 2)]
    (rW ++ splats) [(add (.var 53) (.var 55), 9, 184)] tabB

/-- **The chunk's last pairs.** -/
def cT : Cut2 := L.cut 393 [] none foldR [] rW [] tabB

/-- **One of the last pairs.** -/
def cS : Cut2 :=
  L.cut 421 [(56, 48)] (some (57, 24))
    (loopR ++ [(.r8, .var 62), (.rdi, .var 63), (.rax, .var 64), (.rdx, .var 65), (.r14, .var 58)])
    [(.mm11, [.var 31, .var 32]), (.mm3, [xo (.var 31) (.var 33), xo (.var 32) (.var 33)]), (.mm4, [.var 33, xo (.var 32) (.var 31)]), (.mm10, tabV)]
    loopW [(add (.var 62) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 40), (add (.var 63) (.bin .mul .W64 (.var 58) (.lit 2)), 9, 24),
      (add (.var 64) (.var 58), 10, 16)] tabB

/-- The low (`h = 0`) or high word of coefficient `l` of the pair's product. -/
def qS (l h : Nat) : Sym := .var (150 + 2 * l + h)

/-- **The pair's product.** -/
def cM : Cut2 :=
  L.cut 447 [] (some (57, 24))
    (loopR ++ [(.r8, .var 62), (.rdi, .var 63), (.rax, .var 64), (.rdx, .var 65), (.r14, .var 58), (.r12, xS 0 2)])
    [(.mm11, [.var 31, .var 32]), (.mm3, [xo (.var 31) (.var 33), xo (.var 32) (.var 33)]), (.mm4, [.var 33, xo (.var 32) (.var 31)]), (.mm10, tabV),
      (.mm0, [xS 0 0, xS 0 1]), (.mm5, [qS 0 0, qS 1 0]), (.mm1, [qS 0 1, qS 1 1]), (.mm2, [qS 2 0, qS 2 1])]
    loopW [(add (.var 64) (.var 58), 9, 16)] tabB

/-- **The next chunk.** -/
def cN : Cut2 := L.cut 21 [] none loopR [] loopW [] tabB

/-- **The epilogue.** -/
def cX : Cut2 := L.cut 475 [] none [(.rsp, .ptr 0 0)] [] pushW

def cuts : List Nat := [21, 28, 41, 42, 46, 60, 61, 68, 105, 283, 358, 393, 421, 447, 475, 485, 490]

end

end ProverX64V3Clmul.Whir.FoldLsb
