module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `fold_lanes`' job: the trampoline's cuts

For each chunk `t` of the claim (`cH`) the code counts the chunks (`cD`, `cQ`), finds the chunk's bounds (`cC`, then `cK` with its eights and its place), and
clears the accumulators by `memset` (to `cM`). For each lane (`cL`) it adds to them, eight words at a time (`cB`), the unreduced products of the lane's words by
its weight; `cI` ends a lane. Then (`cT`) it reduces the accumulators and stores them, eight elements at a time (`cS`). `cN` ends a chunk, `cX` is the epilogue.

The frame (region `0`) is the six pushes, `48` bytes below the return address. The code aligns RSP to `32` bytes below them and takes `24672` bytes: `64` of
locals, which with the return address of its call are the region `loc`, then `64` blocks of `384` bytes of accumulators. A block has for each half `h` of its
eight words and each parity of the word the vectors of the products' limbs `0, 1, 2`, two products of two words in a vector (`slot`). In the prologue (`cR`) all of this is one region.

Ghosts: `18` the reduction's table, `19` `memset`'s GOT slot; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the
length; `26`, `27` the closure and its captures; `28` the two words read of the lanes' vector, `29`, `30` its buffer and length, `31` the vector; `40` the region
`loc`, `41` the accumulators. Then `50` the chunk, `52` the chunk's eights, `53` its place, `54` and `55` the numbers `-64 t` and `4096 t + 32`, `57` the lane's
entry, `59` the entries' end, `62` the number `64 t`; `63` and `64` the block's words and its accumulators, `65` to `67` the end of the blocks, the place of
the lane's words, the block's offset; `68` and `69` the offset of the eight elements and its end, `70` their place; from `100` on the limbs of the eight elements.
-/

namespace ProverX64V3Clmul.Whir.FoldLanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1 tabV4)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 48
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 8), (28, 16), (18, 32), (19, 8)]
  labs := [(".LCPI669_0", 7), (gotLabel "memset", 8)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .var 31⟩, ⟨6, 0, 8, .var 29⟩, ⟨6, 8, 8, .var 30⟩,
    ⟨7, 0, 8, .lit tab0⟩, ⟨7, 8, 8, .lit tab1⟩, ⟨7, 16, 8, .lit tab0⟩, ⟨7, 24, 8, .lit tab1⟩, ⟨8, 0, 8, .label "memset"⟩]
  N := 42

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] []

/-- The bytes of the locals with the return address of a call, and of all the accumulators. -/
def locN : Nat := 72
def accN : Nat := 24576

/-- **After the alignment of RSP**, the region `g` all that the code takes below it. -/
def cR (g : Nat) : Cut2 :=
  L.cutL 9 [] [(g, 24680)] [(.rsp, .ptr 9 24680), (.rbp, .ptr 0 40), (.rsi, .var 4), (.rdx, .var 3), (.rdi, .var 5)] [] pushW [(.var 5, 1, 0)]

/-- The registers of every cut after the prologue, `r` the region `loc`. -/
def spR (r : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr r 8), (.rbp, .ptr 0 40), (.r14, .var 54), (.r15, .var 55)]

/-- The words of every cut after the prologue: the environment and `stop`; in a chunk also the chunk. -/
def loopW (r : Nat) : List Write := pushW ++ [⟨r, 16, 8, .ptr 2 0⟩, ⟨r, 24, 8, .var 3⟩]
def chunkW (r : Nat) : List Write := loopW r ++ [⟨r, 32, 8, .var 50⟩]

/-- The word of a block where the accumulators have the half `p` of the product's limb `l` at word `4 h + v` of the eight. -/
def slot (h l v p : Nat) : Nat := 24 * h + 12 * (v % 2) + 4 * l + 2 * (v / 2) + p

def loc : List (Nat × Nat) := [(40, locN)]

/-- **A chunk's start.** -/
def cH : Cut2 := L.cutL 42 [] loc (spR 9 ++ [(.rsi, .var 50), (.rax, .ptr 2 0)]) [] (loopW 9)

def divR : List (Reg64 × Sym) := spR 9 ++ [(.rsi, .var 50), (.rcx, .ptr 4 0), (.r8, .ptr 3 0), (.rdi, .var 24), (.r12, .var 25)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD (b : Bool) : Cut2 :=
  L.cutL (if b then 61 else 55) [] loc (divR ++ [(.rax, if b then .un .trunc .W32 (.var 25) else .var 25), (.rdx, .lit 0)]) [] (loopW 9)

/-- **After a division.** -/
def cQ (b : Bool) : Cut2 := L.cutL (if b then 62 else 56) [] loc (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) [] (loopW 9)

/-- **The chunk is one of the count's.** -/
def cC : Cut2 := L.cutL 68 [] loc divR [] (chunkW 9)

/-- The registers of a chunk: its eights and its place. -/
def chunkR (r : Nat) : List (Reg64 × Sym) := spR r ++ [(.r12, .var 52), (.r13, .var 53)]

/-- **The chunk's bounds.** -/
def cK : Cut2 := { L.cutL 82 [] (loc ++ [(41, accN)]) (chunkR 9 ++ [(.rcx, .ptr 4 0)]) [] (chunkW 9) with ret := 90 }

/-- **After `memset`.** -/
def cM : Cut2 := L.cutL 90 [] (loc ++ [(41, accN)]) (chunkR 9 ++ [(.rbx, .var 31)]) [] (chunkW 9) [(.var 31, 6, -8)] [alignFact 7 32]

def tab : List (RegMm × List Sym) := [(.mm13, tabV4)]

/-- The registers of the loop over the lanes. -/
def laneR (r : Nat) : List (Reg64 × Sym) :=
  chunkR r ++ [(.rsi, .var 50), (.rax, .var 57), (.rcx, .var 59), (.rdi, .var 62), (.r11, .lit 64)]

/-- **A lane.** -/
def cL : Cut2 := L.cutL 107 [(57, 40)] loc (laneR 10) tab (chunkW 10) [(.var 57, 9, 0)]

/-- **A lane's end.** -/
def cI : Cut2 := L.cutL 103 [] loc (laneR 9) tab (chunkW 9)

/-- The code's way to the block's accumulators, from RSP and the block's offset. -/
def accAt (r : Nat) (x : Sym) : Sym × Nat × Int := (add (.ptr r 8) x, r + 1, -64)

/-- **Eight words of a lane.** -/
def cB : Cut2 :=
  L.cutL 121 [(57, 40), (63, 64)] (loc ++ [(64, 384)]) (laneR 11 ++ [(.rdx, .var 65), (.r10, .var 66), (.r8, .var 67)]) tab (chunkW 11)
    [(.var 57, 9, 0), (.var 66, 10, 32), accAt 11 (.var 67)] [alignFactAt 11 40 16, alignFact 12 32]

/-- **After the lanes.** -/
def cT : Cut2 := L.cutL 173 [] loc (chunkR 9 ++ [(.rsi, .var 50)]) tab (chunkW 9)

/-- **Eight elements.** -/
def cS : Cut2 :=
  L.cutL 182 [] (loc ++ [(64, 384)]) (spR 9 ++ [(.rsi, .var 50), (.r13, .var 53), (.rcx, .var 68), (.rax, .var 69)]) tab (chunkW 9)
    [accAt 9 (.bin .mul .W64 (.var 68) (.lit 2))] [alignFact 10 32]

/-- Limb `l` of output `e`. -/
def oS (e l : Nat) : Sym := .var (100 + 3 * e + l)
def oV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ oS (e + j) l

/-- **Eight elements reduced**, before their store. -/
def cO : Cut2 :=
  L.cutL 255 [] (loc ++ [(70, 192)]) (spR 9 ++ [(.rsi, .var 50), (.r13, .var 53), (.rcx, .var 68), (.rax, .var 69)])
    (tab ++ [(.mm0, oV 0 0), (.mm3, oV 0 1), (.mm5, oV 0 2), (.mm2, oV 4 0), (.mm6, oV 4 1), (.mm4, oV 4 2)]) (chunkW 9)
    [(add (.var 53) (.var 68), 10, 0)]

/-- **The next chunk.** -/
def cN : Cut2 := L.cutL 35 [] loc (spR 9 ++ [(.rsi, .var 50)]) [] (chunkW 9)

/-- **The epilogue.** -/
def cX : Cut2 := L.cutL 291 [] [] [(.rbp, .ptr 0 40)] [] pushW

def cuts : List Nat := [9, 35, 42, 55, 56, 61, 68, 82, 90, 103, 107, 121, 173, 182, 255, 291, 301, 306]

end

end ProverX64V3Clmul.Whir.FoldLanes
