module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `Terms::lift`'s pattern weights: the trampoline's cuts

For each block `h` of the claim (`cH`) the code counts the chunks (`cD`, `cQ`) and finds the chunk's bounds (`cC`, then `cK` with its length and its place). It
goes over the patterns (`cP`). A pattern without claims gives `0`. Else the code finds the first claim (`cB`, `cC1`), its product (`cM1`), then each later
claim (`cL`, `cC2`) and its product with the sum so far (`cM2`). `cW` stores the sum, `cN` ends a block, `cX` is the epilogue.

The frame (region `0`) has `104` bytes below the return address: `56` of locals and six pushes. Its locals: the `Terms` (`0`), the block (`8`), the chunk's place
(`16`), the environment (`24`), `stop` (`32`), the patterns (`40`), the chunk's length (`48`).

Ghosts: `18` the product's table; `20` to `22` the environment, its `e` and the view; `23` to `25` the buffer, the width, the length; `26`, `27` the closure and its
captures; `28` the `Terms`; `31`, `32` `gamma` and its length, `33`, `34` the patterns, `35`, `36` the row `a`; `37`, `38`
`lane_vars` and `low_vars`. Then `50` the block, `52` the chunk's length, `53` its place, `54` the pattern, `55` its two words, `56` the number of patterns as the code has it, `57` its
element; `58`, `59` the number of its claims and their place, `60` the claim's place, `61` the claim, `62` and `63` its entries of `a` and of `gamma`, `65`
and `66` the number `k` and `2^k` of blocks, `67` the block's place in `gamma`, `68` the claim's index, `70` to `72` the sum, `73` the block three times; from
`150` on the product's coefficients.
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1 tabV)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 104
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 24), (28, 136), (18, 16)]
  labs := [(".LCPI667_0", 7)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩, ⟨5, 8, 8, .var 35⟩, ⟨5, 16, 8, .var 36⟩, ⟨6, 8, 8, .var 31⟩, ⟨6, 16, 8, .var 32⟩, ⟨6, 56, 8, .var 33⟩,
    ⟨6, 64, 8, .var 34⟩, ⟨6, 120, 8, .var 37⟩, ⟨6, 128, 8, .var 38⟩, ⟨7, 0, 8, .lit tab0⟩, ⟨7, 8, 8, .lit tab1⟩]
  N := 39

/-- The alignment that the aligned load asks of the table. -/
def tabB : List (Sym × Nat) := [alignFact 7 16]

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 104, 8, .var 16⟩, ⟨0, 96, 8, .var 7⟩, ⟨0, 88, 8, .var 15⟩, ⟨0, 80, 8, .var 14⟩, ⟨0, 72, 8, .var 13⟩, ⟨0, 64, 8, .var 12⟩, ⟨0, 56, 8, .var 1⟩]

def cE : Cut2 := L.entry [(.var 5, 1, 0)] tabB

def loopW : List Write := pushW ++ [⟨0, 24, 8, .ptr 2 0⟩, ⟨0, 32, 8, .var 3⟩]
def tab : List (RegMm × List Sym) := [(.mm0, tabV)]

/-- **A block's start.** -/
def cH : Cut2 := L.cut 22 [] none [(.rsp, .ptr 0 0), (.rsi, .var 50), (.rax, .ptr 2 0)] tab loopW

def divR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rsi, .var 50), (.rcx, .ptr 4 0), (.r8, .ptr 3 0), (.rdi, .var 24), (.r9, .var 25)]

/-- **Before a division** of the length by the width, of 64 or 32 bits. -/
def cD (b : Bool) : Cut2 :=
  L.cut (if b then 41 else 35) [] none (divR ++ [(.rax, if b then .un .trunc .W32 (.var 25) else .var 25), (.rdx, .lit 0)]) tab loopW

/-- **After a division.** -/
def cQ (b : Bool) : Cut2 := L.cut (if b then 42 else 36) [] none (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) tab loopW

def chunkW : List Write := loopW ++ [⟨0, 8, 8, .var 50⟩]

/-- **The chunk is one of the count's.** -/
def cC : Cut2 := L.cut 48 [] none divR tab chunkW

/-- The chunk's place, in the frame. -/
def placeW : List Write := chunkW ++ [⟨0, 16, 8, .var 53⟩]

/-- **The chunk's bounds.** -/
def cK : Cut2 := L.cut 63 [] none [(.rsp, .ptr 0 0), (.rcx, .ptr 4 0), (.r9, .var 52)] tab placeW

/-- The registers and the words of the loop over the patterns. -/
def patR : List (Reg64 × Sym) := [(.rsp, .ptr 0 0), (.rcx, .var 54), (.rbp, .var 35), (.rax, .var 36)]
def patW : List Write := placeW ++ [⟨0, 0, 8, .ptr 6 0⟩, ⟨0, 40, 8, .var 33⟩, ⟨0, 48, 8, .var 56⟩]

/-- **A pattern.** -/
def cP : Cut2 := L.cut 94 [(55, 16)] none (patR ++ [(.rsi, .var 33)]) tab patW [(add (.var 33) (.bin .mul .W64 (.var 54) (.lit 120)), 8, -32)]

/-- **Its first claim**, by its place. -/
def cB : Cut2 := L.cut 100 [(60, 8)] none (patR ++ [(.rbx, .var 58), (.r14, .var 59)]) tab patW [(.var 59, 8, 0)]

/-- The code's shift and the number of blocks. -/
def kS : Sym := .bin .and .W32 (.bin .sub .W32 (.un (.bytes 0 4) .W64 (.var 37)) (.un (.bytes 0 4) .W64 (.var 38))) (.lit 63)
def nS : Sym := .bin .shl .W64 (.lit 1) kS

/-- The code's ways to the claim's entries of `a` and of `gamma`. -/
def aAt : Sym × Nat × Int := (add (.var 35) (mul (x3 (.var 61)) 8), 8, 0)
def gAt : Sym × Nat × Int :=
  (add (add (.var 31) (mul (x3 (.bin .shl .W64 (.var 61) kS)) 8)) (mul (x3 (.var 50)) 8), 9, 0)
def hAt : Sym × Nat × Int := (add (.var 67) (mul (x3 (.bin .shl .W64 (.var 61) (.var 65))) 8), 9, 0)

/-- **The first claim.** -/
def cC1 : Cut2 :=
  L.cut 101 [(62, 24), (63, 24)] none (patR ++ [(.rbx, .var 58), (.r14, .var 59), (.rdi, .var 61)]) tab patW [aAt, gAt]

/-- The low (`h = 0`) or high word of coefficient `l` of the product. -/
def qS (l h : Nat) : Sym := .var (150 + 2 * l + h)

/-- What the loop over the claims keeps. -/
def claimR : List (Reg64 × Sym) :=
  patR ++ [(.rbx, .var 58), (.r14, .var 59), (.r15, .var 65), (.r8, .var 66), (.rdx, .var 32)]

/-- **The first claim's product.** -/
def cM1 : Cut2 :=
  L.cut 153 [] none (claimR ++ [(.rsi, .var 31), (.rdi, .var 73)])
    (tab ++ [(.mm4, [qS 0 0, qS 0 1]), (.mm3, [qS 1 0, qS 1 1]), (.mm2, [qS 2 0, qS 2 1])]) patW

/-- **A later claim**, by its place. -/
def cL : Cut2 :=
  L.cut 184 [(60, 8)] none (claimR ++ [(.rsi, .var 67), (.r13, .var 68), (.r9, .var 72)]) (tab ++ [(.mm1, [.var 70, .var 71])]) patW
    [(add (.var 59) (.bin .mul .W64 (.var 68) (.lit 8)), 8, 0)]

/-- **A later claim.** -/
def cC2 : Cut2 :=
  L.cut 186 [(62, 24), (63, 24)] none (claimR ++ [(.rsi, .var 67), (.r13, .var 68), (.r9, .var 72), (.rdi, .var 61)]) (tab ++ [(.mm1, [.var 70, .var 71])]) patW
    [aAt, hAt]

/-- **Its product**, with the sum so far. -/
def cM2 : Cut2 :=
  L.cut 224 [] none (claimR ++ [(.rsi, .var 67), (.r13, .var 68), (.r9, .var 72)])
    (tab ++ [(.mm1, [.var 70, .var 71]), (.mm5, [qS 0 0, qS 0 1]), (.mm4, [qS 1 0, qS 1 1]), (.mm2, [qS 2 0, qS 2 1])]) patW

/-- **The pattern's sum**, before its store. -/
def cW : Cut2 :=
  L.cut 84 [] (some (57, 24)) (patR ++ [(.rdi, .var 72)]) (tab ++ [(.mm1, [.var 70, .var 71])]) patW
    [(add (.var 53) (mul (x3 (.var 54)) 8), 8, 0)]

/-- **The next block.** -/
def cN : Cut2 := L.cut 16 [] none [(.rsp, .ptr 0 0)] tab chunkW

/-- **The epilogue.** -/
def cX : Cut2 := L.cut 253 [] none [(.rsp, .ptr 0 0)] [] pushW

def cuts : List Nat := [16, 22, 35, 36, 41, 48, 63, 84, 94, 100, 101, 153, 184, 186, 224, 253, 262, 268, 273, 277, 282]

end

end ProverX64V3Clmul.Whir.LiftPatterns
