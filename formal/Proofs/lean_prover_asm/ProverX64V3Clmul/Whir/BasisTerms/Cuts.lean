module

public import ProverX64V3Clmul.Whir.ChunkWalk.Kit
public import ProverX64V3Clmul.Whir.Kernels.Fold
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `Terms::lift`'s blocks: the trampoline's cuts

A cut is a place in the code with what the registers, the vectors and the frame hold there; its words are in terms of ghosts.

- The same for the whole job: `18` the reduction table, `19` the address of `memset`'s entry, `20` to `22` the closure's chain, `23` the buffer, `24` the width, `25` the length,
  `26` to `32` what the closure holds, `33` the terms, `34` the weights' vector, `35` the rings' vector, `36` the patterns, `37` their number, `38` and `39` the weights, `40` the
  rings, `41` their number, `42` the locals.
- A block: `50` its number, `51` and `52` its offset, up and down, `53` its place, `43` its length.
- The patterns on eight elements: `54` their place, `55` the eight, `56` the end, `57` the pattern, `58` and `44` its weight's place, `59` its entry, `62` its table's row, `63` the
  patterns left, `100` to `147` the sums before the reduction, `200` to `223` after it.
- A ring: `63` its entry, `64` the entries' end, `65` to `69` the entry's parts, `70` and `71` the low factor, `72` and `73` the high factor, `74` and `75` the byte tables, `76` its
  start, `78` and `79` the part of the block in its window, `80` to `83` that part's places and length, `84` the elements done.
- A segment, the part of one row of the high factor: `47` its place, `60`, `61` and then `48`, `49` its row and place in the row, `85` its length, `86` its end, `87` to `89` the high
  factor's entry, `90` its blocks of `64`, `91` to `96` the block's number, places and length.
- A block of `64` elements: `101` to `111` the products, `112` to `118` the split of the rows, `119` to `125` the look-ups, `126` to `131` the additions.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (tab0 tab1 tabV4)

@[expose] public section

/-- **What every cut has.** -/
def L : Lay where
  F := 48
  ro := [(20, 8), (21, 16), (22, 24), (26, 8), (27, 40), (28, 16), (29, 16), (30, 8), (31, 16), (32, 8), (18, 32), (19, 8)]
  labs := [(".LCPI668_0", 11), (gotLabel "memset", 12)]
  words := [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 23⟩, ⟨3, 8, 8, .var 24⟩, ⟨3, 16, 8, .var 25⟩, ⟨4, 0, 8, .ptr 5 0⟩,
    ⟨5, 0, 8, .var 33⟩, ⟨5, 8, 8, .var 34⟩, ⟨5, 16, 8, .ptr 8 0⟩, ⟨5, 24, 8, .var 35⟩, ⟨5, 32, 8, .ptr 10 0⟩, ⟨6, 0, 8, .var 36⟩, ⟨6, 8, 8, .var 37⟩,
    ⟨7, 0, 8, .var 38⟩, ⟨7, 8, 8, .var 39⟩, ⟨8, 0, 8, .var 37⟩, ⟨9, 0, 8, .var 40⟩, ⟨9, 8, 8, .var 41⟩, ⟨10, 0, 8, .lit 1024⟩,
    ⟨11, 0, 8, .lit tab0⟩, ⟨11, 8, 8, .lit tab1⟩, ⟨11, 16, 8, .lit tab0⟩, ⟨11, 24, 8, .lit tab1⟩, ⟨12, 0, 8, .label "memset"⟩]
  N := 43

/-- The caller's registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- **The entry.** -/
def cE : Cut2 := L.entry [(.var 5, 1, 0)] []

/-- The bytes that the code takes below its pushes, with the return address of a call; those of them that hold single words. -/
def allN : Nat := 6064
def locN : Nat := 1448
def loc : List (Nat × Nat) := [(42, locN)]

/-- **After the pushes**, the region `g` all that the code takes below them. -/
def cR (g : Nat) : Cut2 := L.cutL 7 [] [(g, allN)] [(.rsp, .ptr 13 allN), (.rsi, .var 4), (.rdx, .var 3), (.rdi, .var 5)] [] pushW [(.var 5, 1, 0)]

/-- The word at `o(%rsp)`, the locals the region `r`. -/
def at_ (r o : Nat) (v : Sym) : Write := ⟨r, o + 8, 8, v⟩

/-- The words of every cut after the prologue, and those of a block. -/
def loopW (r : Nat) : List Write := pushW ++ [at_ r 416 (.ptr 2 0), at_ r 424 (.var 3), at_ r 144 (.var 51), at_ r 128 (.var 52)]
def blockW (r : Nat) : List Write := loopW r ++ [at_ r 56 (.var 50)]
/-- The stack pointer, `8` bytes into the locals. -/
def spR (r : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr r 8)]

/-- **A block's start.** -/
def cH : Cut2 := L.cutL 20 [] loc (spR 13 ++ [(.rsi, .var 50), (.r8, .ptr 2 0)]) [] (loopW 13)

def divR : List (Reg64 × Sym) := spR 13 ++ [(.rsi, .ptr 4 0), (.rcx, .ptr 3 0), (.rdi, .var 24), (.r8, .var 25)]

/-- **Before a division** of the length by the width, of 64 or 32 bits; and after it. -/
def cD (b : Bool) : Cut2 :=
  L.cutL (if b then 39 else 34) [] loc (divR ++ [(.rax, .var 25), (.rdx, .lit 0)]) [] (blockW 13)
def cQ (b : Bool) : Cut2 := L.cutL (if b then 40 else 35) [] loc (divR ++ [(.rax, .var 60), (.rdx, .var 61)]) [] (blockW 13)

/-- **The block is one of the count's.** -/
def cC : Cut2 := L.cutL 46 [] loc (divR ++ [(.rdx, .var 50)]) [] (blockW 13)

/-! ## The patterns -/

/-- The words of a block once its bounds are known: its length and its place. -/
def placeW (r : Nat) : List Write := blockW r ++ [at_ r 32 (.var 43), at_ r 40 (.var 53)]
def patW (r : Nat) : List Write := placeW r ++ [at_ r 104 (.var 56), at_ r 112 (.var 33), at_ r 120 (.ptr 8 0), at_ r 1056 (.ptr 5 0)]

/-- **Eight elements.** -/
def cT : Cut2 := L.cutL 98 [] loc (spR 13 ++ [(.rdx, .var 50), (.r14, .var 54), (.rdi, .var 55), (.rbx, .var 34)]) [] (patW 13) [(.var 34, 7, -8), (.var 33, 6, -56)]

/-- The registers while a live pattern is looked for. -/
def findR : List (Reg64 × Sym) :=
  [(.r14, .var 54), (.rax, add (.var 54) (.lit 192)), (.rdi, .var 55), (.rdx, add (.var 55) (.lit 1)), (.r13, .var 36), (.rbp, .var 37), (.rbx, .var 34)]

/-- **Pattern `i` is next**, no live one found. -/
def cF : Cut2 := L.cutL 125 [] (loc ++ [(54, 192)]) (spR 13 ++ findR ++ [(.r8, .var 57), (.r9, .var 58), (.r15, .var 59), (.rsi, .var 44)]) [] (patW 13) [(.var 54, 14, 0)]

/-- **Pattern `i`'s weight** is looked at, a region of its own. -/
def cG : Cut2 :=
  L.cutL 128 [(45, 24), (46, 16)] (loc ++ [(54, 192)]) (spR 15 ++ findR ++ [(.r8, .var 57), (.r9, .var 58), (.r15, .var 59), (.rsi, .var 44)]) [] (patW 15)
    [(.var 54, 16, 0), (.var 58, 13, -24), (.var 44, 13, 24)]

/-- The place of the eight entries `k` in the pattern's table, as the code computes it. -/
def tabX : Sym := add (.load 14 0 8) (shl (x3 (.var 55)) 6)

/-- **Pattern `i` is live.** -/
def cP : Cut2 :=
  L.cutL 142 [(45, 24), (46, 16), (62, 192)] (loc ++ [(54, 192)])
    (spR 16 ++ findR ++ [(.rcx, .var 57), (.r8, add (.var 57) (.lit 1)), (.r10, .var 47), (.r11, .var 59), (.r12, .var 44)]) [] (patW 16)
    [(.var 54, 17, 0), (.var 47, 13, 0), (add (.var 36) (mul (.var 57) 120), 14, -56), (tabX, 15, 0)] [alignFact 15 32]

/-- The half `h` of the unreduced limb `l` of element `e` of the eight; its reduction. -/
def uS (e l h : Nat) : Sym := .var (100 + 6 * e + 2 * l + h)
/-- A vector of the sums: the two halves of the limb `l` of the elements `e` and `e + 2`. -/
def uV (e l : Nat) : List Sym := [uS e l 0, uS e l 1, uS (e + 2) l 0, uS (e + 2) l 1]
/-- Limb `l` of the sum for element `e` of the eight, reduced. -/
def oS (e l : Nat) : Sym := .var (200 + 3 * e + l)
def oV (e l : Nat) : List Sym := (List.range 4).map fun j ↦ oS (e + j) l

/-- Four words at `o(%rsp)`. -/
def at4 (r o : Nat) : List Sym → List Write
  | [] => []
  | v :: vs => at_ r o v :: at4 r (o + 8) vs

/-- **The unreduced sums**: where the code has them. -/
def sumR : List (RegMm × List Sym) := [(.mm15, uV 0 2), (.mm6, uV 4 2), (.mm7, uV 5 1), (.mm5, uV 5 0), (.mm1, uV 5 2)]
def sumW (r : Nat) : List Write :=
  at4 r 176 (uV 0 0) ++ at4 r 384 (uV 0 1) ++ at4 r 352 (uV 1 0) ++ at4 r 320 (uV 1 1) ++ at4 r 288 (uV 1 2) ++ at4 r 256 (uV 4 0) ++ at4 r 672 (uV 4 1)
def tab8 : List (RegMm × List Sym) := [(.mm8, tabV4)]

/-- The registers of the eight. -/
def eightR : List (Reg64 × Sym) := [(.r14, .var 54), (.rax, add (.var 54) (.lit 192)), (.rdi, .var 55), (.rdx, add (.var 55) (.lit 1)), (.rbx, .var 34)]
def tabO : List (Reg64 × Sym) := [(.r13, shl (x3 (.var 55)) 6)]

/-- **The first live pattern is in the sums.** -/
def cA : Cut2 :=
  L.cutL 223 [] loc (spR 13 ++ eightR ++ tabO ++ [(.rbp, .var 37), (.rcx, .var 57), (.r8, add (.var 57) (.lit 1)), (.r11, .var 59), (.r12, .var 44)]) sumR (patW 13 ++ sumW 13)
    [] [alignFact 11 32]

/-- The registers of the loop over the patterns after it. -/
def nextR : List (Reg64 × Sym) := eightR ++ tabO ++ [(.rcx, .var 63), (.r11, .var 59), (.r12, .var 44)]

/-- **A later pattern's weight.** -/
def cJ : Cut2 := L.cutL 452 [(45, 24), (46, 16)] loc (spR 15 ++ nextR) (tab8 ++ sumR) (patW 15 ++ sumW 15) [(.var 44, 13, 0)]

/-- **It is live.** -/
def cM : Cut2 :=
  L.cutL 327 [(45, 24), (46, 16), (62, 192)] loc (spR 16 ++ nextR) (tab8 ++ sumR) (patW 16 ++ sumW 16)
    [(.var 44, 13, 0), (.var 59, 14, 8), (tabX, 15, 0)] [alignFact 15 32, alignFact 11 32]

/-- **A later pattern is done.** -/
def cK : Cut2 := L.cutL 447 [] loc (spR 13 ++ nextR) (tab8 ++ sumR) (patW 13 ++ sumW 13)

/-- **All patterns are in the sums.** -/
def cV : Cut2 := L.cutL 226 [] loc (spR 13 ++ eightR) (tab8 ++ sumR) (patW 13 ++ sumW 13)

/-- **The eight elements are reduced.** -/
def cO : Cut2 :=
  L.cutL 294 [] (loc ++ [(54, 192)]) (spR 13 ++ eightR)
    [(.mm8, oV 0 0), (.mm6, oV 0 1), (.mm3, oV 0 2), (.mm0, oV 4 0), (.mm7, oV 4 1), (.mm9, oV 4 2)] (patW 13) [(.var 54, 14, 0)]

/-! ## The rings -/

/-- The words of a block while its rings are added. -/
def ringW (r : Nat) : List Write := placeW r ++ [at_ r 136 (add (.var 50) (.lit 1))]
def ringsW (r : Nat) : List Write := ringW r ++ [at_ r 440 (.var 64), at_ r 448 (.ptr 10 0), at_ r 432 (.var 134)]

/-- **After the patterns.** -/
def cW : Cut2 := L.cutL 470 [] loc (spR 13 ++ [(.rdi, .ptr 5 0), (.rdx, .var 50)]) [] (placeW 13) [(.var 35, 9, -8)]

/-- The words that the code reads of a ring's entry, and their places. -/
def entryX : List (Nat × Nat) := [(65, 16), (66, 16), (67, 16), (68, 16), (69, 16)]
def entryA (r : Nat) : List (Sym × Nat × Int) :=
  [(add (.var 63) (.lit 8), r, 0), (add (.var 63) (.lit 16), r, 8), (add (.var 63) (.lit 32), r + 1, 0), (add (.var 63) (.lit 40), r + 1, 8), (add (.var 63) (.lit 56), r + 2, 0),
    (add (.var 63) (.lit 64), r + 2, 8), (add (.var 63) (.lit 112), r + 3, 0), (add (.var 63) (.lit 120), r + 3, 8), (add (.var 63) (.lit 160), r + 4, 0),
    (add (.var 63) (.lit 168), r + 4, 8)]

/-- **A ring.** -/
def cY : Cut2 := L.cutL 494 entryX loc (spR 18 ++ [(.rsi, .var 63), (.rdx, .var 50)]) [] (ringsW 18) (entryA 13)

/-- **The ring's window meets the block.** -/
def cB : Cut2 :=
  L.cutL 512 entryX loc (spR 18 ++ [(.rcx, .bin .mul .W64 (.lit 1024) (.var 50)), (.rdx, .var 76), (.rsi, .var 79), (.r8, .var 78), (.r13, .lit 1024)]) []
    (ringsW 18 ++ [at_ 18 48 (.var 63)]) (entryA 13)

/-- The words that the ring's segments use: its place, its lengths, and the places of its tables. -/
def segW (r : Nat) : List Write :=
  ringsW r ++ [at_ r 48 (.var 63), at_ r 504 (.var 80), at_ r 472 (.var 81), at_ r 464 (.var 82), at_ r 488 (.var 83), at_ r 480 (.var 71), at_ r 152 (.var 73), at_ r 456 (.var 70), at_ r 496 (.var 72),
    at_ r 528 (.var 132), at_ r 520 (.var 133), at_ r 384 (.var 74), at_ r 664 (.var 75)] ++
  [(656, 1), (896, 2), (864, 3), (832, 4), (800, 5), (704, 6), (352, 7), (320, 8), (288, 9), (768, 10), (256, 11), (736, 12), (648, 13), (640, 14), (632, 15)].map
    (fun p ↦ at_ r p.1 (add (.var 74) (.lit (6216 * p.2)))) ++
  [(624, 1), (616, 2), (608, 3), (600, 4), (592, 5), (584, 6), (576, 7)].map fun p ↦ at_ r p.1 (add (.var 75) (.lit (6216 * p.2)))

/-- **A segment**: what is left of the ring's window, up to the end of a row of the low factor. -/
def cS : Cut2 := L.cutL 614 [] loc (spR 13 ++ [(.r13, .var 84), (.r14, .var 83), (.r11, .var 71)]) [] (segW 13)

/-- The registers of the segments' loop: the elements done, the elements of the window, the low factor's length. -/
def segR : List (Reg64 × Sym) := [(.r13, .var 84), (.r14, .var 83), (.r11, .var 71)]

/-- **Before the division** of the segment's place by the low factor's length, and after it. -/
def cSD (b : Bool) : Cut2 :=
  L.cutL (if b then 627 else 622) [] loc (spR 13 ++ segR ++ [(.rax, .var 47), (.rdx, .lit 0)]) [] (segW 13)
def cSQ (b : Bool) : Cut2 := L.cutL (if b then 628 else 623) [] loc (spR 13 ++ segR ++ [(.rax, .var 60), (.rdx, .var 61)]) [] (segW 13)

/-- **The segment's row and its place in it.** -/
def cSC : Cut2 :=
  L.cutL 629 [(45, 24)] loc (spR 14 ++ segR ++ [(.rax, .var 48), (.rdx, .var 49)]) [] (segW 14) [(add (.var 72) (mul (x3 (.var 48)) 8), 13, 0)]

/-- The words of a segment: its length, its end, and the last limb of its factor. -/
def rowW (r : Nat) : List Write := segW r ++ [at_ r 64 (.var 85), at_ r 512 (.var 86), at_ r 176 (.var 89)]
/-- What the calls of `memset` keep. -/
def callR : List (Reg64 × Sym) := [(.r13, .var 84), (.r14, .var 88), (.r15, .var 87), (.rbx, .var 49)]

/-- **Before the calls of `memset`** that clear the segment's arrays; then after each of the three. -/
def cC0 : Cut2 := { L.cutL 653 [] loc (spR 13 ++ callR) [] (rowW 13) with ret := 659 }
def cC1 : Cut2 := { L.cutL 659 [] loc (spR 13 ++ callR ++ [(.r12, .label "memset")]) [] (rowW 13) with ret := 663 }
def cC2 : Cut2 := { L.cutL 663 [] loc (spR 13 ++ callR ++ [(.r12, .label "memset")]) [] (rowW 13) with ret := 667 }
def cC3 : Cut2 := L.cutL 667 [] loc (spR 13 ++ callR) [] (rowW 13) [] [alignFact 11 32]

/-- The code clears the last array itself, a part of the region now. -/
def cC5 : Cut2 := L.cutL 668 [] [(42, 1960)] (spR 13 ++ callR) [(.mm10, tabV4)] (rowW 13) [] [alignFact 11 32, alignFactAt 13 248 16, alignFactAt 13 232 16, alignFactAt 13 216 16]

/-- A word in the low half of each lane of a vector. -/
def lowV (v : Sym) : List Sym := [v, .lit 0, v, .lit 0]

/-- The words of a segment's blocks: their number, the places of the segment in the output and in the low factor, and the factor's vectors. -/
def blksW (r : Nat) : List Write :=
  segW r ++ [at_ r 64 (.var 85), at_ r 512 (.var 86), at_ r 552 (.var 90), at_ r 560 (.var 91), at_ r 568 (.var 92)] ++
  at4 r 1056 (lowV (.var 87)) ++ at4 r 1376 (lowV (.var 88)) ++ at4 r 1344 (lowV (.var 89)) ++ at4 r 1312 (lowV (xo (.var 88) (.var 87))) ++ at4 r 1280 (lowV (xo (.var 89) (.var 87))) ++
  at4 r 1408 (lowV (xo (.var 89) (.var 88)))
/-- The high factor's entry in the vectors, and the reduction table. -/
def facV : List (RegMm × List Sym) :=
  [(.mm10, tabV4), (.mm12, lowV (.var 88)), (.mm13, lowV (.var 89)), (.mm14, lowV (xo (.var 88) (.var 87))), (.mm15, lowV (xo (.var 89) (.var 87)))]

/-- **Up to `64` elements of the segment.** -/
def cBk : Cut2 := L.cutL 736 [] loc (spR 13 ++ [(.rdi, .var 93), (.rbx, .var 94), (.r14, .var 95)]) facV (blksW 13)

/-- The words of a block of `64`: its number, its elements, what is left of the segment. -/
def blkW (r : Nat) : List Write := blksW r ++ [at_ r 88 (.var 93), at_ r 96 (.var 135), at_ r 16 (.var 96), at_ r 24 (.var 110), at_ r 168 (.var 97)]
/-- The registers of a block of `64`. -/
def blkR : List (Reg64 × Sym) :=
  [(.rax, .var 101), (.rbx, .var 94), (.rcx, .var 102), (.rdx, .var 103), (.rsi, .var 104), (.r8, .var 106), (.r12, .var 85), (.r14, .var 95), (.r15, .var 109)]

/-- **Four products of the low factor**: the four elements, and the place of the products in the array of rows. -/
def cG4 : Cut2 :=
  L.cutL 787 [(107, 96)] (loc ++ [(111, 96)]) (spR 14 ++ blkR ++ [(.rdi, .var 105), (.r9, .var 107), (.r10, .var 108)]) facV (blkW 14)
    [(.var 107, 13, 0), (add (.ptr 14 8) (.var 108), 15, -1960)] [alignFact 11 32]

/-- **The four products are reduced**, before their store. -/
def cG5 : Cut2 :=
  L.cutL 867 [(107, 96)] (loc ++ [(111, 96)]) (spR 14 ++ blkR ++ [(.rdi, .var 105), (.r9, .var 107), (.r10, .var 108), (.r11, add (.var 108) (.lit 96))])
    (facV ++ [(.mm2, [oS 0 0, oS 0 1, oS 1 0, oS 1 1]), (.mm1, [oS 2 0, oS 2 1, oS 3 0, oS 3 1]), (.mm5, [oS 0 2, .var 220, oS 1 2, .var 221]), (.mm0, [oS 2 2, .var 222, oS 3 2, .var 223])])
    (blkW 14) [(.var 107, 13, 0), (add (.ptr 14 8) (.var 108), 15, -1960)]

/-- **After the products.** -/
def cF7 : Cut2 := L.cutL 883 [] loc (spR 13 ++ blkR) facV (blkW 13)

/-- What is saved besides over the fold of the rows. -/
def foldW (r : Nat) : List Write := blkW r ++ [at_ r 72 (.var 109), at_ r 80 (.var 94)]

/-- **Two rows are split** into their first `16` bytes and their last `8`. -/
def c63 : Cut2 :=
  L.cutL 1087 [] (loc ++ [(122, 48), (123, 32), (124, 16)])
    (spR 13 ++ [(.rax, .var 101), (.rbx, .var 118), (.rcx, .var 112), (.rdx, .var 117), (.rsi, .var 113), (.rdi, .var 114), (.r9, .var 116), (.r10, .var 115), (.r14, .var 95)])
    facV (foldW 13) [(.var 113, 14, 40), (.var 114, 15, 16), (add (.ptr 13 8) (mul (.var 112) 8), 16, -1440)]

/-- The places of the byte tables, in the regions `r` and `r + 1`. -/
def tablesA (r : Nat) : List (Sym × Nat × Int) :=
  (.var 74, r, 0) :: (.var 75, r + 1, 0) :: ((List.range 15).map fun j ↦ (add (.var 74) (.lit (6216 * (j + 1))), r, ((6216 * (j + 1) : Nat) : Int))) ++
    (List.range 7).map fun j ↦ (add (.var 75) (.lit (6216 * (j + 1))), r + 1, ((6216 * (j + 1) : Nat) : Int))

/-- What is saved while the rows are looked up. -/
def lookW (r : Nat) : List Write :=
  blksW r ++ [at_ r 88 (.var 93), at_ r 96 (.var 125), at_ r 16 (.var 96), at_ r 168 (.var 97), at_ r 72 (.var 109), at_ r 80 (.var 94)]
def lookW' (r : Nat) : List Write := lookW r ++ [at_ r 536 (.var 117), at_ r 544 (.var 116), at_ r 24 (.var 118), at_ r 160 (.var 95)]

/-- Three times byte `j` of the region `r`: the index of a table's entry, in words. -/
def byteS (r j : Nat) : Sym := .un (.zext .W8) .W32 (.load r j 1)
def idxS (r j : Nat) : Sym := x3 (byteS r j)
def idxB (r : Nat) : List (Sym × Nat) := ((List.range 16).map fun j ↦ (idxS r j, 766)) ++ (List.range 8).map fun j ↦ (idxS (r + 1) j, 766)

/-- **A row's value**: `24` bytes, a table each. -/
def c69 : Cut2 :=
  L.cutL 1127 [(74, 99456), (75, 49728)] (loc ++ [(123, 16), (124, 8), (122, 24)]) (spR 15 ++ [(.rsi, .var 119), (.rax, .var 120), (.r15, .var 121)]) facV (lookW' 15)
    (tablesA 13 ++ [(.var 120, 16, 15), (.var 121, 18, 16), (add (.ptr 15 8) (mul (.var 119) 8), 17, -1440)]) (idxB 16)

/-- **The rows of a block of `32` are looked up**, before the call of `memset`. -/
def c72 : Cut2 := { L.cutL 1367 [] loc (spR 13 ++ [(.rbx, .var 97)]) [] (lookW' 13) with ret := 1373 }

/-- **After the call of `memset`** on what the block does not fill of its values. -/
def cC4 : Cut2 := L.cutL 1373 [] loc (spR 13 ++ [(.rbx, .var 97)]) [] (lookW' 13) [] [alignFact 11 32]

/-- The registers of the additions. -/
def outR : List (Reg64 × Sym) := [(.rdi, .var 93), (.r14, .var 95), (.rbx, .var 94), (.r8, .var 109), (.r9, .var 130), (.rcx, .var 131)]

/-- **The values are complete.** -/
def c91 : Cut2 := L.cutL 1391 [] loc (spR 13 ++ outR) facV (lookW 13)

/-- **Eight values** are added to eight elements of the block. -/
def c74 : Cut2 :=
  L.cutL 1397 [] (loc ++ [(129, 192), (128, 192)]) (spR 13 ++ outR ++ [(.rsi, .var 126), (.rdx, .var 127)]) facV (lookW 13)
    [(add (.ptr 13 8) (.var 126), 14, -3496), (add (.var 93) (.var 126), 15, 160)]

/-- **The `64` are added.** -/
def c19 : Cut2 := L.cutL 1419 [] loc (spR 13 ++ outR) facV (lookW 13)

/-- **A ring is done.** -/
def cZ : Cut2 := L.cutL 488 [] loc (spR 13) [] (ringsW 13 ++ [at_ 13 48 (.var 63)])

/-- **The next block.** -/
def cN : Cut2 := L.cutL 1463 [] loc (spR 13) [] (ringW 13)

/-- **The epilogue.** -/
def cX : Cut2 := L.cutL 1472 [] [(42, allN)] [(.rsp, .ptr 13 8)] [] pushW
/-- **The same** once the locals are given back, the stack pointer a ghost. -/
def cX' : Cut2 := L.cutL 1474 [] [] [(.rsp, .var 48)] [] pushW [(.var 48, 0, 0)]
/-- The same place, the stack pointer named by the frame's region. -/
def cL : Cut2 := L.cutL 1474 [] [] [(.rsp, .ptr 0 0)] [] pushW

def cuts : List Nat := [7, 20, 34, 35, 39, 40, 46, 98, 125, 128, 142, 223, 226, 294, 327, 447, 452, 461, 470, 488, 494, 512, 614, 622, 623, 627, 628, 629, 653, 659, 663, 667, 668, 736, 787, 867, 883, 889, 1054, 1077, 1087, 1103, 1127, 1367, 1373, 1391, 1397, 1419, 1426, 1463,
  1472, 1474, 1482, 1490, 1496, 1503, 1509, 1514, 1521, 1526, 1532, 1538, 1544, 1548, 1552]

end

end ProverX64V3Clmul.Whir.BasisTerms
