module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverAsm.Commit.X64.RunLayers.Learn

/-!
# `rows_and_sums`' claim closure in `step_sumcheck` (`Closure1`): its cuts (x86-64)

The frame and the regions `0` to `10` are `Closure12`'s (`Cuts12`), with a frame of `544` bytes and `16` bytes of captures. Then:
- from `c23` on: `11` the length and the buffer of `pairs`; `12` the fold's challenge `c`;
- in a pair's code (`c164` to `c774`), `13` the four rows of `pairs`, `14` the two rows written; in the last single row's (`c813` to `c1028`), two and one.

The cuts: `entry`; `c14` (`__tls_get_addr` returned, `10` the worker's number); `c23` (the slot found); `c45` (it is full); `c78`, `c89` (the end and
the start of a chunk); `c102`, `c103`, `c123`, `c124` (the chunks' count); `c150` (a pair's start); `c164` to `c681` (its code); `c774` (its end);
`c780` (past the pairs); `c806` (the last single row); `c1035` (the epilogue).

Ghosts: as `Closure12`'s, but `40`, `41` the bases of `11`, `12`, `70`, `71` those of `13`, `14`; `45`, `46` the buffer of `pairs` and its length;
`53` its header, `81` the challenge's address; `56`–`59` the chunk's offsets; `61` its pairs; `65`–`67` the pair's first row in `pairs`, its offset
there and its rows' address; `100`–`102` the challenge's limbs, `103`–`150` those of the rows of `pairs`.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Commit.X64.RunLayers

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 544

/-- The reduction's table (`.LCPI254_0`). -/
def tabL : Label := ".LCPI254_0"

/-- The regions past the frame at the entry. -/
def restRs : List (Nat × Nat) := [(5, 16), (20, 24), (21, 8), (22, 16), (23, 8), (24, 24), (25, 16)]

def labs : List (Label × Nat) := [(tabL, 16), (workerId ++ "@TLSLD", 16)]

def rsB : List (Nat × Nat) := (17, 552) :: restRs ++ [(18, 16), (19, 16)]

def roB : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

def labsB : List (Label × Nat) := [(tabL, 8), (workerId ++ "@TLSLD", 9)]

/-- The regions from the slot's on. -/
def rsS : List (Nat × Nat) := rsB ++ [(26, 104), (40, 16), (41, 24)]

def roS : List Nat := roB ++ [11, 12]

/-- A pair's regions. -/
def rsP : List (Nat × Nat) := rsS ++ [(70, 384), (71, 192)]

def roP : List Nat := roS ++ [13]

def savedWords : List Write :=
  [⟨0, 544, 8, .var 16⟩, ⟨0, 536, 8, .var 7⟩, ⟨0, 528, 8, .var 15⟩, ⟨0, 520, 8, .var 14⟩, ⟨0, 512, 8, .var 13⟩, ⟨0, 504, 8, .var 12⟩,
    ⟨0, 496, 8, .var 1⟩]

/-- The environment's chain, the captures, the table. -/
def chainWords : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 (-16)⟩, ⟨2, 0, 8, .var 31⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 32⟩, ⟨3, 0, 8, .ptr 4 0⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨4, 8, 8, .ptr 6 0⟩, ⟨5, 0, 8, .ptr 7 0⟩, ⟨6, 0, 8, .var 33⟩, ⟨6, 8, 8, .lit 1024⟩, ⟨6, 16, 8, .var 35⟩,
    ⟨7, 0, 8, .var 53⟩, ⟨7, 8, 8, .var 81⟩, ⟨8, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨8, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

/-- The table is aligned, and the frame's vectors. -/
def bdB : List (Sym × Nat) := alignFact 8 16 :: [40, 120, 136, 328, 360, 376, 392, 408].map fun o ↦ alignFactAt 0 o 16

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz restRs labs chainWords 14 roB bdB with ro := roB }

/-- The words of the header of `pairs` and of the challenge, and the slot's: by region, offset and ghost. -/
def slotW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (10, 8 + 8 * i, 180 + i)

def headW : List (Nat × Nat × Nat) := [(11, 0, 45), (11, 8, 46), (12, 0, 100), (12, 8, 101), (12, 16, 102)]

def wOf (ws : List (Nat × Nat × Nat)) : List Write := ws.map fun w ↦ ⟨w.1, w.2.1, 8, .var w.2.2⟩

/-- The words of the first `n` rows of `pairs` that the code reads. -/
def pairW (n : Nat) : List (Nat × Nat × Nat) := (List.range (12 * n)).map fun j ↦ (13, 8 * j, 103 + j)

def alH : List (Sym × Nat × Int) := [(.var 53, 11, -8), (.var 81, 12, 0)]

/-- The header's, the challenge's and the slot's addresses. -/
def alS : List (Sym × Nat × Int) := (.var 39, 10, 0) :: (.var 29, 10, 8) :: alH

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 544)]

/-- **`__tls_get_addr` returned**: RAX the thread's block, region `10` its `WORKER_ID`. -/
def c14 : Cut2 :=
  { i := 14, rs := rsB ++ [(37, 8)], ro := roB ++ [10], labels := labsB, dirty := dirtyF, bounds := bdB
    regs := [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .ptr 2 0), (.r14, .var 4), (.r15, .ptr 1 0)]
    aliases := [(.bin .add .W64 (.var 36) (.label (workerId ++ "@DTPOFF")), 10, 0)]
    words := ⟨10, 0, 8, .var 38⟩ :: ⟨0, 64, 8, .var 55⟩ :: savedWords ++ chainWords }

/-- The words from the slot's on. -/
def wS : List Write := ⟨0, 64, 8, .var 55⟩ :: ⟨10, 0, 8, .var 80⟩ :: savedWords ++ (chainWords ++ wOf headW)

def mkS (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsS, ro := roS, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10], aliases := alS, regs := (.rsp, .ptr 0 8) :: regs
    words := words ++ wS }

/-- **The slot found**: RAX the worker's number. -/
def c23' : Cut2 :=
  { mkS 23 [(.rax, .var 38), (.rbx, .ptr 2 0), (.r14, .var 4), (.r15, .ptr 1 0)] [] with
    aliases := (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7)), 10, 0) :: alH
    words := ⟨0, 64, 8, .var 55⟩ :: savedWords ++ chainWords }

def c23 : Cut2 := (headW ++ (10, 0, 80) :: slotW).foldl learn c23'

/-- **The slot is full**: R8 it, RCX `mrc`, R14 the claim's first chunk. -/
def c45 : Cut2 := mkS 45 [(.rcx, .ptr 4 0), (.r8, .var 39), (.r14, .var 4)] (⟨0, 56, 8, .var 29⟩ :: wOf slotW)

/-- The slot's words of a full slot. -/
def slotWs : List Write := ⟨0, 184, 8, .var 39⟩ :: ⟨0, 56, 8, .var 29⟩ :: wOf slotW

/-- The sums' words that the loops keep in the frame but the last four. -/
def accF : List Write :=
  [⟨0, 112, 8, .var 161⟩, ⟨0, 96, 8, .var 162⟩, ⟨0, 104, 8, .var 166⟩, ⟨0, 456, 8, .var 163⟩, ⟨0, 464, 8, .var 164⟩, ⟨0, 472, 8, .var 165⟩,
    ⟨0, 480, 8, .var 167⟩]

/-- The last four, in the frame or in a register. -/
def acc4 : List Write := [⟨0, 328, 8, .var 168⟩, ⟨0, 336, 8, .var 169⟩, ⟨0, 344, 8, .var 170⟩, ⟨0, 352, 8, .var 171⟩]

def accV : List Sym := [.var 168, .var 169, .var 170, .var 171]

/-- The words of the loop over the chunks: the offsets `2048 t`, `196608 t`, `2048 t + 1`, `98304 t + 188`. -/
def wC : List Write :=
  ⟨0, 24, 8, .var 56⟩ :: ⟨0, 72, 8, .var 57⟩ :: ⟨0, 80, 8, .var 58⟩ :: ⟨0, 88, 8, .var 59⟩ :: ⟨0, 152, 8, .ptr 4 0⟩ :: accF ++ slotWs

/-- The words of a chunk. -/
def wT : List Write :=
  ⟨0, 16, 8, .var 54⟩ :: ⟨0, 32, 8, .ptr 7 0⟩ :: ⟨0, 160, 8, .var 61⟩ :: ⟨0, 168, 8, .var 62⟩ :: ⟨0, 176, 8, .var 64⟩ :: wC

/-- **The end of a chunk**. -/
def c78 : Cut2 := mkS 78 [] (⟨0, 168, 8, .var 62⟩ :: acc4 ++ wC)

/-- **The start of a chunk**: R14 it. -/
def c89 : Cut2 := { mkS 89 [(.rcx, .ptr 4 0), (.r14, .var 62)] wC with vregs := [(.mm0, accV)] }

def divRegs : List (Reg64 × Sym) := [(.r9, .var 35), (.rcx, .ptr 5 0), (.rsi, .ptr 6 0), (.rdi, .lit 1024), (.r14, .var 62)]

def mkD (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 := { mkS i (regs ++ divRegs) wC with vregs := [(.mm0, accV)] }

/-- **The division** `n / 1024`, of `64` or of `32` bits, and its result. -/
def c102 : Cut2 := mkD 102 [(.rax, .var 35), (.rdx, .lit 0)]
def c103 : Cut2 := mkD 103 [(.rax, .var 86), (.rdx, .var 87)]
def c123 : Cut2 := mkD 123 [(.rax, .un .trunc .W32 (.var 35)), (.rdx, .lit 0)]
def c124 : Cut2 := mkD 124 [(.rax, .var 86), (.rdx, .var 87)]

/-- **A pair's start**: RDI its first row in `pairs`, R8 its offset, R15 its rows' address. -/
def c150 : Cut2 :=
  { mkS 150 [(.rdi, .var 65), (.r8, .var 66), (.r9, .ptr 7 0), (.r10, .var 160), (.r15, .var 67)] (⟨0, 192, 8, .var 63⟩ :: wT) with
    vregs := [(.mm0, accV)] }

/-- **The chunk's pairs done**. -/
def c780 : Cut2 := { mkS 780 [(.r9, .ptr 7 0)] wT with vregs := [(.mm10, accV)] }

/-- **The last single row**: RAX, RDI its rows in `pairs`, RCX its end. -/
def c806 : Cut2 :=
  mkS 806 [(.rax, .var 76), (.rcx, .var 88), (.rdx, .lit 0), (.rdi, .var 78), (.r9, .ptr 7 0)]
    (⟨0, 16, 8, .var 79⟩ :: ⟨0, 32, 8, .ptr 7 0⟩ :: ⟨0, 168, 8, .var 62⟩ :: ⟨0, 424, 8, .var 77⟩ :: acc4 ++ wC)

/-- **The epilogue**. -/
def c1035 : Cut2 := mkS 1035 [] (wOf slotW)

/-! ## A pair's code -/

/-- The words that the pair's cuts share. -/
def wP : List Write := [
    ⟨0, 16, 8, .var 54⟩, ⟨0, 24, 8, .var 56⟩, ⟨0, 32, 8, .ptr 7 0⟩, ⟨0, 56, 8, .var 29⟩, ⟨0, 64, 8, .var 55⟩, ⟨0, 72, 8, .var 57⟩,
     ⟨0, 80, 8, .var 58⟩, ⟨0, 88, 8, .var 59⟩, ⟨0, 96, 8, .var 162⟩, ⟨0, 104, 8, .var 166⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .var 61⟩,
     ⟨0, 168, 8, .var 62⟩, ⟨0, 176, 8, .var 64⟩, ⟨0, 184, 8, .var 39⟩, ⟨0, 192, 8, .var 63⟩, ⟨0, 456, 8, .var 163⟩, ⟨0, 464, 8, .var 164⟩,
     ⟨0, 472, 8, .var 165⟩, ⟨0, 480, 8, .var 167⟩, ⟨10, 8, 8, .var 180⟩, ⟨10, 16, 8, .var 181⟩, ⟨10, 24, 8, .var 182⟩, ⟨10, 32, 8, .var 183⟩,
     ⟨10, 40, 8, .var 184⟩, ⟨10, 48, 8, .var 185⟩, ⟨10, 56, 8, .var 186⟩, ⟨10, 64, 8, .var 187⟩, ⟨10, 72, 8, .var 188⟩, ⟨10, 80, 8, .var 189⟩,
     ⟨10, 88, 8, .var 190⟩, ⟨10, 96, 8, .var 191⟩]

def ad (a b : Sym) : Sym := .bin .add .W64 a b

def ml (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)

/-- The addresses of the pair's rows, as the code computes them. -/
def alP : List (Sym × Nat × Int) := [(ad (.var 45) (ml (.var 66) 2), 13, 376), (.var 67, 14, 0)]

def mkQ (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsP, ro := roP, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10, 14], aliases := alP ++ alS, regs, words := words ++ wS }

def mkP (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := mkQ i regs (words ++ (wP ++ wOf (pairW 4)))

/-- **The bounds' checks done**. -/
def c164' : Cut2 :=
  { mkQ 164 [
    (.rcx, .var 53), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r9, .ptr 7 0), (.r10, .var 160), (.r15, .var 67)] ([
    ⟨0, 112, 8, .var 161⟩] ++ wP) with
    vregs := [
    (.mm0, [.var 168, .var 169, .var 170, .var 171])] }

def c164 : Cut2 := (pairW 4).foldl learn c164'

def c201 : Cut2 :=
  { mkP 201 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r15, .var 67)] [
    ⟨0, 112, 8, .var 161⟩, ⟨0, 136, 8, .var 105⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 200, .var 201]), (.mm1, [.var 103, .var 104]), (.mm2, [.var 202, .var 203]), (.mm3, [.var 204, .var 205]),
     (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 206]), (.mm7, [.var 207, .var 208]), (.mm9, [.lit 0, .var 209])] }

def c245 : Cut2 :=
  { mkP 245 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r11, .var 200), (.r14, .var 201), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 202⟩, ⟨0, 48, 8, .var 203⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 136, 8, .var 105⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 204⟩,
     ⟨0, 328, 8, .var 205⟩, ⟨0, 336, 8, .var 206⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 106, .var 107]), (.mm1, [.var 207, .var 208]), (.mm2, [.var 209, .var 210]), (.mm5, [.var 100, .var 101]),
     (.mm6, [.var 102, .var 211]), (.mm7, [.var 212, .var 213]), (.mm9, [.lit 0, .var 214]),
     (.mm13, [.lit 7815787534036572928, .lit 14112292170975327407])] }

def c283 : Cut2 :=
  { mkP 283 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r11, .var 200), (.r14, .var 201), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 202⟩, ⟨0, 48, 8, .var 203⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 120, 8, .var 204⟩, ⟨0, 128, 8, .var 205⟩, ⟨0, 136, 8, .var 105⟩,
     ⟨0, 304, 8, .var 111⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 206⟩, ⟨0, 328, 8, .var 207⟩, ⟨0, 336, 8, .var 208⟩, ⟨0, 408, 8, .var 209⟩,
     ⟨0, 416, 8, .var 210⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 109, .var 110]), (.mm1, [.var 211, .var 212]), (.mm2, [.var 213, .var 214]),
     (.mm3, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 215]),
     (.mm7, [.var 216, .var 217]), (.mm9, [.lit 0, .var 218])] }

def c319 : Cut2 :=
  { mkP 319 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r11, .var 200), (.r14, .var 201), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 202⟩, ⟨0, 48, 8, .var 203⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 120, 8, .var 204⟩, ⟨0, 128, 8, .var 205⟩, ⟨0, 136, 8, .var 105⟩,
     ⟨0, 296, 8, .var 114⟩, ⟨0, 304, 8, .var 111⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 206⟩, ⟨0, 328, 8, .var 207⟩, ⟨0, 336, 8, .var 208⟩,
     ⟨0, 408, 8, .var 209⟩, ⟨0, 416, 8, .var 210⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 211, .var 212]), (.mm1, [.var 112, .var 113]), (.mm2, [.var 213, .var 214]),
     (.mm3, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 215]), (.mm7, [.var 216, .var 217]), (.mm8, [.var 218, .var 219]),
     (.mm14, [.var 220, .var 221])] }

def c355 : Cut2 :=
  { mkP 355 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r11, .var 200), (.r14, .var 201), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 202⟩, ⟨0, 48, 8, .var 203⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 120, 8, .var 204⟩, ⟨0, 128, 8, .var 205⟩, ⟨0, 136, 8, .var 105⟩,
     ⟨0, 280, 8, .var 129⟩, ⟨0, 296, 8, .var 114⟩, ⟨0, 304, 8, .var 111⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 206⟩, ⟨0, 328, 8, .var 207⟩,
     ⟨0, 336, 8, .var 208⟩, ⟨0, 392, 8, .var 209⟩, ⟨0, 400, 8, .var 210⟩, ⟨0, 408, 8, .var 211⟩, ⟨0, 416, 8, .var 212⟩, ⟨0, 424, 8, .var 168⟩,
     ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 127, .var 128]), (.mm1, [.var 213, .var 214]), (.mm2, [.var 215, .var 216]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 217]),
     (.mm7, [.var 218, .var 219]), (.mm8, [.var 220, .var 221]), (.mm14, [.var 222, .var 223]), (.mm15, [.var 224, .var 225])] }

def c396 : Cut2 :=
  { mkP 396 [
    (.rsi, .var 45), (.rdi, .var 65), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 160), (.r11, .var 200), (.r14, .var 201), (.r15, .var 67)] [
    ⟨0, 112, 8, .var 161⟩, ⟨0, 120, 8, .var 202⟩, ⟨0, 128, 8, .var 203⟩, ⟨0, 136, 8, .var 105⟩, ⟨0, 256, 8, .var 204⟩, ⟨0, 264, 8, .var 132⟩,
     ⟨0, 280, 8, .var 129⟩, ⟨0, 296, 8, .var 114⟩, ⟨0, 304, 8, .var 111⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 205⟩, ⟨0, 328, 8, .var 206⟩,
     ⟨0, 336, 8, .var 207⟩, ⟨0, 376, 8, .var 208⟩, ⟨0, 384, 8, .var 209⟩, ⟨0, 392, 8, .var 210⟩, ⟨0, 400, 8, .var 211⟩, ⟨0, 408, 8, .var 212⟩,
     ⟨0, 416, 8, .var 213⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 130, .var 131]), (.mm1, [.var 214, .var 215]), (.mm2, [.var 216, .var 217]), (.mm3, [.var 218, .var 219]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 220]),
     (.mm7, [.var 221, .var 222]), (.mm8, [.var 223, .var 224]), (.mm9, [.var 225, .var 226]), (.mm14, [.var 227, .var 228]),
     (.mm15, [.var 229, .var 230])] }

def c453 : Cut2 :=
  { mkP 453 [
    (.rax, .var 200), (.rsi, .var 45), (.rdi, .var 201), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 202), (.r11, .var 203), (.r12, .var 204),
     (.r13, .var 205), (.r14, .var 206), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 65⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 136, 8, .var 105⟩, ⟨0, 208, 8, .var 207⟩, ⟨0, 216, 8, .var 208⟩, ⟨0, 224, 8, .var 209⟩,
     ⟨0, 232, 8, .var 210⟩, ⟨0, 256, 8, .var 211⟩, ⟨0, 264, 8, .var 132⟩, ⟨0, 272, 8, .var 135⟩, ⟨0, 280, 8, .var 129⟩, ⟨0, 288, 8, .var 160⟩,
     ⟨0, 296, 8, .var 114⟩, ⟨0, 304, 8, .var 111⟩, ⟨0, 312, 8, .var 108⟩, ⟨0, 320, 8, .var 212⟩, ⟨0, 328, 8, .var 213⟩, ⟨0, 336, 8, .var 214⟩,
     ⟨0, 360, 8, .var 215⟩, ⟨0, 368, 8, .var 216⟩, ⟨0, 376, 8, .var 217⟩, ⟨0, 384, 8, .var 218⟩, ⟨0, 392, 8, .var 219⟩, ⟨0, 400, 8, .var 220⟩,
     ⟨0, 408, 8, .var 221⟩, ⟨0, 416, 8, .var 222⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩, ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 223, .var 224]), (.mm1, [.var 225, .var 226]), (.mm2, [.var 227, .var 228]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 100, .var 101]), (.mm6, [.var 102, .var 229]),
     (.mm7, [.var 230, .var 231]), (.mm8, [.var 232, .var 233]), (.mm10, [.var 133, .var 134]), (.mm14, [.var 234, .var 235]),
     (.mm15, [.var 236, .var 237])] }

def c551 : Cut2 :=
  { mkP 551 [
    (.rax, .var 200), (.rbx, .var 67), (.rsi, .var 201), (.rbp, .var 202), (.rsp, .ptr 0 8), (.r8, .var 66), (.r10, .var 203), (.r11, .var 204),
     (.r13, .var 205), (.r14, .var 206), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 65⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 120, 8, .var 138⟩, ⟨0, 240, 8, .var 207⟩, ⟨0, 248, 8, .var 208⟩, ⟨0, 272, 8, .var 135⟩,
     ⟨0, 288, 8, .var 160⟩, ⟨0, 328, 8, .var 209⟩, ⟨0, 336, 8, .var 210⟩, ⟨0, 360, 8, .var 211⟩, ⟨0, 368, 8, .var 212⟩, ⟨0, 376, 8, .var 213⟩,
     ⟨0, 384, 8, .var 214⟩, ⟨0, 392, 8, .var 215⟩, ⟨0, 400, 8, .var 216⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩,
     ⟨0, 448, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 217, .var 218]), (.mm2, [.var 219, .var 220]), (.mm3, [.var 221, .var 222]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 223, .lit 0]), (.mm8, [.var 224, .var 225]),
     (.mm9, [.var 136, .var 137]), (.mm10, [.var 226, .var 227]), (.mm12, [.var 228, .var 229]), (.mm13, [.var 230, .var 231])] }

def c681 : Cut2 :=
  { mkP 681 [
    (.rax, .var 200), (.rcx, .var 160), (.rdx, .var 201), (.rsi, .var 202), (.rdi, .var 203), (.rsp, .ptr 0 8), (.r8, .var 66), (.r9, .var 161),
     (.r10, .var 204), (.r12, .var 205), (.r15, .var 67)] [
    ⟨0, 40, 8, .var 65⟩, ⟨0, 328, 8, .var 206⟩, ⟨0, 336, 8, .var 207⟩, ⟨0, 424, 8, .var 168⟩, ⟨0, 432, 8, .var 169⟩, ⟨0, 440, 8, .var 170⟩,
     ⟨0, 448, 8, .var 171⟩, ⟨14, 0, 8, .var 230⟩, ⟨14, 8, 8, .var 231⟩, ⟨14, 16, 8, .var 232⟩, ⟨14, 24, 8, .var 233⟩, ⟨14, 32, 8, .var 234⟩,
     ⟨14, 40, 8, .var 235⟩, ⟨14, 48, 8, .var 236⟩, ⟨14, 56, 8, .var 237⟩, ⟨14, 64, 8, .var 238⟩, ⟨14, 72, 8, .var 239⟩, ⟨14, 80, 8, .var 240⟩,
     ⟨14, 88, 8, .var 241⟩, ⟨14, 96, 8, .var 242⟩, ⟨14, 104, 8, .var 243⟩, ⟨14, 112, 8, .var 244⟩, ⟨14, 120, 8, .var 245⟩, ⟨14, 128, 8, .var 246⟩,
     ⟨14, 136, 8, .var 247⟩, ⟨14, 144, 8, .var 248⟩, ⟨14, 152, 8, .var 249⟩, ⟨14, 160, 8, .var 250⟩, ⟨14, 168, 8, .var 251⟩, ⟨14, 176, 8, .var 252⟩,
     ⟨14, 184, 8, .var 253⟩] with
    vregs := [
    (.mm0, [.lit 0, .var 208]), (.mm2, [.var 209, .var 210]), (.mm4, [.var 211, .var 212, .lit 0, .lit 0]), (.mm5, [.var 213, .var 214]),
     (.mm6, [.var 215, .var 216]), (.mm7, [.var 217, .var 218]), (.mm8, [.var 219, .var 220]), (.mm9, [.var 221, .var 222]),
     (.mm10, [.lit 0, .var 223]), (.mm11, [.var 224, .lit 0]), (.mm12, [.var 225, .var 226]), (.mm13, [.var 227, .lit 0]),
     (.mm15, [.var 228, .var 229])] }

/-- **The pair's end**: the rows written, the sums' new words. -/
def c774 : Cut2 :=
  { mkQ 774 [
    (.rdi, .bin .add .W64 (.var 65) (.lit 4)), (.rsp, .ptr 0 8), (.r8, .bin .add .W64 (.var 66) (.lit 192)), (.r9, .ptr 7 0), (.r10, .var 200),
     (.r15, .bin .add .W64 (.var 67) (.lit 192))] [
    ⟨0, 16, 8, .var 54⟩, ⟨0, 24, 8, .var 56⟩, ⟨0, 32, 8, .ptr 7 0⟩, ⟨0, 56, 8, .var 29⟩, ⟨0, 64, 8, .var 55⟩, ⟨0, 72, 8, .var 57⟩,
     ⟨0, 80, 8, .var 58⟩, ⟨0, 88, 8, .var 59⟩, ⟨0, 96, 8, .var 201⟩, ⟨0, 104, 8, .var 202⟩, ⟨0, 112, 8, .var 203⟩, ⟨0, 152, 8, .ptr 4 0⟩,
     ⟨0, 160, 8, .var 61⟩, ⟨0, 168, 8, .var 62⟩, ⟨0, 176, 8, .var 64⟩, ⟨0, 184, 8, .var 39⟩, ⟨0, 192, 8, .var 63⟩, ⟨0, 456, 8, .var 204⟩,
     ⟨0, 464, 8, .var 205⟩, ⟨0, 472, 8, .var 206⟩, ⟨0, 480, 8, .var 207⟩, ⟨14, 0, 8, .var 216⟩, ⟨14, 8, 8, .var 217⟩, ⟨14, 16, 8, .var 218⟩,
     ⟨14, 24, 8, .var 219⟩, ⟨14, 32, 8, .var 220⟩, ⟨14, 40, 8, .var 221⟩, ⟨14, 48, 8, .var 222⟩, ⟨14, 56, 8, .var 223⟩, ⟨14, 64, 8, .var 224⟩,
     ⟨14, 72, 8, .var 225⟩, ⟨14, 80, 8, .var 226⟩, ⟨14, 88, 8, .var 227⟩, ⟨14, 96, 8, .var 228⟩, ⟨14, 104, 8, .var 229⟩, ⟨14, 112, 8, .var 230⟩,
     ⟨14, 120, 8, .var 231⟩, ⟨14, 128, 8, .var 232⟩, ⟨14, 136, 8, .var 233⟩, ⟨14, 144, 8, .var 234⟩, ⟨14, 152, 8, .var 235⟩, ⟨14, 160, 8, .var 236⟩,
     ⟨14, 168, 8, .var 237⟩, ⟨14, 176, 8, .var 238⟩, ⟨14, 184, 8, .var 239⟩, ⟨10, 8, 8, .var 240⟩, ⟨10, 16, 8, .var 241⟩, ⟨10, 24, 8, .var 242⟩,
     ⟨10, 32, 8, .var 243⟩, ⟨10, 40, 8, .var 244⟩, ⟨10, 48, 8, .var 245⟩, ⟨10, 56, 8, .var 246⟩, ⟨10, 64, 8, .var 247⟩, ⟨10, 72, 8, .var 248⟩,
     ⟨10, 80, 8, .var 249⟩, ⟨10, 88, 8, .var 250⟩, ⟨10, 96, 8, .var 251⟩] with
    vregs := [
    (.mm0, [.var 208, .var 209, .var 210, .var 211]), (.mm10, [.var 212, .var 213, .var 214, .var 215])] }

/-! ## The last single row's code -/

/-- Its regions: `13` the two rows of `pairs`, `14` the row. -/
def rsO : List (Nat × Nat) := rsS ++ [(70, 192), (71, 96)]

/-- The words that its cuts share. -/
def wO : List Write := [
    ⟨0, 16, 8, .var 79⟩, ⟨0, 24, 8, .var 56⟩, ⟨0, 32, 8, .ptr 7 0⟩, ⟨0, 56, 8, .var 29⟩, ⟨0, 64, 8, .var 55⟩, ⟨0, 72, 8, .var 57⟩,
     ⟨0, 80, 8, .var 58⟩, ⟨0, 88, 8, .var 59⟩, ⟨0, 96, 8, .var 162⟩, ⟨0, 104, 8, .var 166⟩, ⟨0, 112, 8, .var 161⟩, ⟨0, 152, 8, .ptr 4 0⟩,
     ⟨0, 168, 8, .var 62⟩, ⟨0, 184, 8, .var 39⟩, ⟨0, 328, 8, .var 168⟩, ⟨0, 336, 8, .var 169⟩, ⟨0, 344, 8, .var 170⟩, ⟨0, 352, 8, .var 171⟩,
     ⟨0, 424, 8, .var 77⟩, ⟨0, 456, 8, .var 163⟩, ⟨0, 464, 8, .var 164⟩, ⟨0, 472, 8, .var 165⟩, ⟨0, 480, 8, .var 167⟩, ⟨10, 8, 8, .var 180⟩,
     ⟨10, 16, 8, .var 181⟩, ⟨10, 24, 8, .var 182⟩, ⟨10, 32, 8, .var 183⟩, ⟨10, 40, 8, .var 184⟩, ⟨10, 48, 8, .var 185⟩, ⟨10, 56, 8, .var 186⟩,
     ⟨10, 64, 8, .var 187⟩, ⟨10, 72, 8, .var 188⟩, ⟨10, 80, 8, .var 189⟩, ⟨10, 88, 8, .var 190⟩, ⟨10, 96, 8, .var 191⟩]

/-- The addresses of the rows, as the code computes them. -/
def alO : List (Sym × Nat × Int) := [(ad (.var 77) (.var 45), 13, 0), (.var 79, 14, 0)]

def mkO' (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsO, ro := roP, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10, 14], aliases := alO ++ alS, regs
    words := words ++ (wO ++ wS) }

def mkO (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := mkO' i regs (words ++ wOf (pairW 2))

/-- **The bounds' checks done**. -/
def c813' : Cut2 :=
  mkO' 813 [
    (.rax, .var 76), (.rcx, .var 88), (.rdx, .lit 0), (.rdi, .var 78), (.rsp, .ptr 0 8), (.r8, .var 53)] [
    ]

def c813 : Cut2 := (pairW 2).foldl learn c813'

def c850 : Cut2 :=
  { mkO 850 [
    (.rax, .var 76), (.rcx, .var 88), (.rdx, .lit 0), (.rsi, .bin .add .W64 (.var 77) (.var 45)), (.rdi, .var 78), (.rsp, .ptr 0 8), (.r10, .var 105)] [
    ] with
    vregs := [
    (.mm0, [.var 200, .var 201]), (.mm1, [.var 202, .var 203]), (.mm2, [.lit 0, .var 204]), (.mm4, [.var 100, .var 101]),
     (.mm5, [.var 102, .var 205]), (.mm6, [.var 206, .var 207]), (.mm7, [.var 208, .var 209]), (.mm8, [.var 103, .var 104])] }

def c896 : Cut2 :=
  { mkO 896 [
    (.rax, .var 76), (.rcx, .var 88), (.rdx, .lit 0), (.rsi, .bin .add .W64 (.var 77) (.var 45)), (.rdi, .var 78), (.rbp, .var 200),
     (.rsp, .ptr 0 8), (.r8, .var 108), (.r9, .var 111), (.r10, .var 105), (.r12, .var 201), (.r13, .var 202), (.r15, .var 203)] [
    ⟨0, 40, 8, .var 109⟩, ⟨0, 48, 8, .var 110⟩] with
    vregs := [
    (.mm0, [.var 204, .var 205]), (.mm1, [.var 206, .var 207]), (.mm2, [.lit 0, .var 208]),
     (.mm3, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm4, [.var 100, .var 101]), (.mm5, [.var 102, .var 209]),
     (.mm6, [.var 210, .var 211]), (.mm8, [.var 103, .var 104]), (.mm9, [.var 212, .var 213]), (.mm10, [.var 214, .var 215]),
     (.mm12, [.var 216, .var 217])] }

def c945 : Cut2 :=
  { mkO 945 [
    (.rax, .var 76), (.rbx, .var 200), (.rcx, .var 88), (.rdx, .lit 0), (.rsi, .bin .add .W64 (.var 77) (.var 45)), (.rdi, .var 78),
     (.rsp, .ptr 0 8), (.r8, .var 108), (.r9, .var 111), (.r10, .var 114), (.r11, .var 201), (.r14, .var 202), (.r15, .var 203)] [
    ⟨0, 40, 8, .var 109⟩, ⟨0, 48, 8, .var 110⟩] with
    vregs := [
    (.mm0, [.var 204, .var 205]), (.mm1, [.var 206, .var 207]), (.mm2, [.lit 0, .var 208]), (.mm3, [.var 209, .var 210]),
     (.mm4, [.var 100, .var 101]), (.mm5, [.var 102, .var 211]), (.mm6, [.var 212, .var 213]),
     (.mm7, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm8, [.var 214, .var 215]), (.mm9, [.var 216, .var 217]),
     (.mm10, [.var 218, .var 219, .lit 0, .lit 0]), (.mm11, [.var 106, .var 107]), (.mm14, [.var 104, .var 220, .lit 0, .lit 0])] }

def c978 : Cut2 :=
  { mkO 978 [
    (.rax, .var 76), (.rbx, .var 200), (.rcx, .var 88), (.rdx, .lit 0), (.rsi, .bin .add .W64 (.var 77) (.var 45)), (.rdi, .var 78),
     (.rsp, .ptr 0 8), (.r8, .var 108), (.r9, .var 111), (.r10, .var 114), (.r11, .var 201), (.r14, .var 202)] [
    ⟨0, 40, 8, .var 109⟩, ⟨0, 48, 8, .var 110⟩] with
    vregs := [
    (.mm0, [.var 203, .var 204]), (.mm1, [.var 205, .var 206]), (.mm2, [.var 207, .var 208]), (.mm3, [.var 209, .var 210]),
     (.mm7, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm8, [.var 211, .var 212]), (.mm9, [.var 213, .var 214]),
     (.mm10, [.var 215, .var 216, .var 217, .var 218]), (.mm11, [.var 112, .var 113])] }

def c1028 : Cut2 :=
  { mkO 1028 [
    (.rax, .var 76), (.rcx, .var 88), (.rdx, .lit 0), (.rsi, .var 79), (.rdi, .var 78), (.rsp, .ptr 0 8), (.r9, .ptr 7 0)] [
    ⟨14, 0, 8, .var 200⟩, ⟨14, 8, 8, .var 201⟩, ⟨14, 16, 8, .var 202⟩, ⟨14, 24, 8, .var 203⟩, ⟨14, 32, 8, .var 204⟩, ⟨14, 40, 8, .var 205⟩,
     ⟨14, 48, 8, .var 206⟩, ⟨14, 56, 8, .var 207⟩, ⟨14, 64, 8, .var 208⟩, ⟨14, 72, 8, .var 209⟩, ⟨14, 80, 8, .var 210⟩, ⟨14, 88, 8, .var 211⟩] with
    vregs := [
    ] }

/-- The writes of a pair's code and of a single row's: the frame's locals, the slot, the rows. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 496), (10, 0, 104), (14, 0, 192)]

/-- The frame's locals. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 496)]

def limO : List (Nat × Nat × Nat) := [(0, 0, 496), (14, 0, 96)]

/-- The cuts, and the panics' blocks. -/
def cuts : List Nat :=
  [23, 45, 78, 89, 102, 103, 123, 124, 150, 164, 201, 245, 283, 319, 355, 396, 453, 551, 681, 774, 780, 806, 813, 850, 896, 945, 978, 1028, 1035, 1045,
    1050, 1055, 1059, 1063, 1067]

/-! ## The names of the pair's limbs

The elements: `0` the challenge `c`, `1 + 4 j + q` element `q` of row `j` of `pairs`; `24 + 4 j + q` element `q` of the row `j` written. The names `60` to
`71` are the slot's words. -/

/-- A named limb's terms. -/
def D (i : Nat) : List Term :=
  let e := i / 3
  if 24 ≤ e ∧ e < 32 then
    let o := 1 + 8 * ((e - 24) / 4) + (e - 24) % 4
    (0, .v (3 * o + i % 3)) :: redT [0] [o, o + 4] (i % 3)
  else [(0, .v i)]

def nm201 : List (Nat × List Nat) := [
    (206, [0, 1]), (207, [0, 2]), (208, [1, 2]), (209, [0, 1])]

def nm245 : List (Nat × List Nat) := [
    (205, [72]), (206, [73]), (211, [0, 1]), (212, [0, 2]), (213, [1, 2]), (214, [0, 1])]

def nm283 : List (Nat × List Nat) := [
    (207, [72]), (208, [73]), (209, [75]), (210, [76]), (215, [0, 1]), (216, [0, 2]), (217, [1, 2]), (218, [0, 1])]

def nm319 : List (Nat × List Nat) := [
    (207, [72]), (208, [73]), (209, [75]), (210, [76]), (215, [0, 1]), (216, [0, 2]), (217, [1, 2]), (218, [78]), (219, [79])]

def nm355 : List (Nat × List Nat) := [
    (207, [72]), (208, [73]), (209, [81]), (210, [82]), (211, [75]), (212, [76]), (217, [0, 1]), (218, [0, 2]), (219, [1, 2]), (220, [78]),
     (221, [79])]

def nm396 : List (Nat × List Nat) := [
    (206, [72]), (207, [73]), (208, [84]), (209, [85]), (210, [81]), (211, [82]), (212, [75]), (213, [76]), (220, [0, 1]), (221, [0, 2]),
     (222, [1, 2]), (223, [78]), (224, [79])]

def nm453 : List (Nat × List Nat) := [
    (213, [72]), (214, [73]), (215, [87]), (216, [88]), (217, [84]), (218, [85]), (219, [81]), (220, [82]), (221, [75]), (222, [76]), (229, [0, 1]),
     (230, [0, 2]), (231, [1, 2]), (232, [78]), (233, [79])]

def nm551 : List (Nat × List Nat) := [
    (200, [89]), (201, [86]), (203, [83]), (204, [77]), (205, [80]), (206, [74]), (209, [72]), (210, [73]), (211, [87]), (212, [88]), (213, [84]),
     (214, [85]), (215, [81]), (216, [82]), (217, [74]), (218, [75]), (223, [74]), (224, [78]), (225, [79]), (226, [90]), (227, [91]), (228, [75]),
     (229, [76])]

def nm681 : List (Nat × List Nat) := [
    (200, [77, 89]), (205, [83, 95]), (208, [72, 84, 73, 85]), (209, [74, 86]), (210, [72, 84, 73, 85]), (213, [75, 87]), (214, [76, 88]),
     (215, [72, 84]), (216, [73, 85]), (217, [78, 90]), (218, [79, 91]), (219, [81, 93]), (220, [82, 94]), (223, [78, 90, 79, 91]), (224, [74, 86]),
     (225, [80, 92]), (226, [78, 90, 79, 91]), (227, [80, 92]), (230, [72]), (231, [73]), (232, [74]), (233, [75]), (234, [76]), (235, [77]),
     (236, [78]), (237, [79]), (238, [80]), (239, [81]), (240, [82]), (241, [83]), (242, [84]), (243, [85]), (244, [86]), (245, [87]), (246, [88]),
     (247, [89]), (248, [90]), (249, [91]), (250, [92]), (251, [93]), (252, [94]), (253, [95])]

def nm774 : List (Nat × List Nat) := [
    (216, [72]), (217, [73]), (218, [74]), (219, [75]), (220, [76]), (221, [77]), (222, [78]), (223, [79]), (224, [80]), (225, [81]), (226, [82]),
     (227, [83]), (228, [84]), (229, [85]), (230, [86]), (231, [87]), (232, [88]), (233, [89]), (234, [90]), (235, [91]), (236, [92]), (237, [93]),
     (238, [94]), (239, [95])]

def nm850 : List (Nat × List Nat) := [
    (204, [0, 1]), (205, [0, 1]), (206, [0, 2]), (207, [1, 2])]

def nm896 : List (Nat × List Nat) := [
    (200, [8, 20]), (206, [8, 20]), (207, [8, 20]), (208, [0, 1]), (209, [0, 1]), (210, [0, 2]), (211, [1, 2])]

def nm945 : List (Nat × List Nat) := [
    (203, [14, 26]), (206, [72]), (207, [73]), (208, [0, 1]), (211, [0, 1]), (212, [0, 2]), (213, [1, 2])]

def nm978 : List (Nat × List Nat) := [
    (205, [72]), (206, [73]), (215, [73]), (216, [74]), (217, [75]), (218, [76])]

def nm1028 : List (Nat × List Nat) := [
    (200, [72]), (201, [73]), (202, [74]), (203, [75]), (204, [76]), (205, [77]), (206, [78]), (207, [79]), (208, [80]), (209, [81]), (210, [82]),
     (211, [83])]

def gs201 : List Nat := List.range' 200 10

def gs245 : List Nat := List.range' 200 15

def gs283 : List Nat := List.range' 200 19

def gs319 : List Nat := List.range' 200 22

def gs355 : List Nat := List.range' 200 26

def gs396 : List Nat := List.range' 200 31

def gs453 : List Nat := List.range' 200 38

def gs551 : List Nat := List.range' 200 32

def gs681 : List Nat := List.range' 200 54

def gs774 : List Nat := List.range' 200 52

def gs850 : List Nat := List.range' 200 10

def gs896 : List Nat := List.range' 200 18

def gs945 : List Nat := List.range' 200 21

def gs978 : List Nat := List.range' 200 19

def gs1028 : List Nat := List.range' 200 12

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
