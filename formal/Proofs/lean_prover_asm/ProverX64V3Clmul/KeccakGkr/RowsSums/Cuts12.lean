module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverAsm.Commit.X64.RunLayers.Learn

/-!
# `rows_and_sums`' claim closure in `open` (`Closure12`): its cuts (x86-64)

The frame (region `0`, ghost `17`) is the bytes below the entry's RSP, the return address and, at its start, the word a call pushes. The regions
that every cut has: `1` the environment (RDI), `2` the slots' view, `3` `run`'s third word, `4` `mrc`, `5` `fcl`, `6` `rowsV`, `7` the row closure's
captures, `8` the reduction's table, `9` `WORKER_ID`'s `tls_index`. Then:
- from `c23` on: `10` the worker's slot; `11` to `14` the lengths and buffers of `pack`, `eq`, `input_sums`, `sums`; `15` `gamma`;
- in a pair's code (`c188` to `c697`): `16` the two elements of `mu`, `17` `pack`'s, `18` to `20` the two steps' of `eq`, `input_sums`, `sums`, `21`
  the two rows.

The cuts: `entry`; `c14` (`__tls_get_addr` returned, `10` the worker's number); `c23` (the slot found); `c48` (it is full); `c84`, `c96` (the end and
the start of a chunk); `c110`, `c111`, `c130`, `c131` (the chunks' count: the division's two forms); `c159` (a pair's start); `c188` to `c633` (its
code, cut so that every factor and every index of the reduction's table is a limb or a sum of limbs); `c697` (its end); `c705` (the last single
row, if there is one); `c732` (it); `c938` (the epilogue).

Ghosts: `18`–`26` the regions' bases, `40`–`44`, `70`–`75` those of `11` to `21`; `31`, `32` the slots and their count, `33`, `35` the rows and their
count; `45`–`52` the vectors' buffers and lengths; `53` `claim`, `81`–`85` the vectors' headers and `gamma`; `54` the chunk's first row's address, `55`
`stop`, `56`–`60` the chunk's offsets, `61` its pairs' words, `62` the chunk, `63` its pairs' end, `64` its rows; `65` the pair's first row in the
chunk, `66` `24` times it; `100`–`135` the limbs of the inputs (`100 + i` the limb `i`), `29`, `39` the slot's address, plus `8` and its own, `80` its tag's word, `160`–`171` the
sums' words in the registers and the frame, `180`–`191` in the slot, from `200` on a cut's own.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Commit.X64.RunLayers

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 464

/-- The reduction's table (`.LCPI253_0`). -/
def tabL : Label := ".LCPI253_0"

/-- The regions past the frame at the entry. -/
def restRs : List (Nat × Nat) := [(5, 16), (20, 24), (21, 8), (22, 16), (23, 8), (24, 24), (25, 48)]

def labs : List (Label × Nat) := [(tabL, 16), (workerId ++ "@TLSLD", 16)]

def rsB : List (Nat × Nat) := (17, 472) :: restRs ++ [(18, 16), (19, 16)]

def roB : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]

def labsB : List (Label × Nat) := [(tabL, 8), (workerId ++ "@TLSLD", 9)]

/-- The regions from the slot's on. -/
def rsS : List (Nat × Nat) := rsB ++ [(26, 104), (40, 16), (41, 16), (42, 16), (43, 16), (44, 24)]

def roS : List Nat := roB ++ [11, 12, 13, 14, 15]

/-- A pair's regions. -/
def rsP : List (Nat × Nat) := rsS ++ [(70, 48), (71, 24), (72, 48), (73, 48), (74, 96), (75, 192)]

def roP : List Nat := roS ++ [16, 17, 18, 19, 20]

def savedWords : List Write :=
  [⟨0, 464, 8, .var 16⟩, ⟨0, 456, 8, .var 7⟩, ⟨0, 448, 8, .var 15⟩, ⟨0, 440, 8, .var 14⟩, ⟨0, 432, 8, .var 13⟩, ⟨0, 424, 8, .var 12⟩,
    ⟨0, 416, 8, .var 1⟩]

/-- The environment's chain, the captures, the table. -/
def chainWords : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 3 (-16)⟩, ⟨2, 0, 8, .var 31⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .var 32⟩, ⟨3, 0, 8, .ptr 4 0⟩,
    ⟨4, 0, 8, .ptr 5 0⟩, ⟨4, 8, 8, .ptr 6 0⟩, ⟨5, 0, 8, .ptr 7 0⟩, ⟨6, 0, 8, .var 33⟩, ⟨6, 8, 8, .lit 1024⟩, ⟨6, 16, 8, .var 35⟩,
    ⟨7, 0, 8, .var 53⟩, ⟨7, 8, 8, .var 81⟩, ⟨7, 16, 8, .var 82⟩, ⟨7, 24, 8, .var 83⟩, ⟨7, 32, 8, .var 84⟩, ⟨7, 40, 8, .var 85⟩,
    ⟨8, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨8, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩]

/-- The table is aligned, and the frame's vectors. -/
def bdB : List (Sym × Nat) := alignFact 8 16 :: [120, 136, 232, 264, 328, 344].map fun o ↦ alignFactAt 0 o 16

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry fsz restRs labs chainWords 14 roB bdB with ro := roB }

/-- The words of the vectors' headers and `gamma`, and the slot's: by region, offset and ghost. -/
def slotW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (10, 8 + 8 * i, 180 + i)

def headW : List (Nat × Nat × Nat) :=
  [(11, 0, 45), (11, 8, 46), (12, 0, 47), (12, 8, 48), (13, 0, 49), (13, 8, 50), (14, 0, 51), (14, 8, 52), (15, 0, 133), (15, 8, 134), (15, 16, 135)]

def wOf (ws : List (Nat × Nat × Nat)) : List Write := ws.map fun w ↦ ⟨w.1, w.2.1, 8, .var w.2.2⟩

/-- The words of the elements of a pair of steps. -/
def pairW : List (Nat × Nat × Nat) :=
  let el := fun (r o j : Nat) ↦ [(r, o, j), (r, o + 8, j + 1), (r, o + 16, j + 2)]
  el 16 0 100 ++ (el 16 24 103 ++ (el 17 0 106 ++ (el 18 0 109 ++ (el 18 24 112 ++ (el 19 0 115 ++ (el 19 24 118 ++ (el 20 0 121 ++
    (el 20 48 124 ++ (el 20 24 127 ++ el 20 72 130)))))))))

def alH : List (Sym × Nat × Int) := [(.var 81, 11, -8), (.var 82, 12, -8), (.var 83, 13, -8), (.var 85, 14, -8), (.var 84, 15, 0)]

/-- The headers' and the slot's addresses. -/
def alS : List (Sym × Nat × Int) := (.var 39, 10, 0) :: (.var 29, 10, 8) :: alH

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 464)]

/-- **`__tls_get_addr` returned**: RAX the thread's block, region `10` its `WORKER_ID`. -/
def c14 : Cut2 :=
  { i := 14, rs := rsB ++ [(37, 8)], ro := roB ++ [10], labels := labsB, dirty := dirtyF, bounds := bdB
    regs := [(.rsp, .ptr 0 8), (.rax, .var 36), (.rbx, .ptr 2 0), (.rbp, .var 4), (.r15, .ptr 1 0)]
    aliases := [(.bin .add .W64 (.var 36) (.label (workerId ++ "@DTPOFF")), 10, 0)]
    words := ⟨10, 0, 8, .var 38⟩ :: ⟨0, 48, 8, .var 55⟩ :: savedWords ++ chainWords }

/-- The words from the slot's on. -/
def wS : List Write := ⟨0, 48, 8, .var 55⟩ :: ⟨10, 0, 8, .var 80⟩ :: savedWords ++ (chainWords ++ wOf headW)

def mkS (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsS, ro := roS, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10], aliases := alS, regs := (.rsp, .ptr 0 8) :: regs
    words := words ++ wS }

/-- **The slot found**: RAX the worker's number. -/
def c23' : Cut2 :=
  { mkS 23 [(.rax, .var 38), (.rbx, .ptr 2 0), (.rbp, .var 4), (.r15, .ptr 1 0)] [] with
    aliases := (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7)), 10, 0) :: alH
    words := ⟨0, 48, 8, .var 55⟩ :: savedWords ++ chainWords }

def c23 : Cut2 := (headW ++ (10, 0, 80) :: slotW).foldl learn c23'

/-- The slot's words of a full slot. -/
def slotWs : List Write := ⟨0, 24, 8, .var 39⟩ :: ⟨0, 40, 8, .var 29⟩ :: wOf slotW

/-- **The slot is full**: RCX `mrc`, RBP the claim's first chunk. -/
def c48 : Cut2 := mkS 48 [(.rcx, .ptr 4 0), (.rbp, .var 4)] slotWs

/-- The sums' words that the loops keep in the frame but the last four. -/
def accF : List Write :=
  [⟨0, 96, 8, .var 161⟩, ⟨0, 104, 8, .var 162⟩, ⟨0, 112, 8, .var 166⟩, ⟨0, 376, 8, .var 163⟩, ⟨0, 384, 8, .var 164⟩, ⟨0, 392, 8, .var 165⟩,
    ⟨0, 400, 8, .var 167⟩]

/-- The last four, in the frame or in a register. -/
def acc4 : List Write := [⟨0, 296, 8, .var 168⟩, ⟨0, 304, 8, .var 169⟩, ⟨0, 312, 8, .var 170⟩, ⟨0, 320, 8, .var 171⟩]

def accV : List Sym := [.var 168, .var 169, .var 170, .var 171]

/-- The words of the loop over the chunks: the offsets `24576 t + 40`, `49152 t + 88`, `1024 t`. -/
def wC : List Write :=
  ⟨0, 72, 8, .var 58⟩ :: ⟨0, 80, 8, .var 59⟩ :: ⟨0, 88, 8, .var 60⟩ :: ⟨0, 152, 8, .ptr 4 0⟩ :: accF ++ slotWs

/-- The words of a chunk. -/
def wT : List Write :=
  ⟨0, 16, 8, .ptr 7 0⟩ :: ⟨0, 32, 8, .var 54⟩ :: ⟨0, 56, 8, .var 56⟩ :: ⟨0, 64, 8, .var 57⟩ :: ⟨0, 160, 8, .var 61⟩ :: ⟨0, 168, 8, .var 62⟩ :: wC

/-- **The end of a chunk**. -/
def c84 : Cut2 := mkS 84 [(.rbp, .var 62)] (⟨0, 56, 8, .var 56⟩ :: ⟨0, 64, 8, .var 57⟩ :: acc4 ++ wC)

/-- **The start of a chunk**: RBP it, R9, R8 `24576` and `49152` times it. -/
def c96 : Cut2 := mkS 96 [(.rcx, .ptr 4 0), (.rbp, .var 62), (.r8, .var 57), (.r9, .var 56)] (acc4 ++ wC)

def divRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 35), (.rcx, .ptr 5 0), (.rsi, .ptr 6 0), (.rdi, .lit 1024), (.rbp, .var 62), (.r8, .var 57), (.r9, .var 56)]

def mkD (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 := { mkS i (regs ++ divRegs) wC with vregs := [(.mm0, accV)] }

/-- **The division** `n / 1024`, of `64` or of `32` bits, and its result. -/
def c110 : Cut2 := mkD 110 [(.rax, .var 35), (.rdx, .lit 0)]
def c111 : Cut2 := mkD 111 [(.rax, .var 86), (.rdx, .var 87)]
def c130 : Cut2 := mkD 130 [(.rax, .un .trunc .W32 (.var 35)), (.rdx, .lit 0)]
def c131 : Cut2 := mkD 131 [(.rax, .var 86), (.rdx, .var 87)]

/-- **A pair's start**: R10 its first row in the chunk, R12 `24` times it. -/
def c159 : Cut2 :=
  { mkS 159 [(.r10, .var 65), (.r12, .var 66), (.r14, .var 160), (.r15, .ptr 7 0)] (⟨0, 176, 8, .var 63⟩ :: ⟨0, 184, 8, .var 64⟩ :: wT) with
    vregs := [(.mm0, accV)] }

/-- **The chunk's pairs done**. -/
def c705 : Cut2 := { mkS 705 [(.rbx, .var 64), (.r15, .ptr 7 0)] wT with vregs := [(.mm9, accV)] }

/-- **The last single row**: RBX its step, R12 its address, RAX its end, R8, R14 its offsets in `sums` and `eq`. -/
def c732 : Cut2 :=
  mkS 732 [(.rax, .var 88), (.rbx, .var 76), (.rbp, .var 62), (.r8, .var 77), (.r9, .lit 0), (.r12, .var 79),
    (.r14, .var 78), (.r15, .ptr 7 0)] (⟨0, 16, 8, .ptr 7 0⟩ :: ⟨0, 56, 8, .var 56⟩ :: ⟨0, 64, 8, .var 57⟩ :: acc4 ++ wC)

/-- **The epilogue**. -/
def c938 : Cut2 := mkS 938 [] (wOf slotW)

/-! ## A pair's code -/

/-- The words that the pair's cuts share. -/
def wP : List Write := [
    ⟨0, 16, 8, .ptr 7 0⟩, ⟨0, 24, 8, .var 39⟩, ⟨0, 32, 8, .var 54⟩, ⟨0, 40, 8, .var 29⟩, ⟨0, 48, 8, .var 55⟩, ⟨0, 56, 8, .var 56⟩,
     ⟨0, 64, 8, .var 57⟩, ⟨0, 72, 8, .var 58⟩, ⟨0, 80, 8, .var 59⟩, ⟨0, 88, 8, .var 60⟩, ⟨0, 104, 8, .var 162⟩, ⟨0, 112, 8, .var 166⟩,
     ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .var 61⟩, ⟨0, 168, 8, .var 62⟩, ⟨0, 176, 8, .var 63⟩, ⟨0, 184, 8, .var 64⟩, ⟨0, 376, 8, .var 163⟩,
     ⟨0, 384, 8, .var 164⟩, ⟨0, 392, 8, .var 165⟩, ⟨0, 400, 8, .var 167⟩, ⟨10, 8, 8, .var 180⟩, ⟨10, 16, 8, .var 181⟩, ⟨10, 24, 8, .var 182⟩,
     ⟨10, 32, 8, .var 183⟩, ⟨10, 40, 8, .var 184⟩, ⟨10, 48, 8, .var 185⟩, ⟨10, 56, 8, .var 186⟩, ⟨10, 64, 8, .var 187⟩, ⟨10, 72, 8, .var 188⟩,
     ⟨10, 80, 8, .var 189⟩, ⟨10, 88, 8, .var 190⟩, ⟨10, 96, 8, .var 191⟩]

/-- Three times an index, as `lea` computes it. -/
def x3 (a : Sym) : Sym := .bin .add .W64 a (.bin .mul .W64 a (.lit 2))

def ad (a b : Sym) : Sym := .bin .add .W64 a b

def ml (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)

/-- The pair's first step. -/
def tS : Sym := ad (.var 60) (.var 65)

/-- The addresses of the pair's elements and rows, as the code computes them. -/
def alP : List (Sym × Nat × Int) := [(ad (.var 53) (ml (x3 (.bin .and .W32 (.var 65) (.lit 14))) 8), 16, -72),
  (ad (ad (.var 53) (.lit 72)) (ml (x3 (.bin .and .W32 (ad tS (.lit 1)) (.lit 15))) 8), 16, 24),
  (ad (.var 45) (ml (x3 (.bin .shr .W64 tS (.lit 4))) 8), 17, 0),
  (ad (.var 66) (ad (.var 47) (.var 58)), 18, 40),
  (ad (.var 66) (ad (.var 49) (.var 58)), 19, 40),
  (ad (ad (.var 59) (.var 51)) (ml (.var 66) 2), 20, 88),
  (ad (.var 54) (ml (.var 66) 4), 21, 0)]

def mkQ (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsP, ro := roP, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10, 21], aliases := alP ++ alS, regs, words := words ++ wS }

def mkP (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := mkQ i regs (words ++ (wP ++ wOf pairW))

/-- **The bounds' checks done**: RAX `t / 16`, RDI `t + 1`. -/
def c188' : Cut2 :=
  { mkQ 188 [
    (.rax, .bin .shr .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 4)), (.rbx, .var 83), (.rcx, .var 82),
     (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)), (.rbp, .var 85), (.rsp, .ptr 0 8), (.r10, .var 65), (.r11, .var 81),
     (.r12, .var 66), (.r14, .var 160), (.r15, .ptr 7 0)] ([
    ⟨0, 96, 8, .var 161⟩] ++ wP) with
    vregs := [
    (.mm0, [.var 168, .var 169, .var 170, .var 171])] }

def c188 : Cut2 := pairW.foldl learn c188'

def c215 : Cut2 :=
  { mkP 215 [
    (.rax, .var 135), (.rbx, .var 83), (.rcx, .var 82), (.rsi, .var 53), (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)),
     (.rbp, .var 85), (.rsp, .ptr 0 8), (.r9, .var 84), (.r12, .var 66), (.r14, .var 102), (.r15, .var 108)] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩,
     ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 100, .var 101]), (.mm1, [.var 200, .var 201]), (.mm3, [.var 202, .var 203]), (.mm4, [.var 204, .var 205]),
     (.mm5, [.var 133, .var 134]), (.mm6, [.var 206, .var 207]), (.mm8, [.var 208, .var 209]), (.mm9, [.var 106, .var 107])] }

def c240 : Cut2 :=
  { mkP 240 [
    (.rax, .var 135), (.rbx, .var 83), (.rcx, .var 82), (.rsi, .var 53), (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)),
     (.rbp, .var 85), (.rsp, .ptr 0 8), (.r8, .var 200), (.r9, .var 84), (.r11, .var 201), (.r12, .var 66)] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩,
     ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 202, .var 203]), (.mm1, [.var 204, .var 205]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm3, [.var 206, .var 207]), (.mm4, [.var 208, .var 209]), (.mm5, [.var 133, .var 134]), (.mm8, [.var 210, .var 211]),
     (.mm9, [.var 106, .var 107]), (.mm10, [.var 108, .var 212])] }

def c289 : Cut2 :=
  { mkP 289 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 200),
     (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)), (.rsp, .ptr 0 8),
     (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r10, .bin .add .W64 (.var 53) (.lit 72)), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 201⟩, ⟨0, 128, 8, .var 202⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩,
     ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 203, .var 204]), (.mm1, [.var 205, .var 206]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm4, [.lit 0, .var 207]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 208]), (.mm7, [.var 209, .var 210]),
     (.mm8, [.var 211, .var 212]), (.mm9, [.var 106, .var 107]), (.mm10, [.var 108, .var 213]), (.mm12, [.var 214, .var 215])] }

def c317 : Cut2 :=
  { mkP 317 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 200),
     (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)), (.rsp, .ptr 0 8),
     (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r10, .bin .add .W64 (.var 53) (.lit 72)), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 201⟩, ⟨0, 128, 8, .var 202⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩,
     ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 203, .var 204]), (.mm1, [.lit 0, .var 205]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm4, [.lit 0, .var 206]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 207]), (.mm7, [.var 208, .var 209]),
     (.mm8, [.var 210, .var 211]), (.mm9, [.var 106, .var 107]), (.mm10, [.var 108, .var 212]), (.mm11, [.var 213, .var 214]),
     (.mm12, [.var 215, .var 216])] }

def c331 : Cut2 :=
  { mkP 331 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 200),
     (.rdi, .bin .add .W64 (.bin .add .W64 (.var 60) (.var 65)) (.lit 1)), (.rsp, .ptr 0 8),
     (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r10, .bin .add .W64 (.var 53) (.lit 72)), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 201⟩, ⟨0, 128, 8, .var 202⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩,
     ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 203, .var 204]), (.mm1, [.var 205, .var 206]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm4, [.var 207, .var 208]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 209]), (.mm7, [.var 210, .var 211]),
     (.mm8, [.var 212, .var 213]), (.mm9, [.var 106, .var 107]), (.mm10, [.var 108, .var 214])] }

def c360 : Cut2 :=
  { mkP 360 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rbx, .var 200), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 201), (.rbp, .var 202),
     (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r11, .var 105), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 203⟩, ⟨0, 128, 8, .var 204⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩,
     ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 103, .var 104]), (.mm1, [.var 205, .var 206]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm3, [.var 207, .var 208]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 209]), (.mm7, [.var 210, .var 211]),
     (.mm8, [.var 212, .var 213]), (.mm9, [.var 214, .var 215]), (.mm10, [.var 108, .var 216]), (.mm11, [.var 217, .var 218]),
     (.mm13, [.var 219, .var 220])] }

def c380 : Cut2 :=
  { mkP 380 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rbx, .var 200), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 201), (.rbp, .var 202),
     (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 203⟩, ⟨0, 128, 8, .var 204⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 224, 8, .var 205⟩, ⟨0, 296, 8, .var 65⟩,
     ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 206, .var 207]), (.mm1, [.var 208, .var 209]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm3, [.var 210, .var 211]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 212]), (.mm7, [.var 213, .var 214]),
     (.mm8, [.var 215, .var 216]), (.mm9, [.var 217, .var 218]), (.mm10, [.var 219, .var 220])] }

def c414 : Cut2 :=
  { mkP 414 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rbx, .var 200), (.rcx, .var 201), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 111),
     (.rbp, .var 202), (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r12, .var 66),
     (.r15, .bin .add .W64 (.var 59) (.var 51))] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 203⟩, ⟨0, 128, 8, .var 204⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 192, 8, .var 205⟩, ⟨0, 216, 8, .var 111⟩,
     ⟨0, 224, 8, .var 206⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 207, .var 208]), (.mm1, [.var 209, .var 210]), (.mm2, [.lit 7815787534036572928, .lit 14112292170975327407]),
     (.mm3, [.var 211, .var 212]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 213]), (.mm7, [.var 214, .var 215]),
     (.mm8, [.var 109, .var 110]), (.mm9, [.var 216, .var 217]), (.mm10, [.var 218, .lit 0]), (.mm11, [.var 219, .var 220]),
     (.mm13, [.var 221, .var 222]), (.mm14, [.var 223, .var 109])] }

def c442 : Cut2 :=
  { mkP 442 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rbx, .var 200), (.rcx, .var 201), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rsi, .var 111),
     (.rbp, .var 202), (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r11, .var 203), (.r12, .var 66)] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 204⟩, ⟨0, 128, 8, .var 205⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 192, 8, .var 206⟩, ⟨0, 216, 8, .var 111⟩,
     ⟨0, 224, 8, .var 207⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 208, .var 209]), (.mm1, [.lit 0, .var 210]), (.mm3, [.var 211, .var 212]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm5, [.var 133, .var 134]), (.mm6, [.var 135, .var 213]),
     (.mm7, [.var 214, .var 215]), (.mm8, [.var 109, .var 110]), (.mm9, [.var 216, .var 217]), (.mm10, [.var 218, .lit 0]),
     (.mm11, [.var 219, .var 220]), (.mm13, [.var 221, .var 222]), (.mm14, [.var 223, .var 109])] }

def c461 : Cut2 :=
  { mkP 461 [
    (.rax, .bin .add .W64 (.var 47) (.var 58)), (.rbx, .var 200), (.rcx, .var 201), (.rdx, .bin .add .W64 (.var 49) (.var 58)), (.rdi, .var 117),
     (.rbp, .var 202), (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r12, .var 66)] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 203⟩, ⟨0, 128, 8, .var 204⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 192, 8, .var 205⟩, ⟨0, 208, 8, .var 117⟩,
     ⟨0, 216, 8, .var 111⟩, ⟨0, 224, 8, .var 206⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩,
     ⟨0, 368, 8, .var 171⟩] with
    vregs := [
    (.mm0, [.var 207, .var 208]), (.mm1, [.var 209, .var 210]), (.mm3, [.var 211, .var 212]),
     (.mm4, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm7, [.var 115, .var 116]), (.mm8, [.var 109, .var 110]),
     (.mm9, [.var 213, .var 214]), (.mm10, [.var 215, .lit 0]), (.mm11, [.var 216, .var 217]), (.mm12, [.var 111, .lit 0]),
     (.mm13, [.var 218, .var 219]), (.mm14, [.var 220, .var 109])] }

def c565 : Cut2 :=
  { mkP 565 [
    (.rax, .var 200), (.rbx, .var 201), (.rcx, .var 120), (.rdx, .var 66), (.rsi, .var 202), (.rdi, .var 115), (.rbp, .var 109), (.rsp, .ptr 0 8),
     (.r8, .var 118), (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r10, .var 112), (.r11, .var 203), (.r12, .var 204),
     (.r14, .var 205), (.r15, .var 206)] [
    ⟨0, 96, 8, .var 161⟩, ⟨0, 120, 8, .var 207⟩, ⟨0, 128, 8, .var 208⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 192, 8, .var 209⟩, ⟨0, 200, 8, .var 114⟩,
     ⟨0, 208, 8, .var 117⟩, ⟨0, 216, 8, .var 111⟩, ⟨0, 296, 8, .var 65⟩, ⟨0, 328, 8, .var 210⟩, ⟨0, 336, 8, .var 211⟩, ⟨0, 344, 8, .var 168⟩,
     ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩, ⟨0, 368, 8, .var 171⟩, ⟨21, 0, 8, .var 234⟩, ⟨21, 8, 8, .var 235⟩, ⟨21, 16, 8, .var 236⟩,
     ⟨21, 24, 8, .var 109⟩, ⟨21, 32, 8, .var 110⟩, ⟨21, 40, 8, .var 111⟩, ⟨21, 48, 8, .var 115⟩, ⟨21, 56, 8, .var 116⟩, ⟨21, 64, 8, .var 117⟩,
     ⟨21, 72, 8, .var 237⟩, ⟨21, 80, 8, .var 238⟩, ⟨21, 88, 8, .var 239⟩, ⟨21, 96, 8, .var 240⟩, ⟨21, 104, 8, .var 241⟩, ⟨21, 112, 8, .var 242⟩,
     ⟨21, 120, 8, .var 112⟩, ⟨21, 128, 8, .var 113⟩, ⟨21, 136, 8, .var 114⟩, ⟨21, 144, 8, .var 118⟩, ⟨21, 152, 8, .var 119⟩, ⟨21, 160, 8, .var 120⟩,
     ⟨21, 168, 8, .var 243⟩, ⟨21, 176, 8, .var 244⟩] with
    vregs := [
    (.mm0, [.var 212, .var 213]), (.mm1, [.var 214, .var 215]), (.mm2, [.var 216, .var 217]), (.mm4, [.var 218, .var 219]),
     (.mm6, [.var 220, .var 221]), (.mm7, [.var 222, .var 223]), (.mm8, [.var 224, .var 225]), (.mm9, [.var 226, .var 227]),
     (.mm10, [.var 228, .var 229]), (.mm11, [.var 230, .var 231]), (.mm13, [.var 232, .var 233]), (.mm14, [.var 111, .var 115])] }

def c633 : Cut2 :=
  { mkP 633 [
    (.rax, .var 200), (.rcx, .var 201), (.rdx, .var 202), (.rsi, .var 39), (.rsp, .ptr 0 8), (.r8, .var 203),
     (.r9, .bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))), (.r10, .var 65), (.r12, .var 66), (.r13, .var 161), (.r14, .var 204),
     (.r15, .var 205)] [
    ⟨0, 120, 8, .var 206⟩, ⟨0, 128, 8, .var 207⟩, ⟨0, 136, 8, .var 160⟩, ⟨0, 344, 8, .var 168⟩, ⟨0, 352, 8, .var 169⟩, ⟨0, 360, 8, .var 170⟩,
     ⟨0, 368, 8, .var 171⟩, ⟨21, 0, 8, .var 231⟩, ⟨21, 8, 8, .var 232⟩, ⟨21, 16, 8, .var 233⟩, ⟨21, 24, 8, .var 109⟩, ⟨21, 32, 8, .var 110⟩,
     ⟨21, 40, 8, .var 111⟩, ⟨21, 48, 8, .var 115⟩, ⟨21, 56, 8, .var 116⟩, ⟨21, 64, 8, .var 117⟩, ⟨21, 72, 8, .var 234⟩, ⟨21, 80, 8, .var 235⟩,
     ⟨21, 88, 8, .var 236⟩, ⟨21, 96, 8, .var 237⟩, ⟨21, 104, 8, .var 238⟩, ⟨21, 112, 8, .var 239⟩, ⟨21, 120, 8, .var 112⟩, ⟨21, 128, 8, .var 113⟩,
     ⟨21, 136, 8, .var 114⟩, ⟨21, 144, 8, .var 118⟩, ⟨21, 152, 8, .var 119⟩, ⟨21, 160, 8, .var 120⟩, ⟨21, 168, 8, .var 240⟩, ⟨21, 176, 8, .var 241⟩,
     ⟨21, 184, 8, .var 242⟩] with
    vregs := [
    (.mm0, [.lit 0, .var 208]), (.mm1, [.var 209, .var 210]), (.mm2, [.var 211, .var 212]), (.mm4, [.var 213, .var 214, .lit 0, .lit 0]),
     (.mm6, [.var 215, .var 216]), (.mm7, [.var 217, .var 218]), (.mm8, [.var 219, .var 220]), (.mm9, [.var 221, .var 222, .lit 0, .lit 0]),
     (.mm10, [.var 223, .var 224]), (.mm11, [.var 225, .var 226]), (.mm12, [.var 227, .var 228]), (.mm13, [.var 229, .var 230])] }

/-- **The pair's end**: the rows written, the sums' new words. -/
def c697 : Cut2 :=
  { mkQ 697 [
    (.rsp, .ptr 0 8), (.r9, .bin .add .W64 (.bin .add .W64 (.var 54) (.bin .mul .W64 (.var 66) (.lit 4))) (.lit 192)),
     (.r10, .bin .add .W64 (.var 65) (.lit 2)), (.r12, .bin .add .W64 (.var 66) (.lit 48)), (.r14, .var 200), (.r15, .ptr 7 0)] [
    ⟨0, 16, 8, .ptr 7 0⟩, ⟨0, 24, 8, .var 39⟩, ⟨0, 32, 8, .var 54⟩, ⟨0, 40, 8, .var 29⟩, ⟨0, 48, 8, .var 55⟩, ⟨0, 56, 8, .var 56⟩,
     ⟨0, 64, 8, .var 57⟩, ⟨0, 72, 8, .var 58⟩, ⟨0, 80, 8, .var 59⟩, ⟨0, 88, 8, .var 60⟩, ⟨0, 96, 8, .var 201⟩, ⟨0, 104, 8, .var 202⟩,
     ⟨0, 112, 8, .var 203⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 160, 8, .var 61⟩, ⟨0, 168, 8, .var 62⟩, ⟨0, 176, 8, .var 63⟩, ⟨0, 184, 8, .var 64⟩,
     ⟨0, 376, 8, .var 204⟩, ⟨0, 384, 8, .var 205⟩, ⟨0, 392, 8, .var 206⟩, ⟨0, 400, 8, .var 207⟩, ⟨21, 0, 8, .var 212⟩, ⟨21, 8, 8, .var 213⟩,
     ⟨21, 16, 8, .var 214⟩, ⟨21, 24, 8, .var 109⟩, ⟨21, 32, 8, .var 110⟩, ⟨21, 40, 8, .var 111⟩, ⟨21, 48, 8, .var 115⟩, ⟨21, 56, 8, .var 116⟩,
     ⟨21, 64, 8, .var 117⟩, ⟨21, 72, 8, .var 215⟩, ⟨21, 80, 8, .var 216⟩, ⟨21, 88, 8, .var 217⟩, ⟨21, 96, 8, .var 218⟩, ⟨21, 104, 8, .var 219⟩,
     ⟨21, 112, 8, .var 220⟩, ⟨21, 120, 8, .var 112⟩, ⟨21, 128, 8, .var 113⟩, ⟨21, 136, 8, .var 114⟩, ⟨21, 144, 8, .var 118⟩, ⟨21, 152, 8, .var 119⟩,
     ⟨21, 160, 8, .var 120⟩, ⟨21, 168, 8, .var 221⟩, ⟨21, 176, 8, .var 222⟩, ⟨21, 184, 8, .var 223⟩, ⟨10, 8, 8, .var 224⟩, ⟨10, 16, 8, .var 225⟩,
     ⟨10, 24, 8, .var 226⟩, ⟨10, 32, 8, .var 227⟩, ⟨10, 40, 8, .var 228⟩, ⟨10, 48, 8, .var 229⟩, ⟨10, 56, 8, .var 230⟩, ⟨10, 64, 8, .var 231⟩,
     ⟨10, 72, 8, .var 232⟩, ⟨10, 80, 8, .var 233⟩, ⟨10, 88, 8, .var 234⟩, ⟨10, 96, 8, .var 235⟩] with
    vregs := [
    (.mm9, [.var 208, .var 209, .var 210, .var 211])] }

/-! ## The last single row's code -/

/-- Its regions: `16` the element of `mu`, `17` `pack`'s, `18` to `20` the step's of `eq`, `input_sums`, `sums`, `21` the row. -/
def rsO : List (Nat × Nat) := rsS ++ [(70, 24), (71, 24), (72, 24), (73, 24), (74, 48), (75, 96)]

/-- The words of the step's elements. -/
def oddW : List (Nat × Nat × Nat) :=
  let el := fun (r o j : Nat) ↦ [(r, o, j), (r, o + 8, j + 1), (r, o + 16, j + 2)]
  el 16 0 100 ++ (el 17 0 106 ++ (el 18 0 109 ++ (el 19 0 115 ++ (el 20 0 121 ++ el 20 24 127))))

/-- The words that its cuts share. -/
def wO : List Write := [
    ⟨0, 16, 8, .ptr 7 0⟩, ⟨0, 24, 8, .var 39⟩, ⟨0, 40, 8, .var 29⟩, ⟨0, 48, 8, .var 55⟩, ⟨0, 56, 8, .var 56⟩, ⟨0, 64, 8, .var 57⟩,
     ⟨0, 72, 8, .var 58⟩, ⟨0, 80, 8, .var 59⟩, ⟨0, 88, 8, .var 60⟩, ⟨0, 96, 8, .var 161⟩, ⟨0, 104, 8, .var 162⟩, ⟨0, 112, 8, .var 166⟩,
     ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 296, 8, .var 168⟩, ⟨0, 304, 8, .var 169⟩, ⟨0, 312, 8, .var 170⟩, ⟨0, 320, 8, .var 171⟩, ⟨0, 376, 8, .var 163⟩,
     ⟨0, 384, 8, .var 164⟩, ⟨0, 392, 8, .var 165⟩, ⟨0, 400, 8, .var 167⟩, ⟨10, 8, 8, .var 180⟩, ⟨10, 16, 8, .var 181⟩, ⟨10, 24, 8, .var 182⟩,
     ⟨10, 32, 8, .var 183⟩, ⟨10, 40, 8, .var 184⟩, ⟨10, 48, 8, .var 185⟩, ⟨10, 56, 8, .var 186⟩, ⟨10, 64, 8, .var 187⟩, ⟨10, 72, 8, .var 188⟩,
     ⟨10, 80, 8, .var 189⟩, ⟨10, 88, 8, .var 190⟩, ⟨10, 96, 8, .var 191⟩]

/-- The addresses of the step's elements and row, as the code computes them. -/
def alO : List (Sym × Nat × Int) := [(ad (.var 53) (ml (x3 (.bin .and .W32 (.un .trunc .W32 (.var 76)) (.lit 15))) 8), 16, -72),
  (ad (.var 45) (ml (x3 (.bin .shr .W64 (.var 76) (.lit 4))) 8), 17, 0),
  (ad (.var 78) (.var 47), 18, 0),
  (ad (.var 78) (.var 49), 19, 0),
  (ad (.var 77) (.var 51), 20, 0),
  (.var 79, 21, 0)]

def mkO' (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsO, ro := roP, labels := labsB, dirty := dirtyF, bounds := bdB, born := [10, 21], aliases := alO ++ alS, regs
    words := words ++ (wO ++ wS) }

def mkO (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 := mkO' i regs (words ++ wOf oddW)

/-- **The bounds' checks done**. -/
def c751' : Cut2 :=
  mkO' 751 [
    (.rax, .var 88), (.rbx, .var 76), (.rcx, .var 81), (.rdx, .var 82), (.rdi, .bin .shr .W64 (.var 76) (.lit 4)), (.rbp, .var 62), (.rsp, .ptr 0 8),
     (.r8, .var 77), (.r9, .lit 0), (.r10, .var 85), (.r11, .var 83), (.r12, .var 79), (.r14, .var 78)] [
    ]

def c751 : Cut2 := oddW.foldl learn c751'

def c809 : Cut2 :=
  { mkO 809 [
    (.rax, .var 88), (.rbx, .var 76), (.rdx, .var 82), (.rsi, .bin .add .W64 (.var 77) (.var 51)), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77),
     (.r9, .lit 0), (.r11, .var 83), (.r12, .var 79), (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨0, 136, 8, .var 135⟩, ⟨0, 144, 8, .var 200⟩, ⟨0, 344, 8, .var 201⟩, ⟨0, 352, 8, .var 202⟩] with
    vregs := [
    (.mm0, [.var 108, .var 203]), (.mm1, [.var 204, .var 205]), (.mm3, [.var 108, .lit 0]), (.mm5, [.var 206, .var 207]), (.mm6, [.lit 0, .var 208]),
     (.mm7, [.var 100, .var 101]), (.mm8, [.var 106, .var 107]), (.mm9, [.var 133, .var 134]), (.mm10, [.lit 0, .var 209]),
     (.mm11, [.var 102, .lit 0]), (.mm12, [.var 102, .var 210]), (.mm13, [.var 211, .var 212]), (.mm14, [.var 213, .var 214])] }

def c850 : Cut2 :=
  { mkO 850 [
    (.rax, .var 88), (.rbx, .var 76), (.rcx, .var 200), (.rdx, .var 82), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77), (.r9, .lit 0),
     (.r11, .var 83), (.r12, .var 79), (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨0, 136, 8, .var 135⟩, ⟨0, 144, 8, .var 201⟩, ⟨0, 344, 8, .var 202⟩, ⟨0, 352, 8, .var 203⟩] with
    vregs := [
    (.mm0, [.var 204, .var 205]), (.mm2, [.var 206, .var 207]), (.mm4, [.var 208, .var 209]), (.mm5, [.var 210, .var 211]),
     (.mm6, [.lit 0, .var 212]), (.mm7, [.lit 0, .var 213]), (.mm9, [.var 133, .var 134]), (.mm10, [.lit 0, .var 214]),
     (.mm11, [.var 215, .var 216]), (.mm13, [.var 217, .var 218]), (.mm14, [.var 219, .var 220])] }

def c858 : Cut2 :=
  { mkO 858 [
    (.rax, .var 88), (.rbx, .var 76), (.rcx, .var 200), (.rdx, .var 82), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77), (.r9, .lit 0),
     (.r11, .var 83), (.r12, .var 79), (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨0, 136, 8, .var 135⟩, ⟨0, 144, 8, .var 201⟩, ⟨0, 344, 8, .var 202⟩, ⟨0, 352, 8, .var 203⟩] with
    vregs := [
    (.mm1, [.var 204, .var 205]), (.mm2, [.var 206, .var 207]), (.mm3, [.var 208, .var 209]), (.mm4, [.var 210, .var 211]),
     (.mm5, [.var 212, .var 213]), (.mm6, [.lit 0, .var 214]), (.mm7, [.lit 0, .var 215]), (.mm8, [.var 216, .var 217]),
     (.mm9, [.var 218, .var 219]), (.mm10, [.lit 0, .var 220]), (.mm11, [.var 221, .var 222]), (.mm13, [.var 223, .var 224]),
     (.mm14, [.var 225, .var 226])] }

def c877 : Cut2 :=
  { mkO 877 [
    (.rax, .var 88), (.rbx, .var 76), (.rdx, .var 82), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77), (.r9, .lit 0), (.r11, .var 83),
     (.r12, .var 79), (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨0, 136, 8, .var 135⟩, ⟨0, 144, 8, .var 200⟩, ⟨0, 344, 8, .var 201⟩, ⟨0, 352, 8, .var 202⟩] with
    vregs := [
    (.mm0, [.var 203, .var 204]), (.mm1, [.var 205, .var 206]), (.mm2, [.var 207, .var 208]), (.mm3, [.var 209, .var 210]),
     (.mm5, [.var 211, .var 212]), (.mm6, [.var 213, .var 214]), (.mm7, [.lit 0, .var 215]), (.mm8, [.var 216, .var 217]),
     (.mm9, [.var 218, .var 219]), (.mm10, [.var 220, .var 221]), (.mm11, [.var 222, .var 223]),
     (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407]), (.mm13, [.var 224, .var 225]), (.mm14, [.var 226, .var 227]),
     (.mm15, [.var 228, .var 229])] }

def c922 : Cut2 :=
  { mkO 922 [
    (.rax, .var 88), (.rbx, .var 76), (.rcx, .var 79), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77), (.r9, .lit 0), (.r12, .var 79),
     (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨21, 0, 8, .var 206⟩, ⟨21, 8, 8, .var 207⟩, ⟨21, 16, 8, .var 208⟩, ⟨21, 24, 8, .var 109⟩, ⟨21, 32, 8, .var 110⟩, ⟨21, 40, 8, .var 111⟩,
     ⟨21, 48, 8, .var 115⟩, ⟨21, 56, 8, .var 116⟩, ⟨21, 64, 8, .var 117⟩] with
    vregs := [
    (.mm0, [.var 200, .var 201]), (.mm1, [.var 202, .var 203]), (.mm3, [.var 204, .var 205]),
     (.mm12, [.lit 7815787534036572928, .lit 14112292170975327407])] }

def c932 : Cut2 :=
  { mkO 932 [
    (.rax, .var 88), (.rbx, .var 76), (.rcx, .var 79), (.rbp, .var 62), (.rsp, .ptr 0 8), (.r8, .var 77), (.r9, .lit 0), (.r12, .var 79),
     (.r14, .var 78), (.r15, .ptr 7 0)] [
    ⟨21, 0, 8, .var 200⟩, ⟨21, 8, 8, .var 201⟩, ⟨21, 16, 8, .var 202⟩, ⟨21, 24, 8, .var 109⟩, ⟨21, 32, 8, .var 110⟩, ⟨21, 40, 8, .var 111⟩,
     ⟨21, 48, 8, .var 115⟩, ⟨21, 56, 8, .var 116⟩, ⟨21, 64, 8, .var 117⟩, ⟨21, 72, 8, .var 203⟩, ⟨21, 80, 8, .var 204⟩, ⟨21, 88, 8, .var 205⟩] with
    vregs := [
    ] }

/-- The writes of a pair's code and of a single row's: the frame's locals, the slot, the rows. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 416), (10, 0, 104), (21, 0, 192)]

/-- The frame's locals. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 416)]

def limO : List (Nat × Nat × Nat) := [(0, 0, 416), (21, 0, 96)]

def cuts : List Nat :=
  [23, 48, 84, 96, 110, 111, 130, 131, 159, 188, 215, 240, 289, 317, 331, 360, 380, 414, 442, 461, 565, 633, 697, 705, 732, 751, 809, 850, 858, 877, 922, 932, 938, 948, 953, 958, 962, 967, 972, 977, 981, 986, 990]

/-! ## The names of the pair's limbs

The elements: `0`, `1` `mu`'s, `2` `pack`'s, `3`, `4` `eq`'s, `5`, `6` `input_sums`', `7`, `8` the `sums`' first ones, `9`, `10` their second ones, `11`
`gamma`; `24`, `25` the rows' `mu · pack`, `26`, `27` `sums₀ + gamma · sums₁`, `28`, `29` the rows' last elements. The names `60` to `71` are the slot's
words. -/

/-- A named limb's terms. -/
def D (i : Nat) : List Term :=
  match i / 3 with
  | 24 => redT [0] [2] (i % 3)
  | 25 => redT [1] [2] (i % 3)
  | 26 => (0, .v (21 + i % 3)) :: redT [11] [9] (i % 3)
  | 27 => (0, .v (24 + i % 3)) :: redT [11] [10] (i % 3)
  | 28 => redT [11] [26] (i % 3)
  | 29 => redT [11] [27] (i % 3)
  | _ => [(0, .v i)]

def nm215 : List (Nat × List Nat) := [
    (202, [0, 2]), (203, [1, 2]), (208, [6, 8]), (209, [7, 8])]

def nm240 : List (Nat × List Nat) := [
    (210, [6, 8]), (211, [7, 8]), (212, [6, 7])]

def nm289 : List (Nat × List Nat) := [
    (200, [74]), (201, [72]), (202, [73]), (207, [33, 34]), (208, [33, 34]), (209, [33, 35]), (210, [34, 35]), (211, [6, 8]), (212, [7, 8]),
     (213, [6, 7])]

def nm317 : List (Nat × List Nat) := [
    (200, [74]), (201, [72]), (202, [73]), (203, [78]), (204, [79]), (205, [78, 79]), (206, [33, 34]), (207, [33, 34]), (208, [33, 35]),
     (209, [34, 35]), (210, [6, 8]), (211, [7, 8]), (212, [6, 7]), (213, [80]), (214, [78, 79]), (215, [78, 80]), (216, [79, 80])]

def nm331 : List (Nat × List Nat) := [
    (200, [74]), (201, [72]), (202, [73]), (209, [33, 34]), (210, [33, 35]), (211, [34, 35]), (212, [6, 8]), (213, [7, 8]), (214, [6, 7])]

def nm360 : List (Nat × List Nat) := [
    (201, [74]), (203, [72]), (204, [73]), (207, [84]), (208, [85]), (209, [33, 34]), (210, [33, 35]), (211, [34, 35]), (212, [6, 8]), (213, [7, 8]),
     (216, [6, 7]), (217, [3, 5]), (218, [4, 5])]

def nm380 : List (Nat × List Nat) := [
    (201, [74]), (203, [72]), (204, [73]), (210, [84]), (211, [85]), (212, [33, 34]), (213, [33, 35]), (214, [34, 35])]

def nm414 : List (Nat × List Nat) := [
    (201, [74]), (203, [72]), (204, [73]), (205, [74]), (211, [84]), (212, [85]), (213, [33, 34]), (214, [33, 35]), (215, [34, 35]), (218, [74]),
     (221, [75]), (222, [76]), (223, [74])]

def nm442 : List (Nat × List Nat) := [
    (201, [74]), (203, [83]), (204, [72]), (205, [73]), (206, [74]), (208, [81]), (209, [82]), (210, [81, 82]), (211, [84]), (212, [85]),
     (213, [33, 34]), (214, [33, 35]), (215, [34, 35]), (218, [74]), (219, [81, 83]), (220, [82, 83]), (221, [75]), (222, [76]), (223, [74])]

def nm461 : List (Nat × List Nat) := [
    (201, [74]), (203, [72]), (204, [73]), (205, [74]), (211, [84]), (212, [85]), (215, [74]), (218, [75]), (219, [76]), (220, [74])]

def nm565 : List (Nat × List Nat) := [
    (202, [16, 19]), (203, [77]), (204, [86]), (206, [10, 13]), (209, [74]), (210, [9, 12]), (211, [10, 13]), (214, [86]), (215, [86]),
     (218, [9, 11]), (219, [10, 11]), (220, [15, 18]), (221, [16, 19]), (226, [72, 75]), (227, [73, 76]), (228, [84, 87]), (229, [85, 88]),
     (230, [84, 86]), (231, [85, 86]), (234, [72]), (235, [73]), (236, [74]), (237, [84]), (238, [85]), (239, [86]), (240, [75]), (241, [76]),
     (242, [77]), (243, [87]), (244, [88])]

def nm633 : List (Nat × List Nat) := [
    (204, [86, 89]), (205, [9, 12, 10, 13]), (208, [84, 87, 85, 88]), (217, [11, 14]), (218, [11, 14]), (225, [9, 12, 11, 14]),
     (226, [10, 13, 11, 14]), (227, [84, 87, 86, 89]), (228, [85, 88, 86, 89]), (231, [72]), (232, [73]), (233, [74]), (234, [84]), (235, [85]),
     (236, [86]), (237, [75]), (238, [76]), (239, [77]), (240, [87]), (241, [88]), (242, [89])]

def nm697 : List (Nat × List Nat) := [
    (212, [72]), (213, [73]), (214, [74]), (215, [84]), (216, [85]), (217, [86]), (218, [75]), (219, [76]), (220, [77]), (221, [87]), (222, [88]),
     (223, [89])]

def nm809 : List (Nat × List Nat) := [
    (200, [33, 34]), (202, [33, 34]), (203, [6, 7]), (206, [33, 35]), (207, [34, 35]), (208, [0, 1]), (209, [6, 7]), (210, [0, 1])]

def nm850 : List (Nat × List Nat) := [
    (200, [80]), (201, [33, 34]), (203, [33, 34]), (204, [78]), (205, [79]), (210, [33, 35]), (211, [34, 35]), (212, [0, 1]), (213, [78, 79]),
     (214, [6, 7]), (215, [78, 80]), (216, [79, 80])]

def nm858 : List (Nat × List Nat) := [
    (200, [80]), (201, [33, 34]), (203, [33, 34]), (212, [33, 35]), (213, [34, 35]), (214, [0, 1]), (215, [78, 79]), (220, [6, 7]), (221, [78, 80]),
     (222, [79, 80])]

def nm877 : List (Nat × List Nat) := [
    (200, [33, 34]), (202, [33, 34]), (211, [33, 35]), (212, [34, 35]), (215, [78, 79]), (222, [78, 80]), (223, [79, 80]), (228, [80]),
     (229, [78, 79])]

def nm922 : List (Nat × List Nat) := [
    (200, [74]), (201, [86]), (206, [72]), (207, [73]), (208, [74])]

def nm932 : List (Nat × List Nat) := [
    (200, [72]), (201, [73]), (202, [74]), (203, [84]), (204, [85]), (205, [86])]

def gs215 : List Nat := List.range' 200 10

def gs240 : List Nat := List.range' 200 13

def gs289 : List Nat := List.range' 200 16

def gs317 : List Nat := List.range' 200 17

def gs331 : List Nat := List.range' 200 15

def gs360 : List Nat := List.range' 200 21

def gs380 : List Nat := List.range' 200 21

def gs414 : List Nat := List.range' 200 24

def gs442 : List Nat := List.range' 200 24

def gs461 : List Nat := List.range' 200 21

def gs565 : List Nat := List.range' 200 45

def gs633 : List Nat := List.range' 200 43

def gs697 : List Nat := List.range' 200 36

def gs809 : List Nat := List.range' 200 15

def gs850 : List Nat := List.range' 200 21

def gs858 : List Nat := List.range' 200 27

def gs877 : List Nat := List.range' 200 30

def gs922 : List Nat := List.range' 200 9

def gs932 : List Nat := List.range' 200 6

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
