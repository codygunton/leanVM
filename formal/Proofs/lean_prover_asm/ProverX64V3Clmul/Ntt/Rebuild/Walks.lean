module

public import ProverX64V3Clmul.Ntt.Rebuild.Base
public import ProverX64V3Clmul.Ntt.BuiltRows.Walks
public meta import ProverX64V3Clmul.Ntt.BuiltRows.Walks
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure02
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Ntt.GatheredRun.SweepWalks
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the walks

`rows` builds again the sub-blocks of a codeword that nothing kept. A claim takes batches of 8 residues. For each batch
and each 8 lanes the closure fills a stage from the message, it runs `run_layers` once for each coset, and it copies
each live row to its sub-block, 8 lines of 64 bytes. Region `0` is the frame, 328 bytes from a callee's return address
to the entry's RSP. From `run_layers`' call to the count of the rows it starts 48 bytes lower, for the callee's
arguments. The cell is the worker's `SCRATCH`.

| walk | from | to |
| --- | --- | --- |
| `wE` | the entry | the call of `__tls_get_addr` |
| `wT`, `wA` | its return; the return of `register` | the borrow (34), or the call of `register` |
| `wB` | the borrow | the lines ready (84), the resize (55), or the call of `do_reserve_and_handle` |
| `wC`, `wD`, `wZ`, `wF` | the resize | the lines ready |
| `wG` | the lines ready | the first batch (104) |
| `wO`, `wY` | a batch, and its end (568) | its first 8 lanes (145); the next batch, or the end (575) |
| `wJ`, `wK`, `wW` | 8 lanes, the return of `Stage::fill`, their end (140) | the call; the first coset (173); the next |
| `wQ`, `wR`, `wV` | a coset, the return of `run_layers`, its end (168) | the call; the first row (226); the next |
| `wS`, `wP` | a row, and the end of a line | the first `memcpy` of the next line |
| `wM`, `wN` | its return, and the streamed line | the second `memcpy` of the line |
| `wU` | the return of the last one | the next row, or the end of the coset |
| `wX` | the end | the caller |

A line has one `memcpy` up to the next multiple of 64, one streamed line if it was on such a multiple, and one `memcpy`
of the rest. `LineW` names the registers of a line.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk reserveSym)
open ProverX64V3Clmul.Ntt.Deep (slotsOk cellV regL layL)

set_option Elab.async false

@[expose] public section

/-- The jumps, each with its target. -/
def jtB : List (Nat × Nat) :=
  [(31, 613), (33, 622), (42, 84), (47, 80), (54, 631), (62, 74), (86, 603), (90, 606), (93, 575), (110, 568),
   (138, 145), (144, 568), (156, 140), (166, 173), (172, 140), (203, 168), (208, 226), (225, 168), (231, 587),
   (232, 592), (260, 268), (302, 310), (345, 353), (388, 396), (431, 439), (474, 482), (517, 525), (558, 210),
   (566, 210), (574, 104), (591, 596), (602, 629), (605, 594), (612, 629), (615, 626), (621, 34), (625, 629),
   (639, 55), (641, 649), (643, 649)]

/-- The state byte's address, as the code writes it. -/
def cell32V : Sym := .bin .add .W64 (.reg .rax) (.bin .add .W64 (.label scratchDtpoffLabel) (.lit 32))

/-- The address of entry `RBX` of the list of live rows. -/
def liveI : Sym := .bin .add .W64 (.load 0 240 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))

def sE : SState := initRo [1, 2] [328, 64, 8] [(.rsp, .ptr 0 320), (.rdi, .ptr 1 0)] [] [] [(.load 1 0 8, 2, 0)]
def sT : SState := initRo [1] [328, 40] [(.rsp, .ptr 0 8)] [] [] [(cellV, 1, 0), (cell32V, 1, 32)]
def sA : SState := initRo [] [328, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def sB : SState := initRo [] [328, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def sC : SState := initRo [0, 1] [328, 40] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0)]
def sD : SState := initRo [1, 2] [328, 40, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] [(gotLabel "memset", 2)]
def sZ : SState := initRo [0] [328] [(.rsp, .ptr 0 8)]
def sF : SState := initRo [0] [328, 40, 64] [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)] [] [alignFactAt 2 0 32]
  [(.load 0 16 8, 1, 0)]
def sG : SState := initRo [1] [328, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
def sO : SState := initRo [1] [328, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 112 8, 1, 0)]
def sJ : SState := initRo [] [328] [(.rsp, .ptr 0 8)]
def sK : SState := initRo [1] [328, 72] [(.rsp, .ptr 0 8)] [] [] [(.load 0 64 8, 1, 0)]
def sQ : SState := initRo [1, 2, 3] [376, 48, 8, 8] [(.rsp, .ptr 0 56), (.rbx, .ptr 1 0)] [] []
  [(.load 0 208 8, 2, 0), (.load 0 200 8, 3, 0)]
def sR : SState := initRo [1] [376, 48] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def sS : SState := initRo [1, 2, 3, 4] [328, 8, 8, 8, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)] []
  [(.load 0 24 8, 2, 0), (.load 0 32 8, 3, 0), (liveI, 4, 0)]
def sM : SState := initRo [1] [328, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 1)]
/-- The state at the streamed line: regions `1` and `2` are the lines of the two sides, 64 bytes each. `a` is the first
one's address, as the code adds it. -/
def sN (h s : Reg64) (a : Sym) : SState :=
  initRo [2, 3] [328, 64, 64, 8] [(.rsp, .ptr 0 8)] [(gotLabel "memcpy", 3)] [alignFactAt 1 0 32]
    [(a, 1, 0), (.bin .add .W64 (.lit 32) a, 1, 32), (.bin .add .W64 (.reg s) (.reg h), 2, 0),
      (.bin .add .W64 (.reg s) (.bin .add .W64 (.reg h) (.lit 32)), 2, 32)]
def sP : SState := initRo [1, 2] [328, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 24 8, 1, 0), (.load 0 32 8, 2, 0)]
def sX : SState := initRo [] [328, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

sym_walk wE := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 0 sE

sym_walk wT := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [34, 622, 626] 28 sT

sym_walk wA := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [34, 622] 619 sA

sym_walk wB := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [55, 80, 84] 34 sB

sym_walk wC := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [55] 637 sC

sym_walk wD := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [74] 55 sD

sym_walk wZ := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [74] 68 sZ

sym_walk wF := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [84] 74 sF

sym_walk wG := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [104, 575, 603, 606] 84 sG

sym_walk wO := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [145, 568] 104 sO

sym_walk wJ := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 145 sJ

sym_walk wK := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [140, 173] 153 sK

sym_walk wQ := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 173 sQ

sym_walk wR := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [168, 226] 190 sR

sym_walk wS := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [587, 592] 226 sS

sym_walk wU := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [168, 226] 222 sJ

sym_walk wV := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [140, 173] 168 sJ

sym_walk wW := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [145, 568] 140 sJ

sym_walk wY := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [104, 575] 568 sJ

sym_walk wX := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 575 sX

sym_walk wM0 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [261] 258 sM

sym_walk wN0 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 261
  (sN .r13 .rbp (.bin .add .W64 (.reg .r15) (.reg .r13)))

sym_walk wP0 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 278 sP

sym_walk wM1 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [303] 300 sM

sym_walk wN1 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 303
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP1 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 321 sP

sym_walk wM2 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [346] 343 sM

sym_walk wN2 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 346
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP2 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 364 sP

sym_walk wM3 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [389] 386 sM

sym_walk wN3 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 389
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP3 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 407 sP

sym_walk wM4 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [432] 429 sM

sym_walk wN4 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 432
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP4 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 450 sP

sym_walk wM5 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [475] 472 sM

sym_walk wN5 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 475
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP5 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 493 sP

sym_walk wM6 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [518] 515 sM

sym_walk wN6 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 518
  (sN .rbx .r15 (.bin .add .W64 (.reg .rbx) (.reg .r13)))

sym_walk wP6 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 536 sP

sym_walk wM7 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [559] 556 sM

sym_walk wN7 := run ProverX64V3Clmul.Ntt.RunClosure02.code jtB [] 559
  (sN .r14 .rbp (.bin .add .W64 (.reg .r15) (.reg .r14)))

/-! ## The values -/

/-- `Stage::fill`. -/
def fillL : Label := "_RNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt5stageNtB2_5Stage4fill"

/-- The prologue's words. -/
def proWs : List (Nat × Sym) :=
  [(72, .reg .rdx), (56, .reg .rsi), (112, .load 1 8 8), (64, .load 1 16 8), (168, .load 1 24 8), (160, .load 1 32 8),
    (152, .load 1 40 8), (32, .load 1 48 8), (24, .load 1 56 8), (272, .reg .rbx), (280, .reg .r12), (288, .reg .r13),
    (296, .reg .r14), (304, .reg .r15), (312, .reg .rbp)]

/-- The cell's state byte, and its tests. -/
def stateV : Sym := .un (.zext .W8) .W32 (.load 1 32 1)
def cFirstV : SBool := .not (.cmp .eq .W32 (.bin .and .W32 stateV stateV) (.lit 0))
def cDeadV : SBool := .not (.cmp .eq .W32 stateV (.lit 1))
def cBusyV : SBool := .not (.cmp .eq .W64 (.load 1 0 8) (.lit 0))

/-- The words and the lines that a claim needs, the lines of the cell, and the tests on them. -/
def needV : Sym := .bin .shl .W64 (.reg .rbp) (.lit 7)
def linesV : Sym := .bin .shr .W64 needV (.lit 3)
def lenV : Sym := .load 1 24 8
def len8V : Sym := .bin .mul .W64 lenV (.lit 8)
def addV : Sym := .bin .sub .W64 linesV lenV
def freeV : Sym := .bin .sub .W64 (.load 1 8 8) lenV
def cEnoughV : SBool := .not (.cmp .ult .W64 len8V needV)
def cNoneV : SBool := .or (.cmp .ult .W64 linesV lenV) (.cmp .eq .W64 linesV lenV)
def cRoomV : SBool := .and (.not (.cmp .ult .W64 addV freeV)) (.not (.cmp .eq .W64 addV freeV))

/-- The registers that hold a claim's numbers from the borrow to the lines ready: the words, and the rows. -/
def keepRs : List (Reg64 × Sym) := [(.rbx, .reg .rbx), (.rbp, .reg .rbp)]

/-- The first new line, `memset`'s length, and after it the last line and its index. -/
def newV : Sym := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .r12) (.lit 6))
def zeroV : Sym := .bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.reg .r15)) (.reg .r13)) (.lit 6)
def lastV : Sym := .bin .add .W64 (.lit 18446744073709551552)
  (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.reg .r14)) (.lit 6)) (.reg .r13))
def lastN : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .r14) (.reg .r12)) (.lit 1)
def incV : Sym := .bin .add .W64 (.reg .r12) (.lit 1)
def cFewV : SBool := .cmp .ult .W64 (.reg .r14) (.lit 2)

/-- `a` is more than `b`. -/
def cMoreV (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- The words of the stage, and the frame's words from the first batch on. -/
def stageV : Sym := .bin .shl .W64 (.reg .rbp) (.lit 6)
def runWs : List (Nat × Sym) :=
  [(48, stageV), (88, .load 1 16 8), (104, .bin .add .W64 (.load 1 16 8) (.bin .mul .W64 stageV (.lit 8))),
    (128, .bin .add .W64 (.lit 24) (.load 0 64 8))]
def cIdleV : SBool := .not (.cmp .ult .W64 (.load 0 56 8) (.load 0 72 8))

/-- The first residue of a batch, the first word of residue `j`, and the batch's words. -/
def res0V : Sym := .bin .mul .W64 (.load 0 56 8) (.lit 8)
def resV (j : Nat) : Sym := .bin .mul .W64 (.bin .add .W64 res0V (.lit j)) (.load 1 0 8)
def octsV : Sym := .bin .shr .W64 (.load 1 0 8) (.lit 3)
def taskWs : List (Nat × Sym) :=
  [(120, octsV), (136, res0V), (232, .bin .mul .W64 res0V (.load 1 0 8)), (224, resV 1), (216, resV 2), (208, resV 3),
    (200, resV 4), (192, resV 5), (184, resV 6), (176, resV 7)]

/-- The end of the cosets' records. -/
def endV : Sym := .bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .add .W64 (.load 1 16 8)
  (.bin .mul .W64 (.load 1 16 8) (.lit 2))) (.lit 4))
def cNoCosetV : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)

/-- `run_layers`' arguments. -/
def layWs : List (Nat × Sym) :=
  [(8, .lit 64), (16, .load 3 0 8), (24, .load 3 0 8), (32, .load 1 16 8), (40, .load 1 32 8), (48, .load 1 40 8)]

/-- The rows of a coset to copy: the fewer of its sub-blocks and of its live rows. -/
def subsV : Sym :=
  .ite (.not (.cmp .ult .W64 (.load 1 8 8) (.load 1 0 8))) (.bin .sub .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 0)
def rowsV : Sym := .ite (.cmp .ult .W64 (.load 1 40 8) subsV) (.load 1 40 8) subsV
def cNoRowV : SBool := .cmp .eq .W64 (.bin .and .W64 rowsV rowsV) (.lit 0)

/-- A live row's first word, and the tests on it. -/
def rowV : Sym := .bin .shl .W64 (.load 4 0 8) (.lit 6)
def cRowEqV : SBool := .cmp .eq .W64 rowV (.load 0 48 8)

/-- The address of a line in the rows built: `b` is the word with their address, `w` the sub-block's first word, `o` the
frame's slot with the residue's first word. -/
def dstV (b : Nat) (w : Sym) (o : Nat) : Sym := .bin .add .W64 (.load 0 40 8)
  (.bin .add .W64 (.bin .add .W64 (.load b 0 8) (.bin .shl .W64 w (.lit 3))) (.bin .mul .W64 (.load 0 o 8) (.lit 8)))
/-- The bytes from `a` to the next multiple of 64. -/
def headV (a : Sym) : Sym := .bin .sub .W64
  (.bin .and .W64 (.bin .add .W64 (.lit 56) a) (.lit 18446744073709551552)) a
/-- The bytes of the line after them. -/
def tailV (a : Sym) : Sym := .bin .sub .W64 (.lit 64) (headV a)
def posV : Sym := .bin .add .W64 (.load 0 256 8) (.reg .rbx)

/-- **The registers of a line's copy**: the directives after the first `memcpy`, at the streamed line, and after the
second `memcpy`; the line in the rows built, the bytes to the next multiple of 64, the line in the scratch, the bytes
after them; and the streamed address. -/
structure LineW where
  mid : Nat
  str : Nat
  ret : Nat
  d : Reg64
  h : Reg64
  s : Reg64
  r : Reg64
  a : Sym

def lineW : Nat → LineW
  | 0 => ⟨258, 261, 278, .r15, .r13, .rbp, .r14, (.bin .add .W64 (.reg .r15) (.reg .r13))⟩
  | 1 => ⟨300, 303, 321, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | 2 => ⟨343, 346, 364, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | 3 => ⟨386, 389, 407, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | 4 => ⟨429, 432, 450, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | 5 => ⟨472, 475, 493, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | 6 => ⟨515, 518, 536, .r13, .rbx, .r15, .r14, (.bin .add .W64 (.reg .rbx) (.reg .r13))⟩
  | _ => ⟨556, 559, 222, .r15, .r14, .rbp, .r13, (.bin .add .W64 (.reg .r15) (.reg .r14))⟩

/-- What a line's copy keeps, or takes for the next one: `g` is the region of `memcpy`'s slot. -/
def keepL (j g : Nat) : List (Reg64 × Sym) :=
  if j = 7 then [(.rbx, .bin .add .W64 (.load 0 264 8) (.lit 1))]
  else [(.rbx, .load g 0 8), (.rbp, .reg .rbp), (.r12, .reg .r12)]
/-- What the first part of a line keeps. -/
def keepM (j : Nat) : List (Reg64 × Sym) := if j = 7 then [] else [(.rbp, .reg .rbp), (.r12, .reg .r12)]

/-- The second `memcpy`'s arguments: `f` is 64 after a streamed line, or 0. -/
def callRs (L : LineW) (f : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, .bin .add .W64 (.bin .or .W64 f (.reg L.h)) (.reg L.d)),
    (.rsi, .bin .add .W64 (.bin .or .W64 f (.reg L.h)) (.reg L.s)), (.rdx, .bin .and .W32 (.reg L.r) (.lit 56))]
def fullV (L : LineW) : Sym := .bin .and .W64 (.reg L.r) (.lit 64)

/-- The first `memcpy`'s arguments, and the line's registers. -/
def firstRs (L : LineW) (a s : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rdi, a), (.rsi, s), (.rdx, headV a), (L.d, a), (L.h, headV a), (L.s, s), (L.r, tailV a)]

/-- **A streamed line**: region `1` has the bytes of region `2`. -/
def streamOk (S : SState) : Bool :=
  (List.range 8).all (fun i => ProverX64V3Clmul.Runtime.wroteAt 1 (8 * i) 8 (.load 2 (8 * i : Nat) 8) S.mem) &&
    ProverX64V3Clmul.Trace.writesIn [0, 1] S && ProverX64V3Clmul.Runtime.keepsOff 0 328 [(0, 8)] S.mem

/-- **The borrow's leaf** writes the cell's address in the frame, and the borrow flag. -/
def takenOk (S : SState) : Bool :=
  ProverX64V3Clmul.Runtime.wroteAt 0 16 8 (.ptr 1 0) S.mem && ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 328 [(0, 8), (16, 24)] S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(0, 8)] S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit 18446744073709551615) S.mem

end

public section

/-! ## The leaves -/

open ProverX64V3Clmul.Ntt.RunClosure02 (code)

theorem wE_ok : ∃ S0, run code jtB [] 0 sE = some [⟨[], S0, .call "__tls_get_addr@PLT" 28⟩] ∧
    slotsOk 328 0 proWs S0 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .label scratchTlsIndexLabel), (.rbp, .load 2 0 8)] S0 = true :=
  ⟨wE.S0, wE, by decide +kernel⟩

theorem wT_ok : ∃ S0 S1 S2, run code jtB [34, 622, 626] 28 sT = some
      [⟨[(cDeadV, true), (cFirstV, true)], S0, .at 626⟩, ⟨[(cDeadV, false), (cFirstV, true)], S1, .call regL 619⟩,
        ⟨[(cBusyV, true), (cFirstV, false)], S2, .at 622⟩, ⟨[(cBusyV, false), (cFirstV, false)], S2, .at 34⟩] ∧
    (slotsOk 328 0 [] S1 = true ∧
      regsOk [(.rsp, .ptr 0 0), (.rdi, cellV), (.r14, cellV), (.rbp, .reg .rbp)] S1 = true) ∧
    slotsOk 328 0 [] S2 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r14, cellV), (.rbp, .reg .rbp)] S2 = true :=
  ⟨wT.S0, wT.S1, wT.S2, wT, by decide +kernel⟩

theorem wA_ok : ∃ S0, run code jtB [34, 622] 619 sA = some
      [⟨[(.cmp .eq .W64 (.load 1 0 8) (.lit 0), true)], S0, .at 34⟩,
        ⟨[(.cmp .eq .W64 (.load 1 0 8) (.lit 0), false)], S0, .at 622⟩] ∧
    regsOk [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbp, .reg .rbp)] S0 = true ∧
    ProverX64V3Clmul.Trace.writesIn [1] S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(32, 33)] S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 32 1 (.lit 0) S0.mem = true :=
  ⟨wA.S0, wA, by decide +kernel⟩

theorem wB_ok : ∃ S0 S1 S2 S3, run code jtB [55, 80, 84] 34 sB = some
      [⟨[(cEnoughV, true)], S0, .at 84⟩, ⟨[(cNoneV, true), (cEnoughV, false)], S1, .at 80⟩,
        ⟨[(cRoomV, true), (cNoneV, false), (cEnoughV, false)], S2, .call reserveSym 637⟩,
        ⟨[(cRoomV, false), (cNoneV, false), (cEnoughV, false)], S3, .at 55⟩] ∧
    (takenOk S0 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rbx, needV), (.r13, len8V), (.r14, .ptr 1 0),
      (.rbp, .reg .rbp)] S0 = true) ∧
    (takenOk S2 = true ∧ regsOk [(.rsp, .ptr 0 0), (.rdi, .ptr 1 8), (.rsi, lenV), (.rdx, addV), (.rcx, .lit 64),
      (.r8, .lit 64), (.rbx, needV), (.r13, linesV), (.r14, addV), (.r15, lenV), (.r12, lenV),
      (.rbp, .reg .rbp)] S2 = true) ∧
    takenOk S3 = true ∧ regsOk [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0), (.rbx, needV), (.r13, linesV), (.r14, addV),
      (.r15, lenV), (.r12, lenV), (.rbp, .reg .rbp)] S3 = true :=
  ⟨wB.S0, wB.S1, wB.S2, wB.S3, wB, by decide +kernel⟩

theorem wC_ok : ∃ S0, run code jtB [55] 637 sC = some [⟨[], S0, .at 55⟩] ∧ S0.mem = [] ∧
    regsOk ((.rsp, .ptr 0 8) :: (.rcx, .load 0 16 8) :: (.r12, lenV) :: (.r13, .reg .r13) :: (.r14, .reg .r14) ::
      (.r15, .reg .r15) :: keepRs) S0 = true :=
  ⟨wC.S0, wC, by decide +kernel⟩

theorem wD_ok : ∃ S0 S1, run code jtB [74] 55 sD = some
      [⟨[(cFewV, true)], S0, .at 74⟩, ⟨[(cFewV, false)], S1, .callAt (.load 2 0 8) 68⟩] ∧
    (S0.mem = [] ∧ regsOk ((.rsp, .ptr 0 8) :: (.rdi, newV) :: (.r12, .reg .r12) :: keepRs) S0 = true) ∧
    slotsOk 328 0 [] S1 = true ∧
      regsOk ((.rsp, .ptr 0 0) :: (.rdi, newV) :: (.rsi, .lit 0) :: (.rdx, zeroV) :: (.r14, .reg .r14) ::
        (.r12, .reg .r12) :: (.r13, .load 1 16 8) :: keepRs) S1 = true :=
  ⟨wD.S0, wD.S1, wD, by decide +kernel⟩

theorem wZ_ok : ∃ S0, run code jtB [74] 68 sZ = some [⟨[], S0, .at 74⟩] ∧ S0.mem = [] ∧
    regsOk ((.rsp, .ptr 0 8) :: (.rdi, lastV) :: (.r12, lastN) :: keepRs) S0 = true :=
  ⟨wZ.S0, wZ, by decide +kernel⟩

theorem wF_ok : ∃ S0, run code jtB [84] 74 sF = some [⟨[], S0, .at 84⟩] ∧
    regsOk ((.rsp, .ptr 0 8) :: (.r13, .bin .shl .W64 incV (.lit 3)) :: (.r14, .load 0 16 8) :: keepRs) S0 = true ∧
    ProverX64V3Clmul.Trace.writesIn [1, 2] S0 = true ∧
    ProverX64V3Clmul.Runtime.keepsOff 1 40 [(24, 32)] S0.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 1 24 8 incV S0.mem = true :=
  ⟨wF.S0, wF, by decide +kernel⟩

/-- **From the lines ready to the first batch.** -/
theorem wG_ok : ∃ S0 S1 S2 S3, run code jtB [104, 575, 603, 606] 84 sG = some
      [⟨[(cMoreV (.reg .rbx) (.reg .r13), true)], S0, .at 603⟩,
        ⟨[(cMoreV stageV (.reg .rbx), true), (cMoreV (.reg .rbx) (.reg .r13), false)], S1, .at 606⟩,
        ⟨[(cIdleV, true), (cMoreV stageV (.reg .rbx), false), (cMoreV (.reg .rbx) (.reg .r13), false)], S2, .at 575⟩,
        ⟨[(cIdleV, false), (cMoreV stageV (.reg .rbx), false), (cMoreV (.reg .rbx) (.reg .r13), false)], S3,
          .at 104⟩] ∧
    slotsOk 328 0 runWs S3 = true ∧ regsOk [(.rsp, .ptr 0 8)] S3 = true :=
  ⟨wG.S0, wG.S1, wG.S2, wG.S3, wG, by decide +kernel⟩

/-- **From a batch to its first 8 lanes.** -/
theorem wO_ok : ∃ S0 S1, run code jtB [145, 568] 104 sO = some
      [⟨[(.cmp .eq .W64 octsV (.lit 0), true)], S0, .at 568⟩,
        ⟨[(.cmp .eq .W64 octsV (.lit 0), false)], S1, .at 145⟩] ∧
    slotsOk 328 0 taskWs S1 = true ∧ regsOk [(.rsp, .ptr 0 8), (.r8, .lit 0)] S1 = true :=
  ⟨wO.S0, wO.S1, wO, by decide +kernel⟩

/-- **From 8 lanes to the call of `Stage::fill`.** -/
theorem wJ_ok : ∃ S0, run code jtB [] 145 sJ = some [⟨[], S0, .call fillL 153⟩] ∧
    slotsOk 328 0 [(80, .reg .r8)] S0 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .load 0 128 8), (.rsi, .load 0 88 8), (.rdx, .load 0 48 8), (.rcx, .load 0 136 8),
      (.r8, .reg .r8)] S0 = true :=
  ⟨wJ.S0, wJ, by decide +kernel⟩

theorem wK_ok : ∃ S0 S1, run code jtB [140, 173] 153 sK = some
      [⟨[(cNoCosetV, true)], S0, .at 140⟩, ⟨[(cNoCosetV, false)], S1, .at 173⟩] ∧
    slotsOk 328 0 [(40, .bin .shl .W64 (.load 0 80 8) (.lit 6)), (144, endV)] S1 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.rbx, .load 1 8 8)] S1 = true :=
  ⟨wK.S0, wK.S1, wK, by decide +kernel⟩

/-- **From a coset to the call of `run_layers`.** -/
theorem wQ_ok : ∃ S0, run code jtB [] 173 sQ = some [⟨[], S0, .call layL 190⟩] ∧ slotsOk 376 0 layWs S0 = true ∧
    regsOk [(.rsp, .ptr 0 0), (.rdi, .load 0 216 8), (.rsi, .load 0 152 8), (.rdx, .load 0 96 8),
      (.rcx, .load 0 136 8), (.r8, .load 0 96 8), (.r9, .load 2 0 8), (.rbx, .ptr 1 0)] S0 = true :=
  ⟨wQ.S0, wQ, by decide +kernel⟩

/-- **From `run_layers`' return to the first row.** -/
theorem wR_ok : ∃ S0 S1, run code jtB [168, 226] 190 sR = some
      [⟨[(cNoRowV, true)], S0, .at 168⟩, ⟨[(cNoRowV, false)], S1, .at 226⟩] ∧
    slotsOk 376 0 [(288, .load 1 32 8), (296, rowsV), (304, .load 1 0 8), (144, .ptr 1 0)] S1 = true ∧
    regsOk [(.rsp, .ptr 0 56), (.rbx, .lit 0)] S1 = true :=
  ⟨wR.S0, wR.S1, wR, by decide +kernel⟩

/-- **From a row to its first `memcpy`.** -/
theorem wS_ok : ∃ S0 S1, run code jtB [587, 592] 226 sS = some
      [⟨[(cMoreV rowV (.load 0 48 8), true)], S0, .at 587⟩,
        ⟨[(cRowEqV, true), (cMoreV rowV (.load 0 48 8), false)], S0, .at 592⟩,
        ⟨[(cRowEqV, false), (cMoreV rowV (.load 0 48 8), false)], S1, .callAt (.load 1 0 8) 258⟩] ∧
    slotsOk 328 0 [(264, .reg .rbx)] S1 = true ∧
    regsOk ((.r12, posV) :: firstRs (lineW 0) (dstV 3 (.bin .mul .W64 (.load 2 0 8) posV) 232)
      (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 rowV (.lit 8)))) S1 = true :=
  ⟨wS.S0, wS.S1, wS, by decide +kernel⟩

/-- **From the first `memcpy`'s return to the second one.** -/
theorem wM_ok {j : Nat} (hj : j < 8) : ∃ S0 S1, run code jtB [(lineW j).str] (lineW j).mid sM = some
      [⟨[(.cmp .eq .W64 (fullV (lineW j)) (.lit 0), true)], S0, .callAt (.load 1 0 8) (lineW j).ret⟩,
        ⟨[(.cmp .eq .W64 (fullV (lineW j)) (.lit 0), false)], S1, .at (lineW j).str⟩] ∧
    (slotsOk 328 0 [] S0 = true ∧ regsOk (callRs (lineW j) (fullV (lineW j)) ++ keepL j 1) S0 = true) ∧
    S1.mem = [] ∧ regsOk ([(.rsp, .ptr 0 8), (.rax, fullV (lineW j)), ((lineW j).d, .reg (lineW j).d),
      ((lineW j).h, .reg (lineW j).h), ((lineW j).s, .reg (lineW j).s), ((lineW j).r, .reg (lineW j).r)] ++ keepM j)
          S1 =
        true := by
  match j, hj with
  | 0, _ => exact ⟨wM0.S0, wM0.S1, wM0, by decide +kernel⟩
  | 1, _ => exact ⟨wM1.S0, wM1.S1, wM1, by decide +kernel⟩
  | 2, _ => exact ⟨wM2.S0, wM2.S1, wM2, by decide +kernel⟩
  | 3, _ => exact ⟨wM3.S0, wM3.S1, wM3, by decide +kernel⟩
  | 4, _ => exact ⟨wM4.S0, wM4.S1, wM4, by decide +kernel⟩
  | 5, _ => exact ⟨wM5.S0, wM5.S1, wM5, by decide +kernel⟩
  | 6, _ => exact ⟨wM6.S0, wM6.S1, wM6, by decide +kernel⟩
  | 7, _ => exact ⟨wM7.S0, wM7.S1, wM7, by decide +kernel⟩

/-- **From the streamed line to the second `memcpy`.** -/
theorem wN_ok {j : Nat} (hj : j < 8) :
    ∃ S0, run code jtB [] (lineW j).str (sN (lineW j).h (lineW j).s (lineW j).a) = some
      [⟨[], S0, .callAt (.load 3 0 8) (lineW j).ret⟩] ∧
    streamOk S0 = true ∧ regsOk (callRs (lineW j) (.reg .rax) ++ keepL j 3) S0 = true := by
  match j, hj with
  | 0, _ => exact ⟨wN0.S0, wN0, by decide +kernel⟩
  | 1, _ => exact ⟨wN1.S0, wN1, by decide +kernel⟩
  | 2, _ => exact ⟨wN2.S0, wN2, by decide +kernel⟩
  | 3, _ => exact ⟨wN3.S0, wN3, by decide +kernel⟩
  | 4, _ => exact ⟨wN4.S0, wN4, by decide +kernel⟩
  | 5, _ => exact ⟨wN5.S0, wN5, by decide +kernel⟩
  | 6, _ => exact ⟨wN6.S0, wN6, by decide +kernel⟩
  | 7, _ => exact ⟨wN7.S0, wN7, by decide +kernel⟩

/-- **From a line to the next line's first `memcpy`.** -/
theorem wP_ok {j : Nat} (hj : j < 7) : ∃ S0 w s, run code jtB [] (lineW j).ret sP = some
      [⟨[], S0, .callAt (.reg .rbx) (lineW (j + 1)).mid⟩] ∧ slotsOk 328 0 [] S0 = true ∧
    regsOk (firstRs (lineW (j + 1)) (dstV 2 w (224 - 8 * j)) s ++ keepM (j + 1)) S0 = true ∧
    (w = .bin .mul .W64 (.load 1 0 8) (.reg .r12) ∨ w = .bin .mul .W64 (.reg .r12) (.load 1 0 8)) ∧
    (s = .bin .add .W64 (.reg .rbp) (.lit (64 * (j + 1))) ∨ s = .bin .add .W64 (.lit (64 * (j + 1))) (.reg .rbp)) := by
  match j, hj with
  | 0, _ => exact ⟨wP0.S0, _, _, wP0, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 1, _ => exact ⟨wP1.S0, _, _, wP1, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 2, _ => exact ⟨wP2.S0, _, _, wP2, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 3, _ => exact ⟨wP3.S0, _, _, wP3, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 4, _ => exact ⟨wP4.S0, _, _, wP4, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 5, _ => exact ⟨wP5.S0, _, _, wP5, by decide +kernel, by decide +kernel, .inl rfl, .inl rfl⟩
  | 6, _ => exact ⟨wP6.S0, _, _, wP6, by decide +kernel, by decide +kernel, .inr rfl, .inr rfl⟩

/-- **From the last line to the next row, or to the end of the coset.** -/
theorem wU_ok : ∃ S0, run code jtB [168, 226] 222 sJ = some
      [⟨[(.cmp .eq .W64 (.load 0 248 8) (.reg .rbx), true)], S0, .at 168⟩,
        ⟨[(.cmp .eq .W64 (.load 0 248 8) (.reg .rbx), false)], S0, .at 226⟩] ∧ S0.mem = [] ∧
    regsOk [(.rsp, .ptr 0 8), (.rbx, .reg .rbx)] S0 = true :=
  ⟨wU.S0, wU, by decide +kernel⟩

/-- **The end of a coset, of 8 lanes, of a batch.** -/
theorem wV_ok : ∃ S0, run code jtB [140, 173] 168 sJ = some
      [⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.load 0 96 8)) (.load 0 144 8), true)], S0, .at 140⟩,
        ⟨[(.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.load 0 96 8)) (.load 0 144 8), false)], S0, .at 173⟩] ∧
    S0.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.rbx, .bin .add .W64 (.lit 48) (.load 0 96 8))] S0 = true :=
  ⟨wV.S0, wV, by decide +kernel⟩

theorem wW_ok : ∃ S0, run code jtB [145, 568] 140 sJ = some
      [⟨[(.cmp .eq .W64 (.bin .add .W64 (.load 0 80 8) (.lit 1)) (.load 0 120 8), true)], S0, .at 568⟩,
        ⟨[(.cmp .eq .W64 (.bin .add .W64 (.load 0 80 8) (.lit 1)) (.load 0 120 8), false)], S0, .at 145⟩] ∧
    S0.mem = [] ∧ regsOk [(.rsp, .ptr 0 8), (.r8, .bin .add .W64 (.load 0 80 8) (.lit 1))] S0 = true :=
  ⟨wW.S0, wW, by decide +kernel⟩

/-- The next batch, and the test on it. -/
theorem wY_ok : ∃ S0, run code jtB [104, 575] 568 sJ = some
      [⟨[(.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 72 8)), true)], S0, .at 104⟩,
        ⟨[(.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 56 8) (.lit 1)) (.load 0 72 8)), false)], S0, .at 575⟩] ∧
    slotsOk 328 0 [(56, .bin .add .W64 (.load 0 56 8) (.lit 1))] S0 = true ∧
    regsOk [(.rsp, .ptr 0 8), (.r14, .load 0 16 8)] S0 = true :=
  ⟨wY.S0, wY, by decide +kernel⟩

/-- **The end**: the borrow is given back, and the registers are the caller's. -/
theorem wX_ok : ∃ S0, run code jtB [] 575 sX = some [⟨[], S0, .ret (.load 0 320 8)⟩] ∧
    S0.mem = [⟨1, 0, 8, .bin .add .W64 (.load 1 0 8) (.lit 1)⟩] ∧ ProverX64V3Clmul.Trace.writesIn [1] S0 = true ∧
    regsOk [(.rsp, .ptr 0 328), (.rbx, .load 0 272 8), (.r12, .load 0 280 8), (.r13, .load 0 288 8),
      (.r14, .load 0 296 8), (.r15, .load 0 304 8), (.rbp, .load 0 312 8)] S0 = true :=
  ⟨wX.S0, wX, by decide +kernel⟩

end

#guard_axioms wS_ok
#guard_axioms wM_ok
#guard_axioms wN_ok

end ProverX64V3Clmul.Ntt.Rebuild
