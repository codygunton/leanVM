module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue

/-!
# `isa::keccak::place_value` (x86-64): the cuts

`place_value(out, prior, &lanes, o)` (RDI, RSI:RDX, RCX, R8), ingested as
`ProverX64V3Clmul.Execute.KeccakPlaceValue`. The proof splits on the placed cell `c < 8`
(`o = 2 c`, `n = (o + 35) >> 4` cells): the entry's cut (`entryC c`) has R8 and RDX the literals
`2 c` and `n`, so every branch and loop count of the body is a literal and the walks unroll it.

Region 0 is the frame: the 192 bytes below the entry's RSP (six pushes, 136 bytes of locals, a
callee's return slot) and the return address; a body offset `x` is frame offset `x + 8`. Region 1
is the result (RDI, 56 bytes), region 2 the lanes' first 24 bytes (RCX; the code reads 20), regions
3 to 5 the GOT slots of `malloc`, `memcpy` and `free`, regions 6 to 11 the constant pools
`.LCPI195_0` to `.LCPI195_5`. Past `memcpy` region 12 is the copy of `prior` (ghost 30, `16 n`
bytes, born); past the second `malloc` region 13 the result's block (ghost 31, born).

| cut | directive | what |
|---|---|---|
| `entryC c` | `0` | `malloc(16 n)` |
| `allocA c` | `24` | its result (ghost 30): null to `handle_error`, else `cpy` |
| `cpy c` | `31` | `memcpy(block, prior, 16 n)` |
| `bytesC c` | `32` | the copy (region 12): the fills, the value spliced in, `malloc(16 n)` |
| `allocB c` | `302` | its result (ghost 31): null to `handle_error`, else `copyC` |
| `copyC c` | `304` | the block (region 13): the cells copied, the result written |
| `tailC c` | `357` | the epilogue, the tail call of `free(copy)` |

R13 is `o` until the second block replaces it (past `copyC`). The ghosts past the entry's: 18 to 26 the label regions' bases, 30 the copy, 31 the result's
block, 32 to 35 the fills `part_b` (R12), `part_a` (RBP), `fill_a` (frame `48`), `fill_b`
(frame `16`).
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame below the entry's RSP: six pushes, 136 bytes of locals, a callee's return slot. -/
abbrev fsz : Nat := 192

/-- The placed cells' count for the cell `c`: `(2 c + 35) >> 4`. -/
def nOf (c : Nat) : Nat := (2 * c + 35) / 16

/-- The GOT slots the function calls through. -/
def gotSyms : List Label := ["malloc", "memcpy", "free"]

/-- The constant pools, with their bytes' count. -/
def pools : List (Label × Nat) :=
  [(".LCPI195_0", 32), (".LCPI195_1", 8), (".LCPI195_2", 8), (".LCPI195_3", 8),
    (".LCPI195_4", 8), (".LCPI195_5", 8)]

/-- The label regions: the GOT slots, the pools. -/
def labs : List (Label × Nat) := gotLabs gotSyms ++ pools

/-- The pools' words (regions 6 to 11): `[0, 1, 2, 3]`, `56`, `32`, `255`, `16`, `4`. -/
def poolWords : List Write :=
  [⟨6, 0, 8, .lit 0⟩, ⟨6, 8, 8, .lit 1⟩, ⟨6, 16, 8, .lit 2⟩, ⟨6, 24, 8, .lit 3⟩,
    ⟨7, 0, 8, .lit 56⟩, ⟨8, 0, 8, .lit 32⟩, ⟨9, 0, 8, .lit 255⟩, ⟨10, 0, 8, .lit 16⟩,
    ⟨11, 0, 8, .lit 4⟩]

/-- The label regions' words. -/
def labWords : List Write := gotWords 2 gotSyms ++ poolWords

/-- The read-only regions: the lanes and the label regions. -/
def baseRo : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- `.LCPI195_0` is 32-byte aligned (`vmovdqa`). -/
def bounds0 : List (Sym × Nat) := [alignFact 6 32]

/-- The entry's cut before the split on `c`. -/
def entry0 : Cut2 := Cut2.entry fsz [(Reg64.rdi.idx, 56), (Reg64.rcx.idx, 24)] labs labWords 24 baseRo bounds0

/-- **The entry for the cell `c`**: R8 `2 c` and RDX `n`. -/
def entryC (c : Nat) : Cut2 :=
  { entry0 with regs := (.r8, .lit (2 * c)) :: (.rdx, .lit (nOf c)) :: entry0.regs }

/-- The regions every cut has: the frame, the result, the lanes, the label regions. -/
def baseRs : List (Nat × Nat) :=
  [(17, fsz + 8), (Reg64.rdi.idx, 56), (Reg64.rcx.idx, 24), (18, 8), (19, 8), (20, 8), (21, 32),
    (22, 8), (23, 8), (24, 8), (25, 8), (26, 8)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) :=
  [(gotLabel "malloc", 3), (gotLabel "memcpy", 4), (gotLabel "free", 5), (".LCPI195_0", 6),
    (".LCPI195_1", 7), (".LCPI195_2", 8), (".LCPI195_3", 9), (".LCPI195_4", 10),
    (".LCPI195_5", 11)]

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 192, 8, .var 16⟩, ⟨0, 184, 8, .var Reg64.rbp.idx⟩, ⟨0, 176, 8, .var Reg64.r15.idx⟩,
    ⟨0, 168, 8, .var Reg64.r14.idx⟩, ⟨0, 160, 8, .var Reg64.r13.idx⟩,
    ⟨0, 152, 8, .var Reg64.r12.idx⟩, ⟨0, 144, 8, .var Reg64.rbx.idx⟩]

/-- The spills past the entry: the lanes' address (body `64`), the result's (body `56`). -/
def spillWords : List Write := [⟨0, 72, 8, .ptr 2 0⟩, ⟨0, 64, 8, .ptr 1 0⟩]

/-- The words every cut past the entry knows. -/
def bodyWords : List Write := frameWords ++ labWords ++ spillWords

/-- The registers every cut past the entry keeps: RSP, `n` (R15). -/
def bodyRegs (c : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r15, .lit (nOf c))]

/-- `o` (R13), until the second `malloc`'s result replaces it. -/
def oReg (c : Nat) : Reg64 × Sym := (.r13, .lit (2 * c))

/-- A cut past the entry at directive `i`: the base regions and `more`, the registers `regs`, the
words `words` besides `bodyWords`. -/
def mk (c i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (born : List Nat) (ret : Nat) (dirty : List (Nat × Nat × Nat) := [(0, 0, fsz)]) : Cut2 where
  i := i
  rs := baseRs ++ more
  regs := bodyRegs c ++ regs
  words := bodyWords ++ words
  bounds := bounds0
  labels := baseLabels
  ro := baseRo
  born := born
  dirty := dirty
  ret := ret

/-- After the first `malloc` (`24`): its result (ghost 30) in RAX; `handle_error` returns to
`409`. -/
def allocA (c : Nat) : Cut2 :=
  mk c 24 [] [oReg c, (.rax, .var 30), (.rbp, .var Reg64.rsi.idx), (.r14, .lit (16 * nOf c))] [] [] 409

/-- At `memcpy`'s call (`31`): the block (RDI, RBX), `prior` (RSI), `16 n` (RDX). -/
def cpy (c : Nat) : Cut2 :=
  mk c 31 [] [oReg c, (.rdi, .var 30), (.rbx, .var 30), (.rsi, .var Reg64.rsi.idx),
    (.rdx, .lit (16 * nOf c)), (.r14, .lit (16 * nOf c))] [⟨0, 32, 8, .lit (16 * nOf c)⟩] [] 32

/-- After `memcpy` (`32`): the copy, region 12 (ghost 30, born), in RBX. -/
def bytesC (c : Nat) : Cut2 :=
  mk c 32 [(30, 16 * nOf c)] [oReg c, (.rbx, .ptr 12 0)] [⟨0, 32, 8, .lit (16 * nOf c)⟩] [12] 302
    [(0, 0, fsz), (12, 0, 16 * nOf c)]

/-- After the second `malloc` (`302`): its result (ghost 31) in RAX, the copy in RBX, the fills
(ghosts 32 to 35); `handle_error` returns to `413`. -/
def allocB (c : Nat) : Cut2 :=
  mk c 302 [(30, 16 * nOf c)]
    [oReg c, (.rax, .var 31), (.rbx, .ptr 12 0), (.r12, .var 32), (.rbp, .var 33),
      (.r14, .lit (16 * nOf c))]
    [⟨0, 32, 8, .lit (16 * nOf c)⟩, ⟨0, 48, 8, .var 34⟩, ⟨0, 16, 8, .var 35⟩] [12] 413
    [(0, 0, fsz), (12, 0, 16 * nOf c)]

/-- Past the null test (`304`): the result's block, region 13 (ghost 31, born), in RAX; the
cells copied, the result written, the tail call of `free`. -/
def copyC (c : Nat) : Cut2 :=
  mk c 304 [(30, 16 * nOf c), (31, 16 * nOf c)]
    [oReg c, (.rax, .ptr 13 0), (.rbx, .ptr 12 0), (.r12, .var 32), (.rbp, .var 33)]
    [⟨0, 48, 8, .var 34⟩, ⟨0, 16, 8, .var 35⟩] [12, 13] 0
    [(0, 0, fsz), (12, 0, 16 * nOf c), (13, 0, 16 * nOf c)]

/-- Before the epilogue (`357`): the result written; RBX the copy, `free`'s argument. -/
def tailC (c : Nat) : Cut2 :=
  mk c 357 [(30, 16 * nOf c), (31, 16 * nOf c)] [(.r13, .ptr 13 0), (.rbx, .ptr 12 0)] [] [12, 13] 0
    [(0, 0, fsz), (1, 0, 56), (12, 0, 16 * nOf c), (13, 0, 16 * nOf c)]

/-- The cuts of the walks. -/
def cuts : List Nat := [24, 31, 32, 302, 304, 357]

end

end ProverX64V3Clmul.Execute.PlaceValue
