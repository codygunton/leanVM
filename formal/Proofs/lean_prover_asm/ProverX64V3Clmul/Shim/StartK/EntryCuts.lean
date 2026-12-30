module

public import ProverX64V3Clmul.Shim.StartK.Cuts

/-!
# `start`'s phases A to E: the inner cuts and their walks

Directives of `ProverX64V3Clmul.Prove.LeanvmProverPinStart.code` (`Shim/StartK/Cuts.lean`).
Ghosts `100` to `139` are these phases'.

**Phase A** (the eight `area` checks, directives `0` to `180`): a cut at each join of a check's two
sides (`.LBB19_10`, `_13`, `_17`, `_20`, `_25`, `_30`, `_34`, `_39`), the counts and pointers
loaded so far in registers or frame slots:

| ghost | value | where |
| --- | --- | --- |
| 100, 101 | the instructions' count, pointer (`8` if none) | RBP, R13 |
| 102, 103 | the hint records' count, pointer | RBX, R12 |
| 104, 105 | the arm sizes' count, pointer | R14, RAX (`384(%rsp)` at `.LBB19_39`) |
| 106, 107 | the names' bytes' count, pointer (`1` if none) | R11, R10; `200`, `184(%rsp)` |
| 108, 109 | the names' count, their byte counts' pointer | R9; `64`, `208(%rsp)` |
| 110, 111 | the stream records' count, pointer | R9, R10; `128`, `120(%rsp)` |
| 112, 113 | the value counts' count, pointer | R11; `312`, `176(%rsp)` |
| 114, 115 | the values' count, pointer | R8; `320`, `168(%rsp)` |

A failing check jumps to `.LBB19_2` (41) or `.LBB19_135` (201), cuts of the walks so that each
such path, dead under `InputAt`, stops there.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

/-- The arguments' registers: `res`, the input, the output. -/
def argRegs : List (Reg64 × Sym) := [(.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0)]

/-- **A cut of phase A** at directive `i`: the base regions, the pushes, the GOT slot, the empty
table, the output's zeroed words (not yet the arguments' slots), the arguments' registers. -/
def mkA (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: argRegs ++ regs
  words := pushW ++ gotWords 3 gotSyms ++ tableW ++ outW ++ words
  dirty := dirty0
  labels := labsIdx
  ro := roBase

/-- `.LBB19_10` (50): the instructions checked. -/
def a10 : Cut2 := mkA 50 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102)] []

/-- `.LBB19_13` (63): the hint records checked. -/
def a13 : Cut2 :=
  mkA 63 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103)] []

/-- `.LBB19_17` (80): the arm sizes checked. -/
def a17 : Cut2 :=
  mkA 80 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105)] []

/-- `.LBB19_20` (91): the names' bytes checked. -/
def a20 : Cut2 :=
  mkA 91 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r11, .var 106), (.r10, .var 107)] []

/-- `.LBB19_25` (112): the names' byte counts checked. -/
def a25 : Cut2 :=
  mkA 112 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r11, .var 106), (.r10, .var 107)]
    [slotW 64 (.var 108), slotW 208 (.var 109)]

/-- `.LBB19_30` (132): the stream records checked. -/
def a30 : Cut2 :=
  mkA 132 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r9, .var 110), (.r10, .var 111)]
    [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107)]

/-- `.LBB19_34` (151): the value counts checked. -/
def a34 : Cut2 :=
  mkA 151 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r9, .var 110), (.r10, .var 111), (.r11, .var 112)]
    [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107),
      slotW 176 (.var 113)]

/-- The frame's words past phase A: the names' counts and pointers, the streams'. -/
def areaW : List Write :=
  [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107),
    slotW 120 (.var 111), slotW 128 (.var 110), slotW 176 (.var 113), slotW 312 (.var 112),
    slotW 168 (.var 115), slotW 320 (.var 114)]

/-- **Phase A's end** (`.LBB19_39`, 180): the areas checked, the arguments saved. -/
def a39 : Cut2 :=
  mk 180 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105)] areaW (ret := 321)

/-- Phase A's cuts, and the failures' labels `.LBB19_2` (41) and `.LBB19_135` (201). -/
def cutsA : List Nat := [41, 50, 63, 80, 91, 112, 132, 151, 180, 201]

/-! ## Phase B: the names

From `a39`: no name (`64(%rsp)` zero), the empty `Vec<&str>` and the bytes' count checked, to
`c56`; else `finish_grow` for `16 · n` bytes (`fgR`), its failure to `retS` (`.LBB19_134`, 199),
its block to the loop's head `l44` (`.LBB19_44`, 611). Each iteration: the name's byte count
(region 7, `208(%rsp)`'s word `j`), checked against the bytes left, `from_utf8` (`u8R`), the
`&str` stored at the buffer's slot `j` (region 6), `j + 1`; the last back at `.LBB19_49` (189),
the bytes left checked, to `c56`.

| ghost | value | where |
| --- | --- | --- |
| 120 | `j`, the names stored | `88(%rsp)`, `112(%rsp)` |
| 121 | `16 j` | `288(%rsp)` |
| 122 | `8 (n - j)` | `64(%rsp)` |
| 123, 124 | the names' bytes left, their pointer | `200(%rsp)`, `184(%rsp)` |
| 125, 126 | `finish_grow`'s result: the tag, the block | `16(%rsp)`, `24(%rsp)` |
| 127 | slot `j` of the buffer (region 6) | |
| 128 | byte count `j` (region 7) | |
| 129 | name `j`'s byte count | `296(%rsp)` |
| 130, 131, 132 | `from_utf8`'s result | `16`, `24`, `32(%rsp)` |
-/

/-- The callee-saved registers of phases B and C: the instructions' count and pointer, the hint
records' count and pointer, the arm sizes' count (`group` reads it in R14). -/
def bRegs : List (Reg64 × Sym) :=
  [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103), (.r14, .var 104)]

/-- The streams' and values' words and the arm sizes' slice, as `a39` holds them. -/
def bW : List Write :=
  [slotW 120 (.var 111), slotW 128 (.var 110), slotW 176 (.var 113), slotW 312 (.var 112),
    slotW 168 (.var 115), slotW 320 (.var 114), slotW 384 (.var 105), slotW 392 (.var 104)]

/-- **After `finish_grow`** (321): its result at `16(%rsp)`; the names' count, byte counts, bytes. -/
def fgR : Cut2 :=
  mk 321 bRegs (bW ++ [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106),
    slotW 184 (.var 107), slotW 16 (.var 125), slotW 24 (.var 126)])

/-- The names' loop's words: the buffer, the count stored (also the length), the slot's offset, the
names left, the bytes left and their pointer, the byte counts' pointer. -/
def lW : List Write :=
  bW ++ [slotW 88 (.var 120), slotW 96 (.var 30), slotW 104 (.var 31), slotW 112 (.var 120),
    slotW 288 (.var 121), slotW 64 (.var 122), slotW 200 (.var 123), slotW 184 (.var 124),
    slotW 208 (.var 109)]

/-- The buffer's pointer as `.LBB19_43` writes it at `104(%rsp)`: its low and high halves. -/
def halvesW : List Write :=
  [⟨0, slot 104, 4, .un .trunc .W32 (.var 31)⟩,
    ⟨0, slot 108, 4, .un .trunc .W32 (.bin .shr .W64 (.var 31) (.lit 32))⟩]

/-- **The names' `Vec` made** (594, `.LBB19_43`'s jump to the loop): the buffer's pointer in two
halves (`halvesW`), no name stored. -/
def x43 : Cut2 :=
  mk 594 bRegs (bW ++ [slotW 88 (.var 120), slotW 96 (.var 30), slotW 112 (.var 120),
    slotW 288 (.var 121), slotW 64 (.var 122), slotW 200 (.var 123), slotW 184 (.var 124),
    slotW 208 (.var 109)] ++ halvesW)

/-- **The names' loop's head** (`.LBB19_44`, 611): byte count `j` in region 7; `from_utf8`
returns to `623`. -/
def l44 : Cut2 :=
  mk 611 bRegs lW [(128, 8)]
    (aliases := [(.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 120) (.lit 8)), 6, 0)])
    (ro := [6]) (ret := 623)

/-- The names' loop past `from_utf8`'s call: name `j`'s byte count at `296(%rsp)`, the bytes left
past it (ghost 133). -/
def uW : List Write :=
  bW ++ [slotW 88 (.var 120), slotW 96 (.var 30), slotW 104 (.var 31), slotW 112 (.var 120),
    slotW 288 (.var 121), slotW 64 (.var 122), slotW 200 (.var 133), slotW 184 (.var 124),
    slotW 208 (.var 109), slotW 296 (.var 129)]

/-- **After `from_utf8`** (623): its result at `16(%rsp)` (ghosts 130 to 132). -/
def u8R : Cut2 :=
  mk 623 bRegs (uW ++ [slotW 16 (.var 130), slotW 24 (.var 131), slotW 32 (.var 132)]) (ret := 633)

/-- **The name's `&str` to store** (`.LBB19_48`, 595): R15 its pointer, `376(%rsp)` its length;
slot `j` of the buffer, region 6, `start`'s block. -/
def s48 : Cut2 :=
  mk 595 (bRegs ++ [(.r15, .var 131)]) (uW ++ [slotW 376 (.var 132)]) [(127, 16)]
    (aliases := [(.bin .add .W64 (.var 31) (.var 121), 6, 0)]) (born := [6])

/-- **Phase C's start** (`.LBB19_56`, 215): the names' `Vec`; `vec_with::<Op>` returns to `219`. -/
def c56 : Cut2 :=
  mk 215 bRegs (bW ++ namesW) (ret := 219)

/-- Phase B's cuts: the failures (`errNames` 193, `retS` 199), `c56`, `fgR`, `x43`, `s48`, `l44`,
`u8R`. -/
def cutsB : List Nat := [193, 199, 215, 321, 594, 595, 611, 623]



/-! ## Phase C: the instructions

From `c56`: `vec_with::<Op>` for the instructions' count (RBP), its result at `16(%rsp)` (`vR`, ghosts
`120` to `122`): `ALLOC_FAILED` to `errNames`; else the `Vec<Op>` copied to `144(%rsp)` (the pointer
and length by the 12-byte copy, `Shim/StartK/Copy12.lean`), no instruction to `c63`, else the loop's
head `l59` (`.LBB19_59`): record `j` (R13, ghost 123), the bytes left `96 (n - j)` (RAX, 124), the
`Vec`'s capacity word (ghost `33`), its pointer's and length's bytes (ghosts `34`, `35`) facts of the
cut's (the 12-byte copy's pieces, which no word check reads). `decode_op` returns at `dR` (262) its
48-byte result at `16(%rsp)` (ghosts `125` to `130`): the error to `errOps` (`.LBB19_60`,
`.LBB19_61`); else, room for the `Op` (`grow_one` dead: `j` < the capacity), its bytes copied into
the frame, to `x80` (`.LBB19_80`, 235): the `Op` stored at slot `j` (region 6), `j + 1`, to `l59` or
past the last record to `c63` (`.LBB19_63`, 283).
-/

/-- **After `vec_with::<Op>`** (219): its result's three words at `16(%rsp)`. -/
def vR : Cut2 :=
  mk 219 bRegs (bW ++ namesW ++ [slotW 16 (.var 120), slotW 24 (.var 121), slotW 32 (.var 122)])

/-- The `Vec<Op>`'s capacity and length words. -/
def opsCL : List Write := [slotW 144 (.var 33), slotW 160 (.var 35)]

/-- **The instructions' loop head** (`.LBB19_59`, 256): record `j` at R13, the bytes left at RAX;
the `Vec`'s capacity word; `decode_op` returns to `262`. -/
def l59 : Cut2 :=
  mk 256 [(.r13, .var 123), (.rbx, .var 102), (.r12, .var 103), (.r14, .var 104), (.rax, .var 124)]
    (bW ++ namesW ++ [slotW 144 (.var 33)]) (ret := 262)

/-- `decode_op`'s result's six words at `16(%rsp)`. -/
def resW : List Write :=
  [slotW 16 (.var 125), slotW 24 (.var 126), slotW 32 (.var 127), slotW 40 (.var 128),
    slotW 48 (.var 129), slotW 56 (.var 130)]

/-- **After `decode_op`** (262): its result at `16(%rsp)`, the bytes left at `208(%rsp)`;
`grow_one::<Op>` returns to `282`. -/
def dR : Cut2 :=
  mk 262 [(.r13, .var 123), (.rbx, .var 102), (.r12, .var 103), (.r14, .var 104)]
    (bW ++ namesW ++ opsCL ++ [slotW 208 (.var 124)] ++ resW) (ret := 282)

/-- `48 j` as `.LBB19_80` computes it from the length `j` (R15): `(j + 2 j) << 4`. -/
def off48 : Sym := .bin .shl .W64 (.bin .add .W64 (.var 35) (.bin .mul .W64 (.var 35) (.lit 2))) (.lit 4)

/-- The `Op`'s bytes as `dR`'s walk copies them into the frame: byte `0` in RBP, bytes `1`, `2` at
`12(%rsp)`, `3` at `14(%rsp)`, `4` to `7` at `64(%rsp)`, `8` to `47` at `432(%rsp)`. -/
def opCopyW : List Write :=
  [⟨0, slot 12, 2, .un .trunc .W16 (.un (.zext .W16) .W32 (.un (.bytes 1 2) .W64 (.var 125)))⟩,
    ⟨0, slot 14, 1, .un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 3 1) .W64 (.var 125)))⟩,
    ⟨0, slot 64, 4, .un (.bytes 4 4) .W64 (.var 125)⟩, slotW 432 (.var 126), slotW 440 (.var 127),
    slotW 448 (.var 128), slotW 456 (.var 129), slotW 464 (.var 130)]

/-- **The `Op` to store** (`.LBB19_80`, 235): its bytes in RBP and the frame (`opCopyW`), the
length at R15; slot `j` of the `Vec<Op>`'s buffer (region 6, ghost 131, born). -/
def x80 : Cut2 :=
  mk 235 [(.r13, .var 123), (.rbx, .var 102), (.r12, .var 103), (.r14, .var 104),
      (.rbp, .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 125))), (.r15, .var 35)]
    (bW ++ namesW ++ opsCL ++ [slotW 208 (.var 124)] ++ resW ++ opCopyW) [(131, 48)]
    (aliases := [(.bin .add .W64 (.var 34) off48, 6, 0)]) (born := [6])

/-- **The instructions decoded** (`.LBB19_63`, 283): the `Vec`'s capacity word, its pointer's and
length's bytes facts of the cut's, as at `l59`. -/
def c63 : Cut2 :=
  mk 283 [(.rbx, .var 102), (.r12, .var 103), (.r14, .var 104)] (bW ++ namesW ++ [slotW 144 (.var 33)])

/-- Phase C's cuts: the failures (`errNames` 193, `errOps` 574), `vR`, `x80`, `l59`, `dR`, `c63`. -/
def cutsC : List Nat := [193, 219, 235, 256, 262, 283, 574]

/-! ## Phases D and E: the `pc`s' check, the hint map

From `c63`: no hint record to `e65` (`.LBB19_65`, 327) with no list; else record `0`'s `pc`
checked against the instructions' count (RAX, the `Vec`'s length at `160(%rsp)`), the status `1`
in R15 for a failure (to `errOps`); one record to `e65` with one list, else the loop's head `d73`
(`.LBB19_73`, 296): record `i`'s `pc` (at `88 i` past R12) checked below the count and not below
the last one's (RCX), a new list counted where it differs, past the last record to `e65`.

From `e65`: `RandomState::new`'s keys (`kR`, 330), the empty table and the keys stored at
`608(%rsp)`; no list to `group`, else `reserve_rehash` for the lists (`rR`, 758): its failure to
`errMap` with `ALLOC_FAILED`, else to `group`.

| ghost | value | where |
| --- | --- | --- |
| 140 | the lists counted | R13 |
| 141, 142 | `88 i`, `88 n` | RSI, RDX |
| 143 | the last record's `pc` | RCX |
| 144, 145 | `RandomState`'s keys | RAX, RDX (`640`, `648(%rsp)`) |
| 146 | `reserve_rehash`'s result | RAX |
| 147 | the record's first word (region 6) | |
-/

/-- The registers of phases D and E: the hint records' count and pointer, the arm sizes' count. -/
def dRegs : List (Reg64 × Sym) := [(.rbx, .var 102), (.r12, .var 103), (.r14, .var 104)]

/-- **Record `0`'s `pc` to check** (286): the record's first word, region 6 (ghost 147). -/
def d0 : Cut2 :=
  mk 286 dRegs (bW ++ namesW ++ [slotW 144 (.var 33)]) [(147, 8)] (aliases := [(.var 103, 6, 0)])
    (ro := [6])

/-- **The `pc`s' loop head** (`.LBB19_73`, 296): record `i`'s first word, region 6 (ghost 147). -/
def d73 : Cut2 :=
  mk 296 (dRegs ++ [(.r13, .var 140), (.rsi, .var 141), (.rdx, .var 142), (.rax, .var 35),
      (.rcx, .var 143), (.r15, .lit 1)]) (bW ++ namesW ++ [slotW 144 (.var 33)]) [(147, 8)]
    (aliases := [(.bin .add .W64 (.var 103) (.var 141), 6, 0)]) (ro := [6])

/-- **The `pc`s checked** (`.LBB19_65`, 327): the lists counted; `RandomState::new`'s keys return
to `330`. -/
def e65 : Cut2 :=
  mk 327 (dRegs ++ [(.r13, .var 140)]) (bW ++ namesW ++ [slotW 144 (.var 33)]) (ret := 330)

/-- **After `RandomState::new`'s keys** (330): the keys in RAX and RDX; `reserve_rehash` returns to
`758`. -/
def kR : Cut2 :=
  mk 330 (dRegs ++ [(.r13, .var 140), (.rax, .var 144), (.rdx, .var 145)])
    (bW ++ namesW ++ [slotW 144 (.var 33)])

/-- **The map to reserve** (`.LBB19_67`, 751): the lists counted (some), the keys, the empty table
and the keys stored at `608(%rsp)`; `reserve_rehash` returns to `758`. -/
def r67 : Cut2 :=
  mk 751 (dRegs ++ [(.r13, .var 140), (.rax, .var 144), (.rdx, .var 145)])
    (bW ++ namesW ++ [slotW 144 (.var 33), ⟨0, slot 608, 8, .label emptyGroupLabel⟩,
      ⟨0, slot 616, 8, .lit 0⟩, ⟨0, slot 624, 8, .lit 0⟩, ⟨0, slot 632, 8, .lit 0⟩,
      slotW 640 (.var 144), slotW 648 (.var 145)]) (ret := 758)

/-- **After `reserve_rehash`** (758): its result in RAX, the table's words, the keys. -/
def rR : Cut2 :=
  mk 758 (dRegs ++ [(.rax, .var 146)]) (bW ++ namesW ++ [slotW 144 (.var 33)] ++ mapW)

/-- Phases D and E's cuts: the failures (`errMap` 570, `errOps` 574), `c63`, `d0`, `d73`, `e65`, `kR`,
`r67`, `rR`, `group` (337). -/
def cutsDE : List Nat := [283, 286, 296, 327, 330, 337, 570, 574, 751, 758]

end

end ProverX64V3Clmul.Shim.StartK
