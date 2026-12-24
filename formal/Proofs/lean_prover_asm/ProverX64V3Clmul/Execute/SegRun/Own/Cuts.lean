module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn

/-!
# `Prediction::own` (x86-64): the cuts

`Prediction::own(&self, a, b)`, ingested as `ProverX64V3Clmul.Execute.PredictionOwn`, by its cuts
(`Elf.X64.Sym.Cfg.Cut2`). The function builds `start(a).cursors` and `start(b).cursors` into two
`malloc`'d blocks, which it frees without reading; the result is the four `u32` of `own32`.

Region 0 is the frame: the 128 bytes below the entry's RSP and the return address. A body offset `x`
(from RSP after the prologue) is frame offset `x + 8`; offset 0 is a callee's return address. Its
words: `8 n` at 16, `b` at 24, the result's address at 32, the prediction's `stride`/`dnf` word at
40 and its `fp`/`next_free` word at 56 (each a 16-byte spill whose high half is zero), the six pushed
registers at 80 to 120, the return address at 128. Region 1 is the result (RDI, 16 bytes), region 2
the prediction (RSI, 96 bytes), regions 3, 4 the GOT slots of `malloc` and `free`, region 5
`.LCPI496_0` (`LOW`, the `u32` `65536`): read-only but the frame and the result.

The ghosts past the entry's: 21 the first block (`A`), 22 the cursors' count `n`, 23 and 24 the
pointers of `at2.cursors` and `dcur`, 25 the prediction's `fp`/`next_free` word, 26 its
`stride`/`dnf` word, 35 the second block (`B`). The cuts:

- `entry` (0): `n = min(at2.cursors.len(), dcur.len())`, `capacity_overflow` (16) past `2 ^ 60`,
  then `fin` if `n = 0`, else `malloc(8 n)`;
- `allocA` (33): after it, `A` or a null pointer (`handle_error`, a stop);
- `vecA` (57, `.LPredictionOwn_10`), `oneA` (123, `.LPredictionOwn_8`): `A`'s entries eight at a
  time (byte offset ghost 27), then one at a time (index ghost 31), each over windows of the cursors,
  the steps and `A` (regions 6, 7, 8; `A`'s born); then `malloc(8 n)`;
- `allocB` (135): after it, `B` or a null pointer (`handle_error`);
- `vecB` (153, `.LPredictionOwn_16`), `oneB` (182, `.LPredictionOwn_18`): `B`'s entries (index
  ghosts 36, 37);
- `fin` (86, `.LPredictionOwn_3`): the result's four `u32`, then the return if `n = 0`, else
  `free(B)`;
- `tail` (103): after it, the tail call of `free(A)`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 128

/-- `.LCPI496_0`'s label: `LOW`, the `u32` `65536`. -/
def lowLabel : Label := ".LCPI496_0"

/-- The GOT slots the function calls through. -/
def gotSyms : List Label := ["malloc", "free"]

/-- The label regions: the GOT slots and `LOW`. -/
def labs : List (Label × Nat) := gotLabs gotSyms ++ [(lowLabel, 4)]

/-- The label regions' words. -/
def labWords : List Write := gotWords 2 gotSyms ++ [⟨5, 0, 4, .lit 65536⟩]

/-- The read-only regions every cut has. -/
def baseRo : List Nat := [2, 3, 4, 5]

/-- The spills' alignment: frame offsets `40` and `56` are multiples of 16. -/
def spillAligned : List (Sym × Nat) := [alignFactAt 0 40 16, alignFactAt 0 56 16]

/-- The entry: the frame, the result at RDI, the prediction at RSI, the label regions; RSP `8`
modulo `16`, so that the spills at frame offsets `40` and `56` (`vmovdqa`) are aligned. -/
def entry : Cut2 :=
  { Cut2.entry frameSize [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)] labs labWords 33 baseRo with
    bounds := spillAligned }

/-- The regions every cut has: the frame, the result, the prediction, the label regions. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96), (18, 8), (19, 8), (20, 4)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) := [(gotLabel "malloc", 3), (gotLabel "free", 4), (lowLabel, 5)]

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var Reg64.rbp.idx⟩, ⟨0, 112, 8, .var Reg64.r15.idx⟩,
    ⟨0, 104, 8, .var Reg64.r14.idx⟩, ⟨0, 96, 8, .var Reg64.r13.idx⟩,
    ⟨0, 88, 8, .var Reg64.r12.idx⟩, ⟨0, 80, 8, .var Reg64.rbx.idx⟩]

/-- `n`. -/
def nS : Sym := .var 22

/-- `8 n`, `malloc`'s argument. -/
def n8S : Sym := .bin .mul .W64 nS (.lit 8)

/-- `a - 2`, RBX past the entry. -/
def a2S : Sym := .bin .add .W64 (.lit 18446744073709551614) (.var Reg64.rdx.idx)

/-- `b - 2`. -/
def b2S : Sym := .bin .add .W64 (.lit 18446744073709551614) (.var Reg64.rcx.idx)

/-- `0x0fff_ffff_ffff_fff8`, R13 past the entry: `isize::MAX / 8` rounded down to a multiple of 8. -/
def maskS : Sym := .lit 1152921504606846968

/-- The spills past the first `malloc`'s call: `8 n`, `b`, the result's address, the prediction's
two words. -/
def spillWords : List Write :=
  [⟨0, 16, 8, n8S⟩, ⟨0, 24, 8, .var Reg64.rcx.idx⟩, ⟨0, 32, 8, .ptr 1 0⟩,
    ⟨0, 40, 8, .var 26⟩, ⟨0, 48, 8, .lit 0⟩, ⟨0, 56, 8, .var 25⟩, ⟨0, 64, 8, .lit 0⟩]

/-- The frame and label words past the first `malloc`'s call. -/
def bodyWords : List Write := frameWords ++ spillWords ++ labWords

/-- The registers every cut past the first call keeps: RSP, `a - 2`, the cursors' and the steps'
pointers, `n`. -/
def bodyRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, a2S), (.rbp, .var 23), (.r15, .var 24), (.r12, nS)]

/-- After the first `malloc`: RAX `A` (ghost 21) or a null pointer. -/
def allocA : Cut2 where
  i := 33
  rs := baseRs
  regs := (.rax, .var 21) :: (.r13, maskS) :: bodyRegs
  words := bodyWords
  bounds := spillAligned
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]
  ret := 86

/-- `n` rounded down to a multiple of eight: RAX past the vector loop over `A`. -/
def n8floorS : Sym := .bin .and .W64 nS maskS

/-- `64 ⌊n / 8⌋`, the vector loop's end over `A` (RCX). -/
def endAS : Sym := .bin .and .W64 (.lit 9223372036854775744) n8S

/-- Element `x` of the array at ghost `p` (8 bytes each). -/
def at8 (p : Nat) (x : Sym) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 x (.lit 8))

/-- A 64-bit lane broadcast to four. -/
def bcast (x : Sym) : List Sym := [x, x, x, x]

/-- Their high halves. -/
def bcastHi (x : Sym) : List Sym := bcast (.bin .shr .W64 x (.lit 32))

/-- The window regions of a loop: the steps', the cursors', the block's, `sz` bytes at ghosts
`w`, `w + 1`, `w + 2`. -/
def winRs (w sz : Nat) : List (Nat × Nat) := [(w, sz), (w + 1, sz), (w + 2, sz)]

/-- `.LPredictionOwn_10`: `A`'s entries from byte offset `x` (ghost 27), eight at a time. -/
def vecA : Cut2 where
  i := 57
  rs := baseRs ++ winRs 28 64
  regs := [(.rsp, .ptr 0 8), (.rbx, a2S), (.rbp, .var 23), (.r15, .var 24), (.r12, nS),
    (.r13, maskS), (.r14, .var 21), (.rax, n8floorS), (.rcx, endAS), (.rdx, .var 27), (.rsi, n8S)]
  vregs := [(.mm0, bcast a2S), (.mm1, bcastHi a2S)]
  words := bodyWords
  bounds := spillAligned
  aliases := [(.bin .add .W64 (.var 24) (.var 27), 6, 0), (.bin .add .W64 (.var 23) (.var 27), 7, 0),
    (.bin .add .W64 (.var 21) (.var 27), 8, 0)]
  labels := baseLabels
  ro := baseRo ++ [6, 7]
  born := [8]
  dirty := [(0, 0, frameSize)]
  ret := 135

/-- `.LPredictionOwn_8`: `A`'s entry `i` (ghost 31). -/
def oneA : Cut2 where
  i := 123
  rs := baseRs ++ winRs 32 8
  regs := [(.rsp, .ptr 0 8), (.rbx, a2S), (.rbp, .var 23), (.r15, .var 24), (.r12, nS),
    (.r13, maskS), (.r14, .var 21), (.rax, .var 31), (.rsi, n8S)]
  words := bodyWords
  bounds := spillAligned
  aliases := [(at8 24 (.var 31), 6, 0), (at8 23 (.var 31), 7, 0), (at8 21 (.var 31), 8, 0)]
  labels := baseLabels
  ro := baseRo ++ [6, 7]
  born := [8]
  dirty := [(0, 0, frameSize)]
  ret := 135

/-- After the second `malloc`: RAX `B` (ghost 35) or a null pointer. -/
def allocB : Cut2 where
  i := 135
  rs := baseRs
  regs := (.rax, .var 35) :: (.r13, maskS) :: (.r14, .var 21) :: bodyRegs
  words := bodyWords
  bounds := spillAligned
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]
  ret := 195

/-- The registers of `B`'s loops: `A`, `B`, `b - 2`, the result. -/
def loopBRegs : List (Reg64 × Sym) :=
  [(.r14, .var 21), (.rax, .var 35), (.rcx, b2S), (.rdi, .ptr 1 0)] ++ bodyRegs

/-- `.LPredictionOwn_16`: `B`'s entries from index `i` (ghost 36), eight at a time. -/
def vecB : Cut2 where
  i := 153
  rs := baseRs ++ winRs 38 64
  regs := (.r13, .bin .and .W64 maskS nS) :: (.rdx, .var 36) :: loopBRegs
  vregs := [(.mm0, bcast b2S), (.mm1, bcastHi b2S)]
  words := bodyWords
  bounds := spillAligned
  aliases := [(at8 24 (.var 36), 6, 0), (at8 23 (.var 36), 7, 0), (at8 35 (.var 36), 8, 0)]
  labels := baseLabels
  ro := baseRo ++ [6, 7]
  born := [8]
  dirty := [(0, 0, frameSize)]

/-- `.LPredictionOwn_18`: `B`'s entry `i` (ghost 37); XMM0 and XMM1 the prediction's words again. -/
def oneB : Cut2 where
  i := 182
  rs := baseRs ++ winRs 41 8
  regs := (.r13, .var 37) :: loopBRegs
  vregs := [(.mm0, [.var 25]), (.mm1, [.var 26])]
  words := bodyWords
  bounds := spillAligned
  aliases := [(at8 24 (.var 37), 6, 0), (at8 23 (.var 37), 7, 0), (at8 35 (.var 37), 8, 0)]
  labels := baseLabels
  ro := baseRo ++ [6, 7]
  born := [8]
  dirty := [(0, 0, frameSize)]

/-! ### The result's words

`.LPredictionOwn_3` computes the four `u32` in XMM0 and stores them at the result: the low word
(`resLo`, the `fp` lanes of `a` and `b`) and the high word (`resHi`, the
`next_free` lanes). The terms are the executor's, built from these pieces:
`lane u v` packs `u`'s and `v`'s low 32 bits, `prodS s` multiplies the lanes of `s` by `(a - 2, b - 2)`
(`vpmulld`), `sumS s f` adds `f` (`vpaddd`), `resS s f` takes the maximum with `LOW` (`vpmaxud`). -/

/-- The low 32 bits of `x`, zero-extended. -/
def tr (x : Sym) : Sym := .un .trunc .W32 x

/-- `x`'s high 32 bits. -/
def hi (x : Sym) : Sym := .bin .shr .W64 x (.lit 32)

/-- `u`'s low 32 bits, then `v`'s. -/
def lane (u v : Sym) : Sym := .bin .or .W64 (tr u) (.bin .shl .W64 v (.lit 32))

/-- `(a - 2, b - 2)`, XMM2's lanes. -/
def abS : Sym := lane a2S b2S

/-- `s`'s lanes times `(a - 2, b - 2)`. -/
def prodS (s : Sym) : Sym :=
  .bin .or .W64 (.bin .mul .W32 (tr s) (tr abS))
    (.bin .shl .W64 (.bin .mul .W32 (hi s) (hi abS)) (.lit 32))

/-- `prodS s` plus `f`'s lanes. -/
def sumS (s f : Sym) : Sym :=
  .bin .or .W64 (.bin .add .W32 (tr (prodS s)) (tr f))
    (.bin .shl .W64 (.bin .add .W32 (hi (prodS s)) (hi f)) (.lit 32))

/-- `max(x, LOW)` of a 32-bit `x`. -/
def maxS (x : Sym) : Sym := .ite (.cmp .ult .W32 x (.lit 65536)) (.lit 65536) x

/-- The lanes of `sumS s f`, each at least `LOW`. -/
def resS (s f : Sym) : Sym :=
  .bin .or .W64 (tr (maxS (tr (sumS s f)))) (.bin .shl .W64 (maxS (hi (sumS s f))) (.lit 32))

/-- The result's low word: `fp + (a - 2) stride` and `fp + (b - 2) stride`, at least `LOW`. -/
def resLo : Sym := resS (lane (.var 26) (tr (.var 26))) (lane (.var 25) (tr (.var 25)))

/-- The result's high word: the same of `next_free` and `dnf`. -/
def resHi : Sym := resS (lane (hi (.var 26)) (hi (.var 26))) (lane (hi (.var 25)) (hi (.var 25)))

/-- `.LPredictionOwn_3`: the result next; `A` and `B` (or `8`, `8` with no cursors). -/
def fin : Cut2 where
  i := 86
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rbx, a2S), (.rcx, b2S), (.rdi, .ptr 1 0), (.r12, nS),
    (.rax, .var 35), (.r14, .var 21)]
  vregs := [(.mm0, [.var 25]), (.mm1, [.var 26])]
  words := frameWords ++ labWords
  bounds := spillAligned
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize), (1, 0, 16)]
  ret := 103

/-- After `free(B)`: the tail call of `free(A)` next; the result's words `resLo` and `resHi` of
`fin` (ghosts 45, 46). -/
def tail : Cut2 where
  i := 103
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .label "free"), (.r14, .var 21)]
  words := frameWords ++ labWords ++ [⟨1, 0, 8, .var 45⟩, ⟨1, 8, 8, .var 46⟩]
  bounds := spillAligned
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize), (1, 0, 16)]

/-- The cuts of the walks: the cuts above and `capacity_overflow`'s call (16). -/
def cuts : List Nat := [16, 33, 57, 86, 103, 123, 135, 153, 182]

end

end ProverX64V3Clmul.Execute.SegRun.Own
