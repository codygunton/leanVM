module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs

/-!
# `Prediction::args` (x86-64): the cuts

`Prediction::args(&self, k)`, ingested as `ProverX64V3Clmul.Execute.PredictionArgs`, by its cuts
(`Elf.X64.Sym.Cfg.Cut2`). The function builds the seeds' `RawTable<(u32, Cell)>` in its frame,
starting from hashbrown's empty table, reserves room for the arguments (`reserve_rehash`), inserts
each argument's key and scaled cell with hashbrown's insert inlined, and copies the table's 32
bytes to the result.

Region 0 is the frame: the 216 bytes below the entry's RSP, a callee's return slot and the return
address. A body offset `x` (from RSP after the prologue) is frame offset `x + 8`. Its words: the
new cell's state byte at 23, the probe's group position at 24 (first the hash's low half), the new
cell's count (`u32`) at 36, the table's header at 40 (`ctrl`, `bucket_mask`, `growth_left`,
`items`), the key at 80, the insert slot found at 88 (first the product of the cell's third lane),
the argument's index at 112, the power at 120, the cell's first two lanes at 136, the constant
`27` at 152 (`F64::inv`'s product), the six pushed registers at 176 to 216, the return address at
224. Region 1 is the result (RDI, 32 bytes), region 2 the prediction (RSI, 96 bytes), region 3
`emptyTable` (hashbrown's empty `RawTable`, which the function copies into its frame), regions 4,
5, 6 the constant pools `.LCPI502_0` (`F64::inv`'s product's lookup), `.LCPI502_1` (the scaled
lanes' lookup) and `.LCPI502_2` (`items += 1` beside `growth_left -= x`). From region 7 on, a cut's
regions are windows: the argument's 48 bytes, or windows into the table's block (`born`).

The ghosts past the entry's: 22, 23 the arguments' pointer and count, 24 `start(k).fp` (a `u32`);
25 the argument's index `i`; 26 the argument's address; 30 to 33
`F64::pow`'s loop (`Args.Pow`: the result, the base, the exponent's two words); 34 to 37 the
table's `ctrl`, `bucket_mask`, `growth_left`, `items`; 40 the key, 41 its hash, 42 to 44 the
scaled cell's lanes, 45 its count, 46 its state byte; 70, 71 the cell's first two lanes, 72, 73 the
carry-less product of its third lane and the power, 74, 75 the hash's halves; the probe: 47 the group's position (before
the mask), 48 the stride, 49 whether an insert slot was found (RSI), 50 that slot, 51 the group's
matches left, 52 and 53 the group's bytes, 54 its position, 55 the insert slot, 56 the slot of the
first group's fix-up, 57 the slot, 58 its control byte, 62 the key's `h2` in each byte; 60, 61,
63 to 67 the windows' bases.

- `entry` (0): `capacity_overflow` (14) past `2 ^ 60` cursors; the empty table in the frame; the
  result (`exit`) with no arguments, else `reserve_rehash(n)`;
- `rehashed` (46): the table reserved; the loop from `i = 0`;
- `head` (119, `.LBB502_4`): argument `i`; its ratio to the power `k - 2` (`pow` at 154 and 131,
  `Args.Pow`), or `1` at `k = 2`;
- `cell` (168, `.LBB502_9`): the key, its hash's halves, the carry-less products of the cell's
  lanes; `reserve_rehash(1)` when `growth_left` is `0` (never: the first reserved room for every
  argument);
- `scaled` (187, `.LBB502_11`): the scaled cell's lanes reduced, the hash; the probe;
- `group` (52, `.LBB502_12`), `loaded` (56): a group of the probe; `hits` (60, `.LBB502_13`): its
  bytes equal to `h2` (a hit, at 104, never: the keys are distinct); `special` (77,
  `.LBB502_16`): the group's `EMPTY` or `DELETED` bytes, then the next group or the insert;
- `slot` (226, `.LBB502_22`): the insert slot, `find_insert_slot`'s fix-up (`fixup`, 260) when its
  byte is full;
- `insert` (231, `.LBB502_24`): the control byte and its mirror, `growth_left`, `items`, the bucket;
  then the next argument or the result;
- `finish` (28, `.LBB502_26`): the table's 32 bytes to the result, the return.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 224

/-- hashbrown's empty `RawTable<T>` (`RawTable::NEW`): the static empty group's address, then
`bucket_mask`, `growth_left` and `items` all `0`. -/
def emptyTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- hashbrown's static empty group (`Group::static_empty`): sixteen `EMPTY` bytes. -/
def emptyGroupLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- `.LCPI502_0`: `F64::inv`'s product's lookup (`Args.Pow`), `gPowersConstWord`. -/
def mulLookupLabel : Label := ".LCPI502_0"

/-- `.LCPI502_1`: the scaled lanes' lookup, `gSpill`. -/
def lanesLookupLabel : Label := ".LCPI502_1"

/-- `.LCPI502_2`: the qwords `0` and `-1`, `vpsubq`'s operand for `growth_left -= x`,
`items += 1`. -/
def stepLabel : Label := ".LCPI502_2"

/-- `.LCPI502_0`'s words. -/
def mulLookupLo : Nat := 0x415a776c2d361b00
def mulLookupHi : Nat := 0x9982afb4f5eec3d8

/-- `.LCPI502_1`'s words. -/
def lanesLookupLo : Nat := 0x6c77415a362d1b00
def lanesLookupHi : Nat := 0xc3d8eef59982b4af

/-- The label regions: `emptyTable` and the three constant pools. -/
def labs : List (Label × Nat) :=
  [(emptyTableLabel, 32), (mulLookupLabel, 16), (lanesLookupLabel, 16), (stepLabel, 16)]

/-- The label regions' words. -/
def labWords : List Write :=
  [⟨3, 0, 8, .label emptyGroupLabel⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩, ⟨3, 24, 8, .lit 0⟩,
    ⟨4, 0, 8, .lit mulLookupLo⟩, ⟨4, 8, 8, .lit mulLookupHi⟩,
    ⟨5, 0, 8, .lit lanesLookupLo⟩, ⟨5, 8, 8, .lit lanesLookupHi⟩,
    ⟨6, 0, 8, .lit 0⟩, ⟨6, 8, 8, .lit 18446744073709551615⟩]

/-- The read-only regions every cut has: the prediction and the label regions. -/
def baseRo : List Nat := [2, 3, 4, 5, 6]

/-- The facts every cut has: the pools 16-aligned (`vmovdqa`), and the frame's 16-byte spills (body
offsets 48, 80, 112, 128, 144) aligned. -/
def baseBounds : List (Sym × Nat) :=
  [alignFact 4 16, alignFact 5 16, alignFact 6 16, alignFactAt 0 56 16, alignFactAt 0 88 16,
    alignFactAt 0 120 16, alignFactAt 0 136 16, alignFactAt 0 152 16]

/-- The entry: the frame, the result at RDI, the prediction at RSI, the label regions. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 96)] labs labWords 46 baseRo
    baseBounds

/-- The regions every cut has: the frame, the result, the prediction, the label regions. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 32), (Reg64.rsi.idx, 96), (18, 32), (19, 16), (20, 16),
    (21, 16)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) :=
  [(emptyTableLabel, 3), (mulLookupLabel, 4), (lanesLookupLabel, 5), (stepLabel, 6)]

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 224, 8, .var 16⟩, ⟨0, 216, 8, .var Reg64.rbp.idx⟩, ⟨0, 208, 8, .var Reg64.r15.idx⟩,
    ⟨0, 200, 8, .var Reg64.r14.idx⟩, ⟨0, 192, 8, .var Reg64.r13.idx⟩,
    ⟨0, 184, 8, .var Reg64.r12.idx⟩, ⟨0, 176, 8, .var Reg64.rbx.idx⟩]

/-- The table's header in the frame: `ctrl`, `bucket_mask`, `growth_left`, `items`. -/
def hdrWords : List Write :=
  [⟨0, 40, 8, .var 34⟩, ⟨0, 48, 8, .var 35⟩, ⟨0, 56, 8, .var 36⟩, ⟨0, 64, 8, .var 37⟩]

/-- `k - 2`, R14 past the entry. -/
def k2S : Sym := .bin .add .W64 (.lit 18446744073709551614) (.var Reg64.rdx.idx)

/-- `start(k).fp` as a `u32`, R13 past the entry: `at2.fp + stride (k - 2)`. -/
def fpS : Sym := .bin .add .W32 (.load 2 24 4) (.bin .mul .W32 (.load 2 88 4) k2S)

/-- The arguments' pointer (ghost 22, R12) and count (ghost 23, R15). -/
def argsPtrS : Sym := .var 22
def argsLenS : Sym := .var 23

/-- The registers every cut past the entry keeps: RSP, the result, the arguments, `start(k).fp`
(ghost 24), `k - 2`. -/
def bodyRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, argsPtrS), (.r13, .var 24), (.r14, k2S),
    (.r15, argsLenS)]

/-- The words every cut past the entry knows: the frame's, the label regions', the header. -/
def bodyWords : List Write := frameWords ++ labWords ++ hdrWords

/-- After `reserve_rehash(n)`: the header the callee's. -/
def rehashed : Cut2 where
  i := 46
  rs := baseRs
  regs := bodyRegs
  words := bodyWords
  bounds := baseBounds
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `pdep`'s mask of the even bits, RDX in the loop. -/
def evenS : Sym := .lit 6148914691236517205

/-- The loop's words: `27` (`F64::inv`'s product) at 152. -/
def loopWords : List Write := bodyWords ++ [⟨0, 152, 8, .lit 27⟩, ⟨0, 160, 8, .lit 0⟩]

/-- `48 i`, the argument's offset. -/
def offS : Sym := .bin .shl .W64 (.bin .add .W64 (.var 25) (.bin .mul .W64 (.var 25) (.lit 2))) (.lit 4)

/-- The argument's address. -/
def argS : Sym := .bin .add .W64 argsPtrS offS

/-- `.LBB502_4`: argument `i` (ghost 25); region 7 its 48 bytes (ghost 26). -/
def head : Cut2 where
  i := 119
  rs := baseRs ++ [(26, 48)]
  regs := (.rcx, .var 25) :: (.rdx, evenS) :: bodyRegs
  words := loopWords
  bounds := baseBounds
  aliases := [(argS, 7, 0)]
  labels := baseLabels
  ro := baseRo ++ [7]
  dirty := [(0, 0, frameSize)]

/-- The words past the head: the index at 112. -/
def argWords : List Write := loopWords ++ [⟨0, 112, 8, .var 25⟩]

/-- A cut of `F64::pow`'s loop (`Args.Pow`): region 7 the argument (ghost 26). -/
def powCut (i : Nat) : Cut2 where
  i := i
  rs := baseRs ++ [(26, 48)]
  regs := (.rax, offS) :: (.rbp, argS) :: (.rcx, .var 30) :: (.r8, .var 31) :: (.rsi, .var 32) ::
    (.rdi, .var 33) :: (.rdx, evenS) :: bodyRegs
  words := argWords
  bounds := baseBounds
  aliases := [(argS, 7, 0)]
  labels := baseLabels
  ro := baseRo ++ [7]
  dirty := [(0, 0, frameSize)]

/-- `.LBB502_6` (154): the exponent's low bit. -/
def powMul : Cut2 := powCut 154

/-- `.LBB502_8` (131): the square, the halving. -/
def powSq : Cut2 := powCut 131

/-- `.LBB502_9`: the power (ghost 30) done; region 7 the argument. -/
def cell : Cut2 where
  i := 168
  rs := baseRs ++ [(26, 48)]
  regs := (.rax, offS) :: (.rbp, argS) :: (.rcx, .var 30) :: (.rdx, evenS) :: bodyRegs
  words := argWords
  bounds := baseBounds
  aliases := [(argS, 7, 0)]
  labels := baseLabels
  ro := baseRo ++ [7]
  dirty := [(0, 0, frameSize)]
  ret := 255

/-- `.LBB502_11`: the key (ghost 40), its hash's halves (74 at 24, 75 in RBP), the cell's count and
state byte, its first two lanes (70, 71) beside the power, the carry-less product of its third lane
and the power (72, 73). -/
def scaled : Cut2 where
  i := 187
  rs := baseRs
  regs := (.rbp, .var 75) :: bodyRegs
  words := argWords ++ [⟨0, 24, 8, .var 74⟩, ⟨0, 36, 4, .var 45⟩, ⟨0, 23, 1, .var 46⟩,
    ⟨0, 80, 8, .var 40⟩, ⟨0, 88, 8, .var 72⟩, ⟨0, 96, 8, .var 73⟩, ⟨0, 120, 8, .var 30⟩,
    ⟨0, 128, 8, .lit 0⟩, ⟨0, 136, 8, .var 70⟩, ⟨0, 144, 8, .var 71⟩]
  bounds := baseBounds
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The key's `h2`. -/
def h2S : Sym := .bin .shr .W64 (.var 41) (.lit 57)

/-- The probe's words: the key, the cell's count and state byte, the insert slot found. -/
def probeWords : List Write :=
  argWords ++ [⟨0, 80, 8, .var 40⟩, ⟨0, 36, 4, .var 45⟩, ⟨0, 23, 1, .var 46⟩, ⟨0, 88, 8, .var 50⟩]

/-- The registers of the probe: the third lane, `ctrl`, `bucket_mask`, the stride, whether a slot
was found, `h2`. -/
def probeRegs : List (Reg64 × Sym) :=
  (.rax, .var 44) :: (.rcx, .var 34) :: (.r9, .var 35) :: (.r11, .var 48) :: (.rsi, .var 49) ::
    (.rdx, h2S) :: bodyRegs

/-- The scaled cell's first lanes (XMM0) and `h2` in each byte (XMM1). -/
def probeVregs : List (RegMm × List Sym) := [(.mm0, [.var 42, .var 43]), (.mm1, [.var 62, .var 62])]

/-- The group's address: `ctrl + (pos & mask)`. -/
def groupS : Sym := .bin .add .W64 (.var 34) (.bin .and .W64 (.var 47) (.var 35))

/-- `.LBB502_12`: a group (position ghost 47); region 7 its 16 control bytes. -/
def group : Cut2 where
  i := 52
  rs := baseRs ++ [(60, 16)]
  regs := (.rbp, .var 47) :: probeRegs
  vregs := probeVregs
  words := probeWords
  bounds := baseBounds
  aliases := [(groupS, 7, 0)]
  labels := baseLabels
  ro := baseRo ++ [7]
  born := [7]
  dirty := [(0, 0, frameSize)]

/-- The group's position, masked. -/
def posS : Sym := .bin .and .W64 (.var 47) (.var 35)

/-- The group's bytes (ghosts 52, 53) in XMM2. -/
def groupVregs : List (RegMm × List Sym) := probeVregs ++ [(.mm2, [.var 52, .var 53])]

/-- After the group's load (56). -/
def loaded : Cut2 where
  i := 56
  rs := baseRs
  regs := (.rbp, posS) :: probeRegs
  vregs := groupVregs
  words := probeWords ++ [⟨0, 24, 8, posS⟩]
  bounds := baseBounds
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The bucket of the lowest match left: `(pos + tzcnt matches) & mask`. -/
def matchS : Sym := .bin .and .W64 (.bin .add .W64 (.var 54) (.un .ctz .W32 (.var 51))) (.var 35)

/-- `-5` times it, R8 at the key's load. -/
def match5S : Sym :=
  .bin .add .W64 (.un .neg .W64 matchS) (.bin .mul .W64 (.un .neg .W64 matchS) (.lit 4))

/-- `.LBB502_13`: the group's matches left (ghost 51); region 7 the key of the lowest's bucket. -/
def hits : Cut2 where
  i := 60
  rs := baseRs ++ [(61, 4)]
  regs := (.r10, .var 51) :: probeRegs
  vregs := groupVregs
  words := probeWords ++ [⟨0, 24, 8, .var 54⟩]
  bounds := baseBounds
  aliases := [(.bin .add .W64 (.var 34) (.bin .mul .W64 match5S (.lit 8)), 7, 40)]
  labels := baseLabels
  ro := baseRo ++ [7]
  born := [7]
  dirty := [(0, 0, frameSize)]

/-- `.LBB502_16`: the group's matches done. -/
def special : Cut2 where
  i := 77
  rs := baseRs
  regs := probeRegs
  vregs := groupVregs
  words := probeWords ++ [⟨0, 24, 8, .var 54⟩]
  bounds := baseBounds
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The registers at the insert slot `s`: the third lane, `ctrl`, `h2`. -/
def slotRegs (s : Sym) : List (Reg64 × Sym) :=
  (.rax, .var 44) :: (.rcx, .var 34) :: (.rdx, h2S) :: (.rdi, s) :: bodyRegs

/-- `.LBB502_22`: the insert slot (ghost 55); region 7 its control byte, region 8 the first group. -/
def slot : Cut2 where
  i := 226
  rs := baseRs ++ [(63, 1), (34, 16)]
  regs := (.r9, .var 35) :: slotRegs (.var 55)
  vregs := [(.mm0, [.var 42, .var 43])]
  words := probeWords
  bounds := baseBounds ++ [alignFact 8 16]
  aliases := [(.bin .add .W64 (.var 34) (.var 55), 7, 0), (.var 34, 8, 0)]
  labels := baseLabels
  ro := baseRo ++ [7, 8]
  born := [7, 8]
  dirty := [(0, 0, frameSize)]

/-- The fix-up (260): the first group's lowest special byte (ghost 56); region 7 its control
byte. -/
def fixup : Cut2 where
  i := 260
  rs := baseRs ++ [(64, 1)]
  regs := (.rsi, .var 35) :: slotRegs (.var 56)
  vregs := [(.mm0, [.var 42, .var 43])]
  words := probeWords
  bounds := baseBounds
  aliases := [(.bin .add .W64 (.var 34) (.var 56), 7, 0)]
  labels := baseLabels
  ro := baseRo ++ [7]
  born := [7]
  dirty := [(0, 0, frameSize)]

/-- `-slot`. -/
def negSlotS : Sym := .un .neg .W64 (.var 57)

/-- The bucket's end: `ctrl - 40 slot`. -/
def bucketEndS : Sym :=
  .bin .add .W64 (.var 34) (.bin .mul .W64 (.bin .add .W64 negSlotS (.bin .mul .W64 negSlotS (.lit 4)))
    (.lit 8))

/-- The mirror's position less 16: `(slot - 16) & mask`. -/
def mirrorS : Sym := .bin .and .W64 (.bin .add .W64 (.var 57) (.lit 18446744073709551600)) (.var 35)

/-- `.LBB502_24`: the slot (ghost 57) and its old control byte (ghost 58); region 7 its control
byte, region 8 its mirror, region 9 its bucket. -/
def insert : Cut2 where
  i := 231
  rs := baseRs ++ [(65, 1), (66, 1), (67, 40)]
  regs := (.rsi, .var 35) :: (.r8, .var 58) :: slotRegs (.var 57)
  vregs := [(.mm0, [.var 42, .var 43])]
  words := probeWords
  bounds := baseBounds
  aliases := [(.bin .add .W64 (.var 34) (.var 57), 7, 0),
    (.bin .add .W64 (.var 34) mirrorS, 8, -16), (bucketEndS, 9, 40)]
  labels := baseLabels
  ro := baseRo
  born := [7, 8, 9]
  dirty := [(0, 0, frameSize)]

/-- `.LBB502_26`: the table's 32 bytes to the result. -/
def finish : Cut2 where
  i := 28
  rs := baseRs
  regs := bodyRegs
  words := bodyWords
  bounds := baseBounds
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The cuts of the walks: the cuts above, `capacity_overflow`'s call (14) and the hit (104). -/
def cuts : List Nat := [14, 28, 46, 52, 56, 60, 77, 104, 119, 131, 154, 168, 187, 226, 231, 260]

end

end ProverX64V3Clmul.Execute.SegRun.Args
