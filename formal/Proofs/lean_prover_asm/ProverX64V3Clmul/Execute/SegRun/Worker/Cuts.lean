module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0

/-!
# The segment worker (x86-64): the cuts

`map_collect`'s range closure, ingested as `ProverX64V3Clmul.Execute.ExecuteRunClosure0` (747
directives, 62 blocks), by its cuts:

- `0`: the entry, `lo < hi` tested (else the return at `628`, `.LBB499_72`);
- `15` (`.LBB499_2`): segment `c`'s head: its bounds checked, the cursors' count below `2 ^ 60`,
  then `malloc` of `start(a)`'s cursors (`61`), or none if there are no cursors (`72`);
- `start(a)`'s cursors (`62`, after the `malloc`; the loops `91` and `555`), then `start(b)`'s
  (`571`, after the second `malloc` at `570`; the loops `590` and `617`);
- after the cursors (`117`, `.LBB499_12`): `Prediction::args(a)` (`121`), then the `retain` loops
  (`.LBB499_17`, `152`, a segment but the first; `.LBB499_24`, `219`, the first), the
  `Prediction::own` call (`284`), the streams' `malloc` (`342`) and copy (`.LBB499_38`, `350`),
  the counts' `calloc` (`379`), `walk::<Segment>` (`447`);
- the output: `Some` (`.LBB499_56`, `514`) or `None` (the drop at `471`/`494`, the error's frees),
  the cursors freed (`.LBB499_58`, `524`), output `c` written (`.LBB499_59`, `529`), the next `c`.

Region 0 is the frame: six pushes and 2040 bytes of locals, a callee's return slot (2096 bytes
below the entry's RSP) and the return address. Region 1 is the environment's word (RDI), regions
2 to 5 the GOT slots of `malloc`, `calloc`, `memcpy` and `free`, region 6 `emptyTable` (the 32 bytes
of hashbrown's empty `RawTable`, which `HashMap::default()` copies).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 2096

/-- The GOT slots the worker calls through. -/
def gotSyms : List Label := ["malloc", "calloc", "memcpy", "free"]

/-- hashbrown's empty `RawTable<T>` (`RawTable::NEW`): the static empty group's address, then
`bucket_mask`, `growth_left` and `items` all `0`. -/
def emptyTable : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- hashbrown's static empty group (`Group::static_empty`). -/
def emptyGroup : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- `emptyTable`'s words (region 6). -/
def emptyWords : List Write :=
  [⟨6, 0, 8, .label emptyGroup⟩, ⟨6, 8, 8, .lit 0⟩, ⟨6, 16, 8, .lit 0⟩, ⟨6, 24, 8, .lit 0⟩]

/-- The pushed callee-saved registers and the return address. -/
def frameWords : List Write :=
  [⟨0, 2096, 8, .var 16⟩, ⟨0, 2088, 8, .var Reg64.rbp.idx⟩, ⟨0, 2080, 8, .var Reg64.r15.idx⟩,
    ⟨0, 2072, 8, .var Reg64.r14.idx⟩, ⟨0, 2064, 8, .var Reg64.r13.idx⟩,
    ⟨0, 2056, 8, .var Reg64.r12.idx⟩, ⟨0, 2048, 8, .var Reg64.rbx.idx⟩]

/-- The label regions' words: the GOT slots', `emptyTable`'s. -/
def gotWs : List Write := gotWords 1 gotSyms ++ emptyWords

/-- The entry: the frame, the environment's word at RDI, the GOT slots, `emptyTable`, all but the
frame read-only. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 8)] (gotLabs gotSyms ++ [(emptyTable, 32)]) gotWs 0
    (1 :: gotRo 1 gotSyms.length ++ [6])

/-- The GOT slots' label regions. -/
def gotLs : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "calloc", 3), (gotLabel "memcpy", 4), (gotLabel "free", 5),
    (emptyTable, 6)]

/-- The entry's regions: the frame, the environment's word, the GOT slots, `emptyTable`. -/
def entryRs : List (Nat × Nat) := [(17, frameSize + 8), (Reg64.rdi.idx, 8), (18, 8), (19, 8),
  (20, 8), (21, 8), (22, 32)]

/-- The closures' regions, read-only, new at the segment's head: region 7 the `map_collect`
closure (ghost 120, 16 bytes), 8 the dispatch closure (ghost 23, 72 bytes), 9 the prediction
(ghost 24, 96 bytes), 10 the bounds `bounds[c]`, `bounds[c + 1]` (ghost 25, 16 bytes, at
`bp + 8 c`), 11 the outputs' pointer (ghost 27, 8 bytes, holding the outputs' base, ghost 38), 12
`par_lo` (an `Option<u32>`, ghost 33, 8 bytes), 13 and 14 the streams' and the counts' `Vec`s
(ghosts 35, 36, 24 bytes each). -/
def envRs : List (Nat × Nat) :=
  [(120, 16), (23, 72), (24, 96), (25, 16), (27, 8), (33, 8), (35, 24), (36, 24)]

/-- The closures' words: the environment's word the `map_collect` closure; its words the outputs'
pointer's address (ghost 27) and the dispatch closure; the dispatch closure's the bounds' pointer
(ghost 28) and length (ghost 29), the prediction, the page pointers' `Vec` (32), `par_lo`, the
g-power table (34), the streams' `Vec` (35), the counts' `Vec` (36), the plan (37); the bounds
`a = bounds[c]` (30) and `b = bounds[c + 1]` (31). -/
def envWords : List Write :=
  [⟨1, 0, 8, .ptr 7 0⟩, ⟨7, 0, 8, .ptr 11 0⟩, ⟨7, 8, 8, .ptr 8 0⟩, ⟨8, 0, 8, .var 28⟩,
    ⟨8, 8, 8, .var 29⟩, ⟨8, 16, 8, .ptr 9 0⟩, ⟨8, 24, 8, .var 32⟩, ⟨8, 32, 8, .ptr 12 0⟩,
    ⟨8, 40, 8, .var 34⟩, ⟨8, 48, 8, .ptr 13 0⟩, ⟨8, 56, 8, .ptr 14 0⟩, ⟨8, 64, 8, .var 37⟩,
    ⟨10, 0, 8, .var 30⟩, ⟨10, 8, 8, .var 31⟩, ⟨11, 0, 8, .var 38⟩]

/-- `bp + 8 c`, the bounds' window's base (`c` ghost 26). -/
def bwinA : Sym × Nat × Int :=
  (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 26) (.lit 8)), 10, 0)

/-- `bp + 8 (c + 1)`, the window's second word, as `leaq 1(%r8)` and the scaled index give it. -/
def bwinA1 : Sym × Nat × Int :=
  (.bin .add .W64 (.var 28) (.bin .mul .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.lit 8)), 10, 8)

/-- The read-only regions: the environment, the label regions, the closures, the bounds,
`par_lo`, the streams' and the counts' `Vec`s. -/
def roRs : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- `.LBB499_2`, segment `c`'s head: R8 `c` (ghost 26), RDX `hi`, RCX the `map_collect` closure,
R9 `2 ^ 60 - 1`, R13 `malloc`. -/
def head : Cut2 where
  i := 15
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.r8, .var 26), (.rdx, .var Reg64.rdx.idx), (.rcx, .ptr 7 0),
    (.r9, .lit 1152921504606846975), (.r13, .label "malloc")]
  words := frameWords ++ gotWs ++ envWords
  aliases := [bwinA, bwinA1]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]
  ret := 62

/-- **The head, as an edge reaches it**: the closures' regions (7 to 14) new, their words not yet
known. The entry's walk reaches them through loads of loads, the last cut's at the next segment's
bounds; the proof adds their words from the environment's (`At2.reshape`). -/
def head0 : Cut2 := { head with words := frameWords ++ gotWs }

/-- `x - 2` as `leaq -2(%x)` computes it. -/
def sub2 (x : Sym) : Sym := mkAdd64 x (.lit (2 ^ 64 - 2))

/-- The segment's locals at its head's end (body offset `x`, frame offset `x + 8`): `hi`'s check's
constant, `hi`, the `map_collect` closure, the outputs' base, `c`, `c + 1`, `a`, `a - 2`, `b`, the
dispatch closure, the prediction, and the prediction's `at2.next_free` (ghost 108, its word at 28),
`dnf` (109, at 92), `at2.fp` (110, at 24) and `stride` (111, at 88), each a `u32`. -/
def segWords : List Write :=
  [⟨0, 160, 8, .lit 1152921504606846975⟩, ⟨0, 176, 8, .var Reg64.rdx.idx⟩, ⟨0, 168, 8, .ptr 7 0⟩,
    ⟨0, 144, 8, .var 38⟩, ⟨0, 128, 8, .var 26⟩, ⟨0, 152, 8, mkAdd64 (.var 26) (.lit 1)⟩,
    ⟨0, 56, 8, .var 30⟩, ⟨0, 120, 8, .bin .add .W64 (.lit (2 ^ 64 - 2)) (.var 30)⟩,
    ⟨0, 72, 8, .var 31⟩, ⟨0, 48, 8, .ptr 8 0⟩,
    ⟨0, 40, 8, .ptr 9 0⟩, ⟨0, 80, 4, .var 108⟩, ⟨0, 84, 4, .var 109⟩, ⟨0, 88, 4, .var 110⟩,
    ⟨0, 92, 4, .var 111⟩]

/-- Past `start(b)`'s cursors' `malloc` (or with no cursors): the prediction's `at2.fp` (ghost 106)
and `stride` (107) again, for `start(b)`'s frame after `Prediction::own`. -/
def spillWords : List Write := [⟨0, 64, 4, .var 106⟩, ⟨0, 68, 4, .var 107⟩]

/-- After `malloc` of `start(a)`'s cursors: RAX the block (ghost 40) or null, R12 the cursors'
count `n` (ghost 39), RBP `8 n`; R14 and R15 the steps' and the cursors' buffers (ghosts 47, 48:
the prediction's words at 40 and 8). -/
def alloc1 : Cut2 where
  i := 62
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.r12, .var 39),
    (.rbp, .bin .mul .W64 (.var 39) (.lit 8)), (.r13, .label "malloc"),
    (.r14, .var 47), (.r15, .var 48)]
  words := frameWords ++ gotWs ++ envWords ++ segWords
  aliases := [bwinA, bwinA1]
  bounds := [(.var 39, 1152921504606846976)]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]

/-- `.LBB499_12`, before `Prediction::args(a)`: RBX `start(a)`'s cursors' block (ghost 41), R13
`start(b)`'s (ghost 42), RBP `b - 2`, RSI the prediction, R14 the dispatch closure; the call
returns to directive 122. Region 15 is the page pointers' `Vec` (ghost 32), read-only. -/
def preArgs : Cut2 where
  i := 117
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r13, .var 42), (.rbp, sub2 (.var 31)),
    (.rsi, .ptr 9 0), (.r14, .ptr 8 0), (.r12, .var 39)]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(.var 39, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 122

/-! ### The cursors' loops

`start(k).cursors[i] = cursors[i] + (k - 2) steps[i]` for `k = a` into the first block (ghost 41),
then `k = b` into the second (ghost 42): eight at a time (`ymm` lanes, the 32-bit halves multiplied
apart), then one at a time. The prediction's steps' and cursors' pointers are ghosts 47 and 48
(`alloc1`'s). Each loop's cut has three windows, regions 15 to 17: the steps', the
cursors' (read-only) and the block's (born). -/

/-- `n`, the cursors' count. -/
def nS : Sym := .var 39

/-- `8 n`, the blocks' size. -/
def n8S : Sym := .bin .mul .W64 nS (.lit 8)

/-- `n` rounded down to a multiple of eight: the vector loops' end index. -/
def nFloorS : Sym := .bin .and .W64 nS (.lit 1152921504606846968)

/-- `64 ⌊n / 8⌋`, the first vector loop's end byte offset. -/
def endS : Sym := .bin .and .W64 n8S (.lit 9223372036854775744)

/-- Element `x` of the array at ghost `p` (8 bytes each). -/
def at8 (p : Nat) (x : Sym) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 x (.lit 8))

/-- A 64-bit lane broadcast to four. -/
def bcast (x : Sym) : List Sym := [x, x, x, x]

/-- Their high halves. -/
def bcastHi (x : Sym) : List Sym := bcast (.bin .shr .W64 x (.lit 32))

/-- A loop's windows, `sz` bytes at ghosts `w`, `w + 1`, `w + 2`. -/
def winRs (w sz : Nat) : List (Nat × Nat) := [(w, sz), (w + 1, sz), (w + 2, sz)]

/-- The windows at entry `i` of the steps, the cursors and the block at ghost `blk`. -/
def winAl (blk : Nat) (i : Sym) : List (Sym × Nat × Int) :=
  [(at8 47 i, 15, 0), (at8 48 i, 16, 0), (at8 blk i, 17, 0)]

/-- The registers of the first block's loops: the block, `n`, `8 n`, `malloc`, the steps and the
cursors, the prediction, `a - 2`. -/
def loop1Regs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r12, nS), (.rbp, n8S), (.r13, .label "malloc"),
    (.r14, .var 47), (.r15, .var 48), (.rsi, .ptr 9 0), (.rdi, sub2 (.var 30))]

/-- `.LBB499_11`: the first block's entries from byte offset `x` (ghost 43), eight at a time. -/
def vec1 : Cut2 where
  i := 91
  rs := entryRs ++ envRs ++ winRs 44 64
  regs := loop1Regs ++ [(.rax, nFloorS), (.rcx, endS), (.rdx, .var 43)]
  vregs := [(.mm0, bcast (sub2 (.var 30))), (.mm1, bcastHi (sub2 (.var 30)))]
  words := frameWords ++ gotWs ++ envWords ++ segWords
  aliases := [bwinA, bwinA1, (.bin .add .W64 (.var 47) (.var 43), 15, 0),
    (.bin .add .W64 (.var 48) (.var 43), 16, 0), (.bin .add .W64 (.var 41) (.var 43), 17, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15, 16]
  born := [17]
  dirty := [(0, 0, frameSize)]
  ret := 571

/-- `.LBB499_61`: the first block's entry `i` (ghost 49). -/
def one1 : Cut2 where
  i := 555
  rs := entryRs ++ envRs ++ winRs 50 8
  regs := loop1Regs ++ [(.rax, .var 49)]
  words := frameWords ++ gotWs ++ envWords ++ segWords
  aliases := [bwinA, bwinA1] ++ winAl 41 (.var 49)
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15, 16]
  born := [17]
  dirty := [(0, 0, frameSize)]
  ret := 571

/-- After the second `malloc`: RAX the second block (ghost 42) or null. -/
def alloc2 : Cut2 where
  i := 571
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 42), (.rbx, .var 41), (.r12, nS), (.rbp, n8S),
    (.r13, .label "malloc"), (.r14, .var 47), (.r15, .var 48)]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords
  aliases := [bwinA, bwinA1]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]
  ret := 122

/-- The registers of the second block's loops: the blocks, `n`, `b - 2`, the steps and the cursors,
the prediction. -/
def loop2Regs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r13, .var 42), (.r12, nS), (.rbp, sub2 (.var 31)),
    (.r14, .var 47), (.r15, .var 48), (.rsi, .ptr 9 0)]

/-- `.LBB499_67`: the second block's entries from index `i` (ghost 53), eight at a time. -/
def vec2 : Cut2 where
  i := 590
  rs := entryRs ++ envRs ++ winRs 54 64
  regs := loop2Regs ++ [(.rax, nFloorS), (.rcx, .var 53)]
  vregs := [(.mm0, bcast (sub2 (.var 31))), (.mm1, bcastHi (sub2 (.var 31)))]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords
  aliases := [bwinA, bwinA1] ++ winAl 42 (.var 53)
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15, 16]
  born := [17]
  dirty := [(0, 0, frameSize)]
  ret := 122

/-- `.LBB499_70`: the second block's entry `i` (ghost 57). -/
def one2 : Cut2 where
  i := 617
  rs := entryRs ++ envRs ++ winRs 58 8
  regs := loop2Regs ++ [(.rax, .var 57)]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords
  aliases := [bwinA, bwinA1] ++ winAl 42 (.var 57)
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15, 16]
  born := [17]
  dirty := [(0, 0, frameSize)]
  ret := 122

/-- After `Prediction::args(a)`: the seeds' table at body offset 184 (frame 192): its control bytes'
pointer (ghost 61), mask (62), `growth_left` (63) and `items` (64). Region 15 is the page pointers'
`Vec` (ghost 32, 24 bytes), read-only. -/
def postArgs : Cut2 where
  i := 122
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r13, .var 42), (.rbp, sub2 (.var 31)),
    (.r14, .ptr 8 0), (.r12, nS)]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords ++
    [⟨0, 192, 8, .var 61⟩, ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 63⟩, ⟨0, 216, 8, .var 64⟩]
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 285

/-! ### The `retain` loops

`seeds.retain(..)` over the seeds' table (ctrl ghost 61, mask 62): hashbrown's full-bucket iterator
(the bitmask of the group's full bytes, the group's bucket base, the next group's pointer, the full
buckets left) and, for each bucket to drop, `erase`. Loop A (`c ≠ 0`) first writes a seed at
`LOW` or above to its cell in its page; loop B (`c = 0`) only erases. The table's representation
(`SeedTableAt`, `RawTableAtBy.erase`) is the proof's, between the cuts; the walks see one memory
access each, through a window (region 16, and 17 for a second one): born (the table's block and the
pages' cells are outer memory, or not data memory, at the entry) but for the pages' slots.

The regions past the entry's and the closures': 15 the page pointers' `Vec` (ghost 32). The ghosts:
70 the items left (`items` less the erased), 71 `growth_left`, 72 the full buckets left to visit,
73 the pages' count, 74 the pages' pointer, 75 the next group's pointer, 76 the group's bucket base,
77 the group's bitmask; 79 the bucket's `-5 j` (its index `j` in the group), 81 the cell, 82 its
page, 84 the bucket's end (`+ 40`), 85 the page's pointer, 86 the cell's offset in it, 88 the
bucket's index, 89 `(index - 16) & mask`, 92 the control byte `erase` writes, 93 the `growth_left`
after. -/

/-- The frame's words before the loops: the table's header (body 184), the second block (body 8),
the mask (body 24), `b - 2` (body 176). -/
def retainWords0 : List Write :=
  frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords ++
    [⟨0, 192, 8, .var 61⟩, ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 63⟩, ⟨0, 216, 8, .var 64⟩,
      ⟨0, 16, 8, .var 42⟩, ⟨0, 32, 8, .var 62⟩, ⟨0, 184, 8, sub2 (.var 31)⟩]

/-- The frame's words in the loops: also the page pointers' `Vec` (body 128). -/
def retainWords : List Write := retainWords0 ++ [⟨0, 136, 8, .var 32⟩]

/-- Loop A's words: also the pages' pointer (body 16). -/
def retainWordsA : List Write := retainWords ++ [⟨0, 24, 8, .var 74⟩]

/-- A `retain` loop's cut at `i`: windows `win` (regions 16 on), their aliases, the read-only and
born ones among them. -/
def rcut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (win : List (Nat × Nat))
    (al : List (Sym × Nat × Int)) (ro born : List Nat) (bounds : List (Sym × Nat) := []) :
    Cut2 where
  i := i
  rs := entryRs ++ envRs ++ [(32, 24)] ++ win
  regs := (.rsp, .ptr 0 8) :: (.rbx, .var 41) :: (.r12, nS) :: (.r15, .var 61) :: regs
  words := words
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)] ++ al
  bounds := (nS, 1152921504606846976) :: bounds
  labels := gotLs
  ro := roRs ++ 15 :: ro
  born := born
  dirty := [(0, 0, frameSize)]
  ret := 285

/-- Before the first group's load (`items ≠ 0`): the group (region 16, ghost 98, 16 bytes at the
control bytes); RAX the mask, RCX `items`, R8 the page pointers' `Vec`. -/
def group0 : Cut2 :=
  rcut 132 [(.rax, .var 62), (.rcx, .var 64), (.r8, .var 32), (.rsi, .ptr 9 0),
      (.rbp, sub2 (.var 31)), (.r14, .ptr 8 0), (.r13, .var 42)]
    retainWords0 [(98, 16)] [(.var 61, 16, 0)] [16] [16] [alignFact 16 16]

/-- Loop A's registers at its head: the items left, `growth_left` (twice), the buckets left, the
pages' count, the next group, the bucket base, the bitmask, the second block. -/
def regsA : List (Reg64 × Sym) :=
  [(.rcx, .var 70), (.rdx, .var 71), (.r10, .var 71), (.r11, .var 72), (.r9, .var 73),
    (.rsi, .var 75), (.r14, .var 76), (.rdi, .var 77), (.r13, .var 42)]

/-- `.LBB499_17`: loop A's head. -/
def headA : Cut2 := rcut 152 regsA retainWordsA [] [] [] []

/-- `.LBB499_18`: loop A's next group, 16 bytes at ghost 75 (region 16, ghost 78). -/
def groupA : Cut2 :=
  rcut 156 regsA retainWordsA [(78, 16)] [(.var 75, 16, 0)] [16] [16] [alignFact 16 16]

/-- The bucket `-5 j` and the base `r` give: its end, `r - 40 j`. -/
def bucketEnd (r k : Nat) : Sym := .bin .add .W64 (.var r) (.bin .mul .W64 (.var k) (.lit 8))

/-- `.LBB499_19 + 4`: loop A's bucket, 40 bytes ending at `bucketEnd 76 79` (region 16, ghost
80). -/
def bucketA : Cut2 :=
  rcut 167 ((.rbp, .var 79) :: regsA) retainWordsA [(80, 40)] [(bucketEnd 76 79, 16, 40)] [16] [16]

/-- Before the page's pointer: the cell (ghost 81) at or above `LOW`, its page (82) below the
pages' count; the page's slot (region 16, ghost 83, not born). -/
def slotA : Cut2 :=
  rcut 174 ((.rbp, .var 79) :: (.rax, .var 81) :: (.r13, .var 82) :: regsA.dropLast) retainWordsA
    [(83, 8)] [(.bin .add .W64 (.var 74) (.bin .mul .W64 (.var 82) (.lit 8)), 16, 0)] [16] []

/-- Before the seed's copy: the bucket's end (ghost 84), the page (85), the cell's offset (86); the
seed's 32 bytes (region 16, ghost 87) and the cell's (region 17, ghost 90). -/
def copyA : Cut2 :=
  rcut 179 ((.r8, .var 84) :: (.r13, .var 85) :: (.rax, .var 86) :: regsA.dropLast) retainWordsA
    [(87, 32), (90, 32)] [(.var 84, 16, 32), (.bin .add .W64 (.var 85) (.var 86), 17, 0)]
    [16] [16, 17]

/-- Before `erase`'s group loads: the bucket's index (ghost 88) and `(index - 16) & mask` (89);
the groups at them (regions 16, 17, ghosts 94, 95). -/
def eraseA : Cut2 :=
  rcut 188 ((.rbp, .var 88) :: (.rax, .var 89) :: regsA.dropLast) retainWordsA [(94, 16), (95, 16)]
    [(.bin .add .W64 (.var 61) (.var 89), 16, 0), (.bin .add .W64 (.var 61) (.var 88), 17, 0)]
    [16, 17] [16, 17]

/-- Before bucket `index`'s control byte (region 16, 1 byte, ghost 96). -/
def delA : Cut2 :=
  rcut 204 ((.r8, .var 92) :: (.rbp, .var 88) :: (.rax, .var 89) :: (.rdx, .var 93) ::
      (.r10, .var 93) :: (regsA.filter fun p ↦ p.1 != .rdx && p.1 != .r10 && p.1 != .r13))
    retainWordsA [(96, 1)] [(.bin .add .W64 (.var 61) (.var 88), 16, 0)] [] [16]

/-- Before its mirror (region 16, 1 byte, ghost 97, at `(index - 16) & mask + 16`). -/
def mirA : Cut2 :=
  rcut 205 ((.r8, .var 92) :: (.rax, .var 89) :: (.rdx, .var 93) ::
      (.r10, .var 93) :: (regsA.filter fun p ↦ p.1 != .rdx && p.1 != .r10 && p.1 != .r13))
    retainWordsA [(97, 1)] [(.bin .add .W64 (.var 61) (.var 89), 16, -16)] [] [16]

/-- Loop B's registers at its head: the items left, `growth_left` (twice), the buckets left, the
next group, the bucket base, the bitmask, the second block. -/
def regsB : List (Reg64 × Sym) :=
  [(.rcx, .var 70), (.rdx, .var 71), (.r8, .var 71), (.r9, .var 72), (.rsi, .var 75),
    (.r10, .var 76), (.rdi, .var 77), (.r13, .var 42)]

/-- `.LBB499_24`: loop B's head. -/
def headB : Cut2 := rcut 219 regsB retainWords [] [] [] []

/-- `.LBB499_27`: loop B's next group (region 16, ghost 78); R14 the mask. -/
def groupB : Cut2 :=
  rcut 228 ((.r14, .var 62) :: regsB) retainWords [(78, 16)] [(.var 75, 16, 0)] [16] [16]
    [alignFact 16 16]

/-- Loop B's bucket at `-5 j` in RAX (ghost 79; region 16, ghost 80). -/
def bucketB : Cut2 :=
  rcut 239 ((.rax, .var 79) :: (.r14, .var 62) :: regsB) retainWords [(80, 40)]
    [(bucketEnd 76 79, 16, 40)] [16] [16]

/-- Before `erase`'s group loads: the index in R11, `(index - 16) & mask` in RAX. -/
def eraseB : Cut2 :=
  rcut 249 ((.r11, .var 88) :: (.rax, .var 89) :: regsB) retainWords [(94, 16), (95, 16)]
    [(.bin .add .W64 (.var 61) (.var 89), 16, 0), (.bin .add .W64 (.var 61) (.var 88), 17, 0)]
    [16, 17] [16, 17]

/-- Before bucket `index`'s control byte: the byte in BPL. -/
def delB : Cut2 :=
  rcut 266 ((.rbp, .var 92) :: (.r11, .var 88) :: (.rax, .var 89) :: (.rdx, .var 93) ::
      (.r8, .var 93) :: (regsB.filter fun p ↦ p.1 != .rdx && p.1 != .r8))
    retainWords [(96, 1)] [(.bin .add .W64 (.var 61) (.var 88), 16, 0)] [] [16]

/-- Before its mirror. -/
def mirB : Cut2 :=
  rcut 267 ((.rbp, .var 92) :: (.rax, .var 89) :: (.rdx, .var 93) ::
      (.r8, .var 93) :: (regsB.filter fun p ↦ p.1 != .rdx && p.1 != .r8))
    retainWords [(97, 1)] [(.bin .add .W64 (.var 61) (.var 89), 16, -16)] [] [16]

/-! ### After `Prediction::own` -/

/-- After `Prediction::own(a, b)`: its result's four `u32` at body 880 (frame 888, ghosts 104, 105);
the seeds' table's `growth_left` and `items` after `retain` (ghosts 102, 103); RBX the
prediction, R14 and RBP the pages' pointer and count (ghosts 100, 101), R15 the seeds' control
bytes. Its walk reaches the streams' `malloc`, or with no streams `cntS`. -/
def postOwn : Cut2 where
  i := 285
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 9 0), (.r12, nS), (.r13, .var 42), (.r14, .var 100),
    (.rbp, .var 101), (.r15, .var 61)]
  words := frameWords ++ gotWs ++ envWords ++ segWords ++ spillWords ++
    [⟨0, 192, 8, .var 61⟩, ⟨0, 200, 8, .var 62⟩, ⟨0, 208, 8, .var 102⟩, ⟨0, 216, 8, .var 103⟩,
      ⟨0, 16, 8, .var 42⟩, ⟨0, 24, 8, .var 41⟩, ⟨0, 32, 8, .var 62⟩, ⟨0, 184, 8, sub2 (.var 31)⟩,
      ⟨0, 888, 8, .var 104⟩, ⟨0, 896, 8, .var 105⟩]
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 343

/-! ### The segment, the streams, the counts, `walk::<Segment>` -/

/-- `Segment { .. }`'s words (body 216, frame 224, 272 bytes): `events`, `fixups`, `pending` empty
(`Vec`s of capacity `0`, dangling `8` or `4`), `pages` (ghosts 100, 101), the seeds (61, 62, 102,
103), `overlay`, `links` and `cache` empty tables (`emptyTable`), the g-power table (34), `own`
(104, 105), `next` (140, 141), `used` `0`, `par_lo` (142), `counts` `0`, `abandoned` `false`. -/
def segInitWords : List Write :=
  [⟨0, 224, 8, .lit 0⟩, ⟨0, 232, 8, .lit 8⟩, ⟨0, 240, 8, .lit 0⟩, ⟨0, 248, 8, .lit 0⟩,
    ⟨0, 256, 8, .lit 4⟩, ⟨0, 264, 8, .lit 0⟩, ⟨0, 272, 8, .lit 0⟩, ⟨0, 280, 8, .lit 4⟩,
    ⟨0, 288, 8, .lit 0⟩, ⟨0, 296, 8, .var 100⟩, ⟨0, 304, 8, .var 101⟩, ⟨0, 312, 8, .var 61⟩,
    ⟨0, 320, 8, .var 62⟩, ⟨0, 328, 8, .var 102⟩, ⟨0, 336, 8, .var 103⟩,
    ⟨0, 344, 8, .label emptyGroup⟩, ⟨0, 352, 8, .lit 0⟩, ⟨0, 360, 8, .lit 0⟩, ⟨0, 368, 8, .lit 0⟩,
    ⟨0, 376, 8, .label emptyGroup⟩, ⟨0, 384, 8, .lit 0⟩, ⟨0, 392, 8, .lit 0⟩, ⟨0, 400, 8, .lit 0⟩,
    ⟨0, 408, 8, .var 34⟩, ⟨0, 416, 8, .label emptyGroup⟩, ⟨0, 424, 8, .lit 0⟩,
    ⟨0, 432, 8, .lit 0⟩, ⟨0, 440, 8, .lit 0⟩, ⟨0, 448, 8, .var 104⟩, ⟨0, 456, 8, .var 105⟩,
    ⟨0, 464, 4, .var 140⟩, ⟨0, 468, 4, .var 141⟩, ⟨0, 472, 8, .lit 0⟩, ⟨0, 480, 4, .var 142⟩,
    ⟨0, 484, 4, .lit 0⟩, ⟨0, 488, 2, .lit 0⟩]

/-- After the streams' `malloc` (`40 n_s` bytes, `n_s` ghost 128 the streams copied): RAX the
buffer (ghost 121) or null, R13 the run's streams' pointer (130). -/
def mallocS : Cut2 where
  i := 343
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 121), (.rbx, .var 41), (.r12, nS), (.r13, .var 130),
    (.r15, .var 128)]
  words := postOwn.words ++ segInitWords
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]

/-- `rax = 24 + 40 i`, the copy's offset of stream `i`'s `next`. -/
def copyOff (i : Sym) : Sym := .bin .add .W64 (.lit 24) (.bin .mul .W64 i (.lit 40))

/-- `.LBB499_38`: stream `i` (ghost 131) copied with `next = start(a).cursors[i]`: the run's stream
(region 16, ghost 144, 40 bytes), the copy (17, 145), the cursor (18, 146, 8 bytes). The copy and the
cursor are windows into heap blocks the segment allocated, born (their bytes may have been the
runtime's at the entry). -/
def copyS : Cut2 where
  i := 350
  rs := entryRs ++ envRs ++ [(32, 24), (144, 40), (145, 40), (146, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r12, nS), (.r13, .var 130), (.r14, .var 121),
    (.r15, .var 128), (.rcx, .var 131), (.rax, copyOff (.var 131)), (.r8, .ptr 9 0)]
  words := postOwn.words ++ segInitWords
  aliases := [bwinA, bwinA1, (.var 32, 15, 0),
    (.bin .add .W64 (.var 130) (copyOff (.var 131)), 16, 24),
    (.bin .add .W64 (.var 121) (copyOff (.var 131)), 17, 24),
    (.bin .add .W64 (.var 41) (.bin .mul .W64 (.var 131) (.lit 8)), 18, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15, 16, 18]
  born := [17, 18]
  dirty := [(0, 0, frameSize)]

/-- `.LBB499_41`, the streams copied (or none): R14 the copy (ghost 134, or the dangling `8`), R15
their count (128), R8 the prediction. Its walk reaches the counts' `calloc`, or with no counts
`walk::<Segment>`'s call (`atW`). -/
def cntS : Cut2 where
  i := 367
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r12, nS), (.r13, .var 42), (.r14, .var 134),
    (.r15, .var 128), (.r8, .ptr 9 0)]
  words := postOwn.words ++ segInitWords
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 380

/-- The frame's words past the counts' length's spill: `postOwn`'s but the mask's (frame 32) and
`a`'s (frame 56). -/
def countWords : List Write :=
  (postOwn.words.filter fun w ↦ !(w.r == 0 && (w.off == 32 || w.off == 56))) ++ segInitWords

/-- After the counts' `calloc` (`4 n_c` bytes, `n_c` ghost 129): RAX the buffer (ghost 133) or
null, R14 the streams' copy (134, or the dangling `8`), the prediction's pc spilled (147, frame
32). -/
def callocC : Cut2 where
  i := 380
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 133), (.rbx, .var 41), (.rbp, .var 129), (.r12, nS),
    (.r13, .var 42), (.r14, .var 134), (.r15, .var 128)]
  words := countWords ++ [⟨0, 32, 4, .var 147⟩]
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]

/-- `Run::new`'s words (body 488, frame 496, 288 bytes): the streams' copy's `Vec` (capacity and
length `n_s`, ghost 128, pointer 134), the counts' (`n_c`, ghost 129, pointer 148: the `calloc`'d
buffer or the dangling `4`), six empty rows (capacity `0`, pointer `8`, two words `0`), the
profile `None` (`-1`), `steps` `0`, the pc (147), `fp` (170) and `next_free` (171), each a `u32`. -/
def runWords : List Write :=
  [⟨0, 496, 8, .var 128⟩, ⟨0, 504, 8, .var 134⟩, ⟨0, 512, 8, .var 128⟩, ⟨0, 520, 8, .var 129⟩,
    ⟨0, 528, 8, .var 148⟩, ⟨0, 536, 8, .var 129⟩] ++
  ((List.range 6).flatMap fun i ↦
    [⟨0, 544 + 32 * i, 8, .lit 0⟩, ⟨0, 552 + 32 * i, 8, .lit 8⟩, ⟨0, 560 + 32 * i, 8, .lit 0⟩,
      ⟨0, 568 + 32 * i, 8, .lit 0⟩]) ++
  [⟨0, 736, 8, .lit 18446744073709551615⟩, ⟨0, 760, 8, .lit 0⟩, ⟨0, 768, 4, .var 147⟩,
    ⟨0, 772, 4, .var 170⟩, ⟨0, 776, 4, .var 171⟩]

/-- The Keccak steps' empty `Vec` (body 88, frame 96) and the stop `Stop::At` (body 880, frame
888): its tag `2`, the pc (173, reloaded), the stream (172), the pops `b` (31). -/
def lanesStopWords : List Write :=
  [⟨0, 96, 8, .lit 0⟩, ⟨0, 104, 8, .lit 8⟩, ⟨0, 112, 8, .lit 0⟩, ⟨0, 888, 4, .lit 2⟩,
    ⟨0, 892, 4, .var 173⟩, ⟨0, 896, 4, .var 172⟩, ⟨0, 904, 8, .var 31⟩]

/-- `walk::<Segment>`'s call (directive 447): RDI the result (frame 784), RSI the plan (37), RDX
the segment (frame 224), RCX the run (frame 496), R8 the Keccak steps (frame 96), R9 the stop
(frame 888); the frame's words: `postOwn`'s but the spills the counts' path overwrites (frame 32,
56) and own's result (frame 888, 896), the segment's, the run's, the steps' and the stop's. -/
def atW : Cut2 where
  i := 447
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 784), (.rsi, .var 37), (.rdx, .ptr 0 224),
    (.rcx, .ptr 0 496), (.r8, .ptr 0 96), (.r9, .ptr 0 888), (.r14, .ptr 0 888), (.rbx, .var 41),
    (.r12, nS), (.r13, .var 42)]
  words := (postOwn.words.filter fun w ↦
      !(w.r == 0 && (w.off == 32 || w.off == 56 || w.off == 888 || w.off == 896))) ++
    segInitWords ++ runWords ++ lanesStopWords
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 448

/-- `walk::<Segment>`'s result (body 776, frame 784, 104 bytes): thirteen words, ghosts 150 on. -/
def walkRes : List (Nat × Nat × Nat) := (List.range 13).map fun k ↦ (0, 784 + 8 * k, 150 + k)

/-- What `walk::<Segment>` writes in the frame: the Keccak steps' `Vec` (frame 96), the segment,
the run and the result (frame 224 to 888). -/
def walkLim : List (Nat × Nat × Nat) := [(0, 96, 120), (0, 224, 888)]

/-- After `walk::<Segment>`: the result's words; RBX `start(a)`'s cursors' block, R12 `n`. `Ok(true)`
goes on to the run's copy (`memcpy`), else to `errO`. -/
def postWalk : Cut2 where
  i := 448
  rs := entryRs ++ envRs ++ [(32, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r12, nS), (.r13, .var 42), (.r14, .ptr 0 888)]
  words := frameWords ++ gotWs ++ envWords ++ (segWords.filter fun w ↦ w.off != 56) ++
    [⟨0, 16, 8, .var 42⟩, ⟨0, 24, 8, .var 41⟩] ++ walkRes.map fun q ↦ ⟨q.1, q.2.1, 8, .var q.2.2⟩
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)]
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)]
  ret := 459

/-! ### The output

Each cut's walk ends in at most one call, which returns to the cut's `ret`. -/

/-- A cut past `walk::<Segment>`: `postWalk`'s regions and words, the registers `regs`, the
regions `win` past them (the output slot), the call's return `ret`. -/
def ocut (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) (win : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := entryRs ++ envRs ++ [(32, 24)] ++ win
  regs := (.rsp, .ptr 0 8) :: regs
  words := postWalk.words
  aliases := [bwinA, bwinA1, (.var 32, 15, 0)] ++ al
  bounds := [(nS, 1152921504606846976)]
  labels := gotLs
  ro := roRs ++ [15]
  dirty := [(0, 0, frameSize)] ++ (win.zipIdx 16).map fun p ↦ (p.2, 0, p.1.2)
  ret := ret

/-- The registers past the walk: `start(a)`'s and `start(b)`'s cursors' blocks, `n`. -/
def oregs : List (Reg64 × Sym) := [(.rbx, .var 41), (.r12, nS), (.r13, .var 42)]

/-- `Ok(true)`, the run copied out (frame 888, 288 bytes): RBP the segment's `abandoned` (ghost
163). -/
def mc1 : Cut2 :=
  ocut 459 (oregs ++ [(.r14, .ptr 0 888), (.r15, .label "memcpy"), (.rbp, .var 163)]) 464

/-- The segment copied out (frame 1176, 272 bytes); its walk copies the Keccak steps' `Vec` (frame
1448), then drops an abandoned out, else goes to `someO`. -/
def mc2 : Cut2 :=
  ocut 464 (oregs ++ [(.r14, .ptr 0 1176), (.r15, .label "memcpy"), (.rbp, .var 163)]) 472

/-- `.LBB499_56`, `Some(out)`: its first word to R14, the rest to be copied (frame 1472, 576
bytes). -/
def someO : Cut2 := ocut 514 (oregs ++ [(.r15, .label "memcpy")]) 520

/-- The abandoned out dropped. -/
def dropOk : Cut2 := ocut 472 oregs

/-- `Some(out)`: its first word (ghost 164) and the rest copied (frame 1472, 576 bytes). -/
def mc3 : Cut2 := ocut 520 (oregs ++ [(.r14, .var 164)])

/-- `.LBB499_50`, an error or `Ok(false)`: R15 the result's first word (ghost 150). -/
def errO : Cut2 := ocut 477 (oregs ++ [(.r14, .ptr 0 888), (.r15, .var 150)]) 483

/-- An error or `Ok(false)`: the run copied out. -/
def mcE1 : Cut2 :=
  ocut 483 (oregs ++ [(.r14, .ptr 0 888), (.r15, .var 150), (.rbp, .label "memcpy")]) 489

/-- The segment copied out; its walk copies the Keccak steps' `Vec`, then drops the out. -/
def mcE2 : Cut2 :=
  ocut 489 [(.rbx, .var 41), (.r12, nS), (.r13, .ptr 0 888), (.r14, .ptr 0 1176),
    (.r15, .var 150), (.rbp, .label "memcpy")] 495

/-- The out dropped; an error's site's `String` freed next. -/
def dropE : Cut2 := ocut 495 [(.rbx, .var 41), (.r12, nS), (.r15, .var 150)] 503

/-- `None` (`-1`), the output's tag. -/
def noneTag : Sym := .lit 18446744073709551615

/-- The error's first block freed; its message's freed next. -/
def fE1 : Cut2 :=
  ocut 503 [(.rbx, .var 41), (.r12, nS), (.r15, .label "free"), (.r14, noneTag)] 511

/-- The error's second block freed. -/
def fE2 : Cut2 :=
  ocut 511 [(.rbx, .var 41), (.r12, nS), (.r13, .var 42), (.r15, .label "free"), (.r14, noneTag)]

/-- `.LBB499_58`, `start(b)`'s cursors to be freed; R14 the output's tag (ghost 165). -/
def fr1 : Cut2 :=
  ocut 524 (oregs ++ [(.r15, .label "free"), (.r14, .var 165)]) 527

/-- `start(b)`'s cursors freed; R14 the output's tag (ghost 165). -/
def free1 : Cut2 :=
  ocut 527 [(.rbx, .var 41), (.r12, nS), (.r15, .label "free"), (.r14, .var 165)] 529

/-- `start(a)`'s cursors freed. -/
def free2 : Cut2 := ocut 529 [(.r15, .label "free"), (.r14, .var 165)]

/-- Output `c`'s slot, `584 c` past the outputs' base (region 16, ghost 166, 584 bytes). -/
def slotAddr : Sym := .bin .add .W64 (.var 38) (.bin .mul .W64 (.var 26) (.lit 584))

/-- `.LBB499_59`: output `c` next, its tag R14 (ghost 165). -/
def slot : Cut2 := ocut 530 [(.r14, .var 165)] 539 [(166, 584)] [(slotAddr, 16, 0)]

/-- Output `c` written: the tag and the out's 576 bytes. -/
def outW : Cut2 := ocut 539 [] 0 [(166, 584)] [(slotAddr, 16, 0)]

/-- `.LBB499_72`, the return: the frame's pushed registers and return address, the entry's
regions. -/
def fin : Cut2 where
  i := 628
  rs := entryRs
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords ++ gotWs
  labels := gotLs
  ro := [1, 2, 3, 4, 5, 6]
  dirty := [(0, 0, frameSize)]

/-- The calls of stop entries: `capacity_overflow` (`638`), `handle_error` (`644`, `663`, `668`,
`676`), `expect_failed` (`651`), `panic_bounds_check` (`656`, `659`). A walk stops before each, so
that every call a walk ends in returns to its cut's `ret`; each has its own walk to the stop. -/
def stopCalls : List Nat := [638, 644, 651, 656, 659, 663, 668, 676]

/-- The cuts: the segment's head, after the first `malloc`, the first block's loops (eight at a
time `.LBB499_11`, one at a time `.LBB499_61`), after the second `malloc`, the second block's loops
(`.LBB499_67`, `.LBB499_70`), before `Prediction::args`, after it, the `retain` loops' cuts, the
return, and the stop entries' calls. -/
def cuts : List Nat :=
  [15, 62, 91, 117, 122, 132, 152, 156, 167, 174, 179, 188, 204, 205, 219, 228, 239, 249, 266, 267,
    285, 343, 350, 367, 380, 447, 448, 459, 464, 472, 477, 483, 489, 495, 503, 511, 514, 520, 524,
    527, 529, 530, 539, 555, 571, 590, 617, 628] ++ stopCalls

end

end ProverX64V3Clmul.Execute.SegRun.Worker
