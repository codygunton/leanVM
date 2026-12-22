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
- after the cursors (`117`, `.LBB499_12`): `Prediction::args(a)` (`121`), then the `retain` loops
  (`.LBB499_17`, `152`, a segment but the first; `.LBB499_24`, `219`, the first), the
  `Prediction::own` call (`284`), the streams' `malloc` (`342`) and copy (`.LBB499_38`, `350`),
  the counts' `calloc` (`379`), `walk::<Segment>` (`447`);
- the output: `Some` (`.LBB499_56`, `514`) or `None` (the drop at `471`/`494`, the error's frees),
  the cursors freed (`.LBB499_58`, `524`), output `c` written (`.LBB499_59`, `529`), the next `c`.

Region 0 is the frame: six pushes and 2040 bytes of locals, a callee's return slot (2096 bytes
below the entry's RSP) and the return address. Region 1 is the environment's word (RDI), regions
2 to 5 the GOT slots of `malloc`, `calloc`, `memcpy` and `free`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 2096

/-- The GOT slots the worker calls through. -/
def gotSyms : List Label := ["malloc", "calloc", "memcpy", "free"]

/-- The entry: the frame, the environment's word at RDI, the GOT slots. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 8)] gotSyms

/-- The pushed callee-saved registers and the return address. -/
def frameWords : List Write :=
  [⟨0, 2096, 8, .var 16⟩, ⟨0, 2088, 8, .var Reg64.rbp.idx⟩, ⟨0, 2080, 8, .var Reg64.r15.idx⟩,
    ⟨0, 2072, 8, .var Reg64.r14.idx⟩, ⟨0, 2064, 8, .var Reg64.r13.idx⟩,
    ⟨0, 2056, 8, .var Reg64.r12.idx⟩, ⟨0, 2048, 8, .var Reg64.rbx.idx⟩]

/-- The GOT slots' words. -/
def gotWs : List Write := gotWords 1 gotSyms

/-- The GOT slots' label regions. -/
def gotLs : List (Label × Nat) :=
  [(gotLabel "malloc", 2), (gotLabel "calloc", 3), (gotLabel "memcpy", 4), (gotLabel "free", 5)]

/-- The entry's regions: the frame, the environment's word, the GOT slots. -/
def entryRs : List (Nat × Nat) := [(17, frameSize + 8), (Reg64.rdi.idx, 8), (18, 8), (19, 8),
  (20, 8), (21, 8)]

/-- The closures' regions, read-only, new at the segment's head: region 6 the `map_collect`
closure (ghost 22, 16 bytes), 7 the dispatch closure (ghost 23, 72 bytes), 8 the prediction
(ghost 24, 96 bytes), 9 the bounds `bounds[c]`, `bounds[c + 1]` (ghost 25, 16 bytes, at
`bp + 8 c`), 10 the outputs' pointer (ghost 27, 8 bytes, holding the outputs' base, ghost 38). -/
def envRs : List (Nat × Nat) := [(22, 16), (23, 72), (24, 96), (25, 16), (27, 8)]

/-- The closures' words: the environment's word the `map_collect` closure; its words the outputs'
pointer's address (ghost 27) and the dispatch closure; the dispatch closure's the bounds' pointer
(ghost 28) and length (ghost 29), the prediction, the page pointers' `Vec` (32), `par_lo` (33), the
g-power table (34), the streams' `Vec` (35), the counts' `Vec` (36), the plan (37); the bounds
`a = bounds[c]` (30) and `b = bounds[c + 1]` (31). -/
def envWords : List Write :=
  [⟨1, 0, 8, .ptr 6 0⟩, ⟨6, 0, 8, .ptr 10 0⟩, ⟨6, 8, 8, .ptr 7 0⟩, ⟨7, 0, 8, .var 28⟩,
    ⟨7, 8, 8, .var 29⟩, ⟨7, 16, 8, .ptr 8 0⟩, ⟨7, 24, 8, .var 32⟩, ⟨7, 32, 8, .var 33⟩,
    ⟨7, 40, 8, .var 34⟩, ⟨7, 48, 8, .var 35⟩, ⟨7, 56, 8, .var 36⟩, ⟨7, 64, 8, .var 37⟩,
    ⟨9, 0, 8, .var 30⟩, ⟨9, 8, 8, .var 31⟩, ⟨10, 0, 8, .var 38⟩]

/-- `bp + 8 c`, the bounds' window's base (`c` ghost 26). -/
def bwinA : Sym × Nat × Int :=
  (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 26) (.lit 8)), 9, 0)

/-- `bp + 8 (c + 1)`, the window's second word, as `leaq 1(%r8)` and the scaled index give it. -/
def bwinA1 : Sym × Nat × Int :=
  (.bin .add .W64 (.var 28) (.bin .mul .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.lit 8)), 9, 8)

/-- The read-only regions: the environment, the GOT slots, the closures, the bounds. -/
def roRs : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- `.LBB499_2`, segment `c`'s head: R8 `c` (ghost 26), RDX `hi`, RCX the `map_collect` closure,
R9 `2 ^ 60 - 1`, R13 `malloc`. -/
def head : Cut2 where
  i := 15
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.r8, .var 26), (.rdx, .var Reg64.rdx.idx), (.rcx, .ptr 6 0),
    (.r9, .lit 1152921504606846975), (.r13, .label "malloc")]
  words := frameWords ++ gotWs ++ envWords
  aliases := [bwinA, bwinA1]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]
  ret := 62

/-- `x - 2` as `leaq -2(%x)` computes it. -/
def sub2 (x : Sym) : Sym := mkAdd64 x (.lit (2 ^ 64 - 2))

/-- The segment's locals at its head's end (body offset `x`, frame offset `x + 8`): `hi`'s check's
constant, `hi`, the `map_collect` closure, the outputs' base, `c`, `c + 1`, `a`, `a - 2`, `b`, the
dispatch closure, the prediction, and the prediction's frame, stride, `next_free` and its step
(`u32`, from the prediction). -/
def segWords : List Write :=
  [⟨0, 160, 8, .lit 1152921504606846975⟩, ⟨0, 176, 8, .var Reg64.rdx.idx⟩, ⟨0, 168, 8, .ptr 6 0⟩,
    ⟨0, 144, 8, .var 38⟩, ⟨0, 128, 8, .var 26⟩, ⟨0, 152, 8, mkAdd64 (.var 26) (.lit 1)⟩,
    ⟨0, 56, 8, .var 30⟩, ⟨0, 120, 8, sub2 (.var 30)⟩, ⟨0, 72, 8, .var 31⟩, ⟨0, 48, 8, .ptr 7 0⟩,
    ⟨0, 40, 8, .ptr 8 0⟩]

/-- After `malloc` of `start(a)`'s cursors: RAX the block (ghost 40) or null, R12 the cursors'
count `n` (ghost 39), RBP `8 n`; R14 and R15 the steps' and the cursors' buffers. -/
def alloc1 : Cut2 where
  i := 62
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.r12, .var 39),
    (.rbp, .bin .mul .W64 (.var 39) (.lit 8)), (.r13, .label "malloc"),
    (.r14, .load 8 40 8), (.r15, .load 8 8 8)]
  words := frameWords ++ gotWs ++ envWords ++ segWords
  aliases := [bwinA, bwinA1]
  bounds := [(.var 39, 1152921504606846976)]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]

/-- `.LBB499_12`, before `Prediction::args(a)`: RBX `start(a)`'s cursors' block (ghost 41), R13
`start(b)`'s (ghost 42), RBP `b - 2`, RSI the prediction, R14 the dispatch closure; the call
returns to directive 122. -/
def preArgs : Cut2 where
  i := 117
  rs := entryRs ++ envRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 41), (.r13, .var 42), (.rbp, sub2 (.var 31)),
    (.rsi, .ptr 8 0), (.r14, .ptr 7 0), (.r12, .var 39)]
  words := frameWords ++ gotWs ++ envWords ++ segWords
  aliases := [bwinA, bwinA1]
  bounds := [(.var 39, 1152921504606846976)]
  labels := gotLs
  ro := roRs
  dirty := [(0, 0, frameSize)]
  ret := 122

/-- The cuts: the segment's head, after the first `malloc`, `start(a)`'s cursors' loops (eight at a
time `.LBB499_11`, one at a time `.LBB499_61`), before `Prediction::args`, after it, and the
return. -/
def cuts : List Nat := [15, 62, 91, 117, 122, 555, 628]

end

end ProverX64V3Clmul.Execute.SegRun.Worker
