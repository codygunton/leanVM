module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts3
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0

/-!
# `execute_once` (x86-64): the cuts after `Plan::new`'s dispatch (381 to the parts' drop)

From the dispatch's end (381, `ExecOnce.DispBack`'s `backC 381`) `Plan::new` (`execute.rs`) goes on
with `hint_streams` (`Vec::with_capacity(hints)`), the empty `streams`, `stream_of` and `pops`, and
the loop over the tasks' parts (`for (names, ids, p) in parts`, a part 56 bytes: `names`' and
`ids`' `Vec`s and `printing`), then drops the parts left and frees their buffer.

The cuts below carry `ExecOnce`'s regions (`baseRs`) and two label regions: `FastMap::default()`'s
template (region `10`, `.Lanon.607ba1a7bd7acfc380732952602b524f.15`, 32 bytes of `.data.rel.ro`: the
empty group's address `.Lanon.607ba1a7bd7acfc380732952602b524f.14` and three zero words) and
`.LCPI475_0` (region `11`, `(0, -1)`, which `stream_of`'s insert reads at 754). A window a cut adds
is region `12` on. `post`
is the plain cut of `backC 381`: its registers and frame words, with these regions (the bridge from
`backC` is the step proofs', with the post-dispatch heap part).

The frame's words (region `0`, the code's `o(%rsp)` at `o + 8`; run P1j to P1n,
`explore-execonce-p1{j,k,n}.txt`):
- the parts' `Vec` at `120` (capacity, buffer ghost 48, length ghost 49, `rbx` at the dispatch's end)
  and its iterator at `1496` (buffer, next part ghost 68, capacity, end `endS`);
- `streams` at `88` (capacity 56, buffer 57, length 58), its buffer and length also at `712` and
  `24`; `pops` at `600` (59, 60, 61), its buffer also at `16`; `stream_of` at `808` (control bytes
  62, mask 63, growth left 64, items 65), its control bytes also at `80`, its mask at `184`, its
  growth at `720`; `hint_streams` at `216` (capacity 69, buffer 70, length 66); `printing` at `416`
  (67); the part's names' capacity at `440` (71); the witness's bytes `48 len` at `792`.

A part's window (region 12) is born: the parts' buffer is a block of the function's.

The cuts:
- `post` (381): RBX the parts (49), RBP `k` (43), R13 `n`; its walk sets the empty `Vec`s and
  `stream_of` and tests `4 k` (`handle_error` at 405 with RDI zero on a capacity overflow, an internal panic
  and no allocation failure: to be shown dead from `4 k ≤ 2^63 - 4`);
- `al4` (407): `k = 0` to `p451` with the dangling `4`, else `malloc(4 k)` (413);
- `hsRet` (414): `malloc`'s result (53); null to `handle_error` (405 by `.LExecuteExecuteOnce_606`);
- `p451` (451): `hint_streams` (capacity 54, buffer 53); no part to `c893`, else `p470`;
- `p470` (470): the first part (region 12, ghost 48); `None` to `c893`, else `lp79`;
- `lp79` (492, `.LExecuteExecuteOnce_79`): the part (region 12, ghost 55); no names to `c861`, else
  `malloc(4 len)` (513, back at `c514`);
- `c893` (893, `.LExecuteExecuteOnce_141`): the parts left from ghost 80; `c910` (910,
  `.LExecuteExecuteOnce_144`), `c916` and `c922` the loop dropping each (its names' and ids'
  buffers freed through R13, `free`); `c925` (925, `.LExecuteExecuteOnce_149`) frees the parts'
  buffer, back at `c931` (931, `.LExecuteExecuteOnce_151`);
- `c514` (514): the global ids' buffer (72), the part's fields as ghosts (85 to 89, `partW`);
- `c861` (861, `.LExecuteExecuteOnce_136`): a part without names.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `ws` with the words `new` over it (each word of `ws` a word of `new` overlaps dropped). -/
def upd (ws new : List Write) : List Write :=
  new ++ ws.filter fun w => !new.any fun u => u.r == w.r && u.off < w.off + w.n && w.off < u.off + u.n

/-- `FastMap::default()`'s template. -/
def anon15 : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- The empty group (16 bytes `0xff`). -/
def anon14 : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.14"

/-- `stream_of`'s insert's constant `(0, -1)` (16 bytes of `.rodata.cst16`). -/
def lcpi0 : Label := ".LCPI475_0"

/-- The regions past the dispatch: `baseRs`, the template (region 10, ghost 52) and `.LCPI475_0`
(region 11, ghost 156). -/
def rs2 : List (Nat × Nat) := baseRs ++ [(52, 32), (156, 16)]

def labels2 : List (Label × Nat) := baseLabels ++ [(anon15, 10), (lcpi0, 11)]

def ro2 : List Nat := baseRo ++ [10, 11]

/-- The label regions' words. -/
def anonWords : List Write :=
  [⟨10, 0, 8, .label anon14⟩, ⟨10, 8, 8, .lit 0⟩, ⟨10, 16, 8, .lit 0⟩, ⟨10, 24, 8, .lit 0⟩,
    ⟨11, 0, 8, .lit 0⟩, ⟨11, 8, 8, .lit 18446744073709551615⟩]

/-- The frame's 16-byte aligned offsets the code's `vmovaps`/`vmovdqa` reach (the frame's base is
`8` mod `16`), and `.LCPI475_0`'s (`vmovdqa`). -/
def frameAl : List (Sym × Nat) :=
  [120, 472, 824, 1464, 1480, 1496, 2232].map (alignFactAt 0 · 16) ++ [alignFact 11 16]

/-- `post`'s words: `tlsC`'s (the frame's from offset `48`, which the dispatch keeps) and the
template's. -/
def postWords : List Write := tlsWords ++ anonWords

/-- `4 k`, `lea (,%rbp,4)`. -/
def k4S : Sym := .bin .mul .W64 (.var 43) (.lit 4)

/-- **The dispatch's end** (381): RBX the parts (49), RBP `k` (43), R13 `n`. -/
def post : Cut2 where
  i := 381
  ret := 406
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 49), (.rbp, .var 43), (.r13, nS)]
  words := postWords
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- 381 to 391: the parts' `Vec` (120), `streams` (88), `stream_of` (808), `pops` (600). -/
def w381 : List Write :=
  [⟨0, 136, 8, .var 49⟩, ⟨0, 120, 8, .var 49⟩, ⟨0, 128, 8, .var 48⟩, ⟨0, 88, 8, .lit 0⟩,
    ⟨0, 96, 8, .lit 8⟩, ⟨0, 104, 8, .lit 0⟩, ⟨0, 808, 8, .label anon14⟩, ⟨0, 816, 8, .lit 0⟩,
    ⟨0, 824, 8, .lit 0⟩, ⟨0, 832, 8, .lit 0⟩, ⟨0, 600, 8, .lit 0⟩, ⟨0, 608, 8, .lit 8⟩,
    ⟨0, 616, 8, .lit 0⟩]

def words407 : List Write := upd postWords w381

/-- `.LExecuteExecuteOnce_66` (407): RSI `4 k`. -/
def al4 : Cut2 where
  i := 407
  ret := 414
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rsi, k4S), (.rbp, .var 43), (.r13, nS)]
  words := words407
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After `malloc(4 k)` (414): its result (53). -/
def hsRet : Cut2 where
  i := 414
  ret := 406
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rax, .var 53), (.rbx, k4S), (.rbp, .var 43), (.r13, nS)]
  words := words407
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_76` (451): `hint_streams`' capacity RBP (54) and buffer R15 (53). -/
def p451 : Cut2 where
  i := 451
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 54), (.r15, .var 53), (.r13, nS)]
  words := words407
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The parts' end: `buffer + 56 count`. -/
def endS : Sym := .bin .add .W64 (.var 48) (.bin .mul .W64 (.var 49) (.lit 56))

def words470 : List Write :=
  upd words407 [⟨0, 216, 8, .var 54⟩, ⟨0, 224, 8, .var 53⟩, ⟨0, 232, 8, .lit 0⟩,
    ⟨0, 1496, 8, .var 48⟩, ⟨0, 760, 8, .var 49⟩, ⟨0, 1512, 8, .var 49⟩, ⟨0, 696, 8, endS⟩,
    ⟨0, 1520, 8, endS⟩, ⟨0, 16, 8, .lit 8⟩, ⟨0, 752, 8, .var 48⟩]

/-- 470: a first part (region 12, ghost 48, 56 bytes, read-only). -/
def p470 : Cut2 where
  i := 470
  rs := rs2 ++ [(48, 56)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 48), (.rbp, .var 54), (.r15, .var 53), (.r13, nS)]
  words := words470
  bounds := frameAl
  aliases := [(.var 48, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- FxHash's multiplier `0x9e3779b97f4a7c15`. -/
def fxK : Sym := .lit 11400714819323198485

/-- `48 len`, the witness's bytes, as `shl $4; lea (%rax,%rax,2)` forms it. -/
def w48S : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.var Reg64.rcx.idx) (.lit 4))
    (.bin .mul .W64 (.bin .shl .W64 (.var Reg64.rcx.idx) (.lit 4)) (.lit 2))

/-- The parts loop's words (the module's docstring). -/
def lpW : List Write :=
  [⟨0, 16, 8, .var 60⟩, ⟨0, 24, 8, .var 58⟩, ⟨0, 80, 8, .var 62⟩, ⟨0, 88, 8, .var 56⟩,
    ⟨0, 96, 8, .var 57⟩, ⟨0, 104, 8, .var 58⟩, ⟨0, 184, 8, .var 63⟩, ⟨0, 216, 8, .var 69⟩,
    ⟨0, 224, 8, .var 70⟩, ⟨0, 232, 8, .var 66⟩, ⟨0, 416, 8, .var 67⟩, ⟨0, 440, 8, .var 71⟩,
    ⟨0, 600, 8, .var 59⟩, ⟨0, 608, 8, .var 60⟩, ⟨0, 616, 8, .var 61⟩, ⟨0, 696, 8, endS⟩,
    ⟨0, 712, 8, .var 57⟩, ⟨0, 720, 8, .var 64⟩, ⟨0, 752, 8, .var 48⟩, ⟨0, 760, 8, .var 49⟩,
    ⟨0, 792, 8, w48S⟩, ⟨0, 808, 8, .var 62⟩, ⟨0, 816, 8, .var 63⟩, ⟨0, 824, 8, .var 64⟩,
    ⟨0, 832, 8, .var 65⟩, ⟨0, 1496, 8, .var 48⟩, ⟨0, 1504, 8, .var 68⟩,
    ⟨0, 1512, 8, .var 49⟩, ⟨0, 1520, 8, endS⟩]

def lpWs : List Write := upd words470 lpW

/-- **`.LExecuteExecuteOnce_79`** (492): the parts loop's head, the part RCX (region 12, ghost 55),
R14 the next, RBP `pops`' length, RBX FxHash's multiplier. -/
def lp79 : Cut2 where
  i := 492
  ret := 514
  rs := rs2 ++ [(55, 56)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 55), (.r14, addc (.var 55) 56), (.rbp, .var 61),
    (.rbx, fxK), (.r13, nS)]
  words := lpWs
  bounds := frameAl
  aliases := [(.var 55, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- The loop's words without the part's and the caches the paths without a part skip. -/
def lpBase : List Write :=
  lpWs.filter fun w => !(w.r == 0 && [80, 184, 440, 712, 720, 792, 1504].contains w.off)

/-- The parts' drop's words: the iterator at ghost 80. -/
def w893 : List Write := lpBase ++ [⟨0, 1504, 8, .var 80⟩]

/-- `.LExecuteExecuteOnce_141` (893): the parts left from the iterator R14 (ghost 80) on; R12 and
R15 `hint_streams`' length and buffer. -/
def c893 : Cut2 where
  i := 893
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r14, .var 80), (.r12, .var 66), (.r15, .var 70), (.r13, nS)]
  words := w893
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_144` (910): a part left (region 12, ghost 82), R14 its `32` (ghost 81), RBX
the parts left (83), R13 `free`. -/
def c910 : Cut2 where
  i := 910
  ret := 916
  rs := rs2 ++ [(82, 56)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 81), (.rbx, .var 83), (.r13, .label "free"),
    (.r12, .var 66), (.r15, .var 70)]
  words := w893
  bounds := frameAl
  aliases := [(.var 81, 12, 32), (.var 82, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_146` (916): after the names' buffer's `free`. -/
def c916 : Cut2 := { c910 with i := 916, ret := 922 }

/-- 922: after the ids' buffer's `free`. -/
def c922 : Cut2 := { c910 with i := 922, ret := 0 }

/-- `.LExecuteExecuteOnce_149` (925): the parts dropped; their buffer to free. -/
def c925 : Cut2 where
  i := 925
  ret := 931
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r12, .var 66), (.r15, .var 70), (.r13, nS)]
  words := w893
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_151` (931): the parts freed. -/
def c931 : Cut2 := { c925 with i := 931, ret := 0 }

/-- The part's fields past 492 as ghosts: its names' length (85), buffer (86), its ids' capacity
(87), buffer (88), length (89). -/
def partW : List Write :=
  [⟨0, 408, 8, .var 86⟩, ⟨0, 528, 8, .var 87⟩, ⟨0, 200, 8, .var 88⟩, ⟨0, 704, 8, .var 89⟩,
    ⟨0, 576, 8, .var 85⟩]

/-- After `malloc(4 len)` (514): the global ids' buffer (ghost 72). -/
def c514 : Cut2 where
  i := 514
  ret := 3388
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rax, .var 72), (.r12, .var 85),
    (.r15, .bin .mul .W64 (.var 85) (.lit 4)), (.rbp, .var 61), (.rbx, fxK), (.r13, nS),
    (.r14, addc (.var 55) 56)]
  words := upd lpWs (partW ++ [⟨0, 784, 8, addc (.var 55) 56⟩])
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_136` (861): a part without names. -/
def c861 : Cut2 where
  i := 861
  ret := 800
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 61), (.rbx, fxK), (.r13, nS), (.r14, addc (.var 55) 56)]
  words := upd lpWs partW
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The cuts past the dispatch (`Cuts4` to `Cuts6`); the panics' blocks (3033, 3311, 3363, 3366,
3371, 3394), dead leaves; `m.put`'s conflict and spread blocks (3083, 3105, 3229, 3252), leaves this
range stops at. -/
def cuts4 : List Nat :=
  cuts3 ++ [381, 407, 414, 451, 470, 492, 514, 525, 537, 543, 551, 586, 595, 612, 625, 632, 647,
    662, 670, 687, 695, 697, 715, 718, 730, 735, 744, 767, 781, 782, 786, 789, 800, 817, 823, 831,
    835, 841, 849, 852, 861, 879, 893, 910, 916, 922, 925, 931, 954, 974, 980, 987, 993, 1009, 1026,
    1052, 1070, 1074, 1076, 1081, 1104, 1110, 1117, 1137, 1145, 1153, 3033, 3083, 3105, 3218, 3219,
    3224, 3229, 3252, 3311, 3363, 3366, 3371, 3394]

/-- The ranges a walk past the dispatch writes: the frame and the windows `12` to `14`. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, frameSize), (12, 0, 64), (13, 0, 40), (14, 0, 24)]

end

end ProverX64V3Clmul.Execute.ExecOnce
