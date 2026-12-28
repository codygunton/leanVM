module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base

/-!
# `segments::run`'s part a2 (x86-64): the iteration check's templates

Part a2 runs from `Checks k` (1123, `.LBB485_134`, `Serial.Checks`), the head of
`for k in 3..=FIRST` (`segments.rs:233`). This module fixes the templates (`Cut2`, built by
`Serial.sc`) of iteration `k`'s check, from the cut to the next iteration's or the drop of the
prediction (`DropPred`, 1545):

- `chk` (1123): the walk to `stop(k)`;
- `aw` (1134): after it, `start_of(run)`'s cursors' `malloc` (or the dangling `8`);
- `am` (1150), `av` (1175), `aq` (1226), `ao` (1244): the cursors copied, 16, 4, 1 at a time;
- `bj` (1251): `pred.start(k)`'s cursors' `malloc`;
- `bm` (1274), `bv` (1299), `bo` (1328): the predicted cursors, 8, 1 at a time;
- `cmp` (1339): the frame and `next_free` compared, then `bcmp` of the cursors;
- `bc` (1354), `f1` (1361), `f2` (1363): after `bcmp` and the two `free`s, `Prediction::args`;
- `hl` (1383): the arguments' table's iteration, a bucket at a time;
- `fr` (1436) and `fe` (1451): the table dropped, the next iteration or the bounds.

The ghosts from 200 on, every a2 template's (`chkW`): the `Stop::At` template's first word (200,
at body offset `128`, also XMM0's low lane at the cut), the segment count (201, at `72`), `n`
(202, `112`), `n - 6` (203, `480`), `reach` (204, `256`), `frame1`'s flag (205, `7`) and block
(206, `48`), the prediction's twelve words (207 to 218, `328` to `416`); R12 the stream (219),
R14 `k` (220). Frame offsets are body offsets plus 8.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

@[expose] public section

/-- The prediction's words in the frame (`PredAt` at `R + 328`): `at2.cursors`' capacity,
pointer and length (207 to 209), `at2`'s frame and `next_free` (210), `dcur`'s capacity, pointer,
length (211 to 213), the arguments' (214 to 216), the pc and stream (217), the stride and `dnf`
(218). -/
def predW : List Write :=
  [⟨0, 336, 8, .var 207⟩, ⟨0, 344, 8, .var 208⟩, ⟨0, 352, 8, .var 209⟩, ⟨0, 360, 8, .var 210⟩,
    ⟨0, 368, 8, .var 211⟩, ⟨0, 376, 8, .var 212⟩, ⟨0, 384, 8, .var 213⟩, ⟨0, 392, 8, .var 214⟩,
    ⟨0, 400, 8, .var 215⟩, ⟨0, 408, 8, .var 216⟩, ⟨0, 416, 8, .var 217⟩, ⟨0, 424, 8, .var 218⟩]

/-- `n` at body offset `112`, until the bounds' block takes its place (directive 1659). -/
def nW : Write := ⟨0, 120, 8, .var 202⟩

/-- The words every a2 template keeps (`Checks`' frame words but `n`). -/
def chkW : List Write :=
  [⟨0, 136, 8, .var 200⟩, ⟨0, 80, 8, .var 201⟩, ⟨0, 488, 8, .var 203⟩,
    ⟨0, 264, 8, .var 204⟩, ⟨0, 15, 1, .var 205⟩, ⟨0, 56, 8, .var 206⟩, ⟨0, 144, 8, .var 318⟩] ++ predW

/-- The frame's spills a2 adds (`vmovdqa` at body offsets `176`, `224`). -/
def a2Aligned : List (Sym × Nat) := [alignFactAt 0 184 16, alignFactAt 0 232 16]

/-- An a2 template: `sc` with `chkW` (a cut's facts by `Top.Bridge`'s `at2_of_base`). -/
def ac (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro : List Nat := [])
    (vregs : List (RegMm × List Sym) := []) (ret : Nat := 0) (bnds : List (Sym × Nat) := []) :
    Cut2 :=
  sc i regs (chkW ++ words) rs al ro [] vregs ret (bnds := bnds)

/-- An a2 template with the spills' alignment (the predicted cursors' loops). -/
def acA (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro : List Nat := [])
    (vregs : List (RegMm × List Sym) := []) : Cut2 :=
  ac i regs words rs al ro vregs (bnds := a2Aligned)

/-- R12 the stream, R13 the `Run`, R14 `k`: the registers the check keeps. -/
def kR : List (Reg64 × Sym) := [(.r12, .var 219), (.r13, .ptr 4 0), (.r14, .var 220)]

/-- **`Checks k`'s template** (1123): XMM0's low lane the `Stop::At` template's first word, ZMM0's other lanes
any (319 to 325: the check stores its own words over the second). -/
def chk : Cut2 :=
  ac 1123 kR [nW]
    (vregs := [(.mm0, [.var 200, .var 319, .var 320, .var 321, .var 322, .var 323, .var 324, .var 325])])

/-- The `Stop` the walk takes, at body offset `1744`: the first word, the stream, `k`. -/
def stopW : List Write := [⟨0, 1752, 8, .var 200⟩, ⟨0, 1760, 4, .var 219⟩, ⟨0, 1768, 8, .var 220⟩]

/-- The walk's result (221, 222) and the `Run`'s words it reads next: the streams' pointer and
count (223, 224), the pc and frame (225), `next_free` (226). -/
def awW : List Write :=
  [nW, ⟨0, 1032, 8, .var 221⟩, ⟨0, 1040, 8, .var 222⟩, ⟨4, 8, 8, .var 223⟩, ⟨4, 16, 8, .var 224⟩,
    ⟨4, 272, 8, .var 225⟩, ⟨4, 280, 8, .var 226⟩]

/-- After the walk (1134). -/
def aw : Cut2 := ac 1134 kR awW

/-- `start_of(run)`'s frame and `next_free`, the 8 bytes at the `Run`'s `276` (317). -/
def startS : Sym := .var 317

/-- The words from the cursors' `malloc` on: the streams' count at `16`, `8 len` at `104`, the start
at `80`. -/
def amW : List Write :=
  awW ++ [⟨0, 24, 8, .var 224⟩, ⟨0, 112, 8, .bin .mul .W64 (.var 224) (.lit 8)⟩, ⟨0, 88, 8, startS⟩]

/-- After `malloc(8 len)` of the cursors (1150): RAX the block (227), RBX the streams, R15 their
count. -/
def am : Cut2 := ac 1150 ((.rax, .var 227) :: (.rbx, .var 223) :: (.r15, .var 224) :: kR) amW

/-- The registers of the cursors' loops: RBP the block, RBX the streams, R15 their count. -/
def aR : List (Reg64 × Sym) := (.rbp, .var 227) :: (.rbx, .var 223) :: (.r15, .var 224) :: kR

/-- The 16-cursor loop (`.LBB485_145`): RAX its end (228), RCX the rest (229), RDX the source
(230), RSI the index (231); the source (region 13, 608 bytes from `rdx - 600`) and the
destination (region 14, 128 bytes). -/
def av : Cut2 :=
  ac 1175 ([(.rax, .var 228), (.rcx, .var 229), (.rdx, .var 230), (.rsi, .var 231)] ++ aR) amW
    (rs := [(232, 608), (233, 128)])
    (al := [(.var 230, 13, 600), (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 231) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 4-cursor loop (`.LBB485_148`): RAX its end (234), RCX the index (235), RDX the source
(236); the source (region 13, 128 bytes from `rdx - 120`), the destination (region 14). -/
def aq : Cut2 :=
  ac 1226 ([(.rax, .var 234), (.rcx, .var 235), (.rdx, .var 236)] ++ aR) amW
    (rs := [(237, 128), (238, 32)])
    (al := [(.var 236, 13, 120), (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 235) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 1-cursor loop (`.LBB485_150`): RAX the index (239), RCX the source (240). -/
def ao : Cut2 :=
  ac 1244 ([(.rax, .var 239), (.rcx, .var 240)] ++ aR) amW
    (rs := [(241, 8), (242, 8)])
    (al := [(.var 240, 13, 0), (.bin .add .W64 (.var 227) (.bin .mul .W64 (.var 239) (.lit 8)), 14, 0)])
    (ro := [13])

/-- After the cursors (`.LBB485_151`): RBP the block (`8` without cursors). -/
def bj : Cut2 := acA 1251 ((.rbp, .var 227) :: kR) amW

/-- `m = min(at2.cursors.len(), dcur.len())` (316). -/
def mS : Sym := .var 316

/-- `k - 2`. -/
def k2S : Sym := .bin .add .W64 (.var 220) (.lit 18446744073709551614)

/-- The words from the predicted cursors' `malloc` on: the stride and `dnf` at `176`, `at2`'s at
`224`, `k - 2` at `248`, `k` at `24`, `8 m` at `192`. -/
def bmW : List Write :=
  amW ++ [⟨0, 184, 8, .var 218⟩, ⟨0, 192, 8, .lit 0⟩, ⟨0, 232, 8, .var 210⟩, ⟨0, 240, 8, .lit 0⟩,
    ⟨0, 256, 8, k2S⟩, ⟨0, 32, 8, .var 220⟩,
    ⟨0, 200, 8, .bin .mul .W64 mS (.lit 8)⟩]

/-- After `malloc(8 m)` (1274): RAX the block (243), R13 `at2.cursors`, R14 `dcur`, R15 `m`, RBP
the first block. -/
def bm : Cut2 :=
  acA 1274 [(.rax, .var 243), (.rbp, .var 227), (.r12, .var 219), (.r13, .var 208), (.r14, .var 212),
    (.r15, mS)] bmW

/-- A 64-bit lane broadcast to four. -/
def bcast (x : Sym) : List Sym := [x, x, x, x]

/-- The registers of the predicted cursors' loops. -/
def bR : List (Reg64 × Sym) :=
  [(.rbx, .var 243), (.rbp, .var 227), (.r12, .var 219), (.r13, .var 208), (.r14, .var 212),
    (.r15, mS), (.rdx, k2S)]

/-- The 8-cursor loop (`.LBB485_158`): RCX the byte offset (244), RSI its end, RAX `m` rounded
down; `at2.cursors`, `dcur`, the block from `rcx` (regions 13 to 15, 64 bytes). -/
def bv : Cut2 :=
  acA 1299 ([(.rcx, .var 244)] ++ bR) bmW
    (rs := [(245, 64), (246, 64), (247, 64)])
    (al := [(.bin .add .W64 (.var 208) (.var 244), 13, 0), (.bin .add .W64 (.var 212) (.var 244), 14, 0),
      (.bin .add .W64 (.var 243) (.var 244), 15, 0)])
    (ro := [13, 14]) (vregs := [(.mm0, bcast k2S), (.mm1, bcast (.bin .shr .W64 k2S (.lit 32)))])

/-- Element `x` of the array at ghost `p` (8 bytes each). -/
def at8 (p : Nat) (x : Sym) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 x (.lit 8))

/-- The 1-cursor loop (`.LBB485_160`): RAX the index (248); XMM1, XMM2 the 16 bytes at body offsets
`224` and `176`. -/
def bo : Cut2 :=
  acA 1328 ((.rax, .var 248) :: bR) bmW
    (rs := [(249, 8), (250, 8), (251, 8)])
    (al := [(at8 208 (.var 248), 13, 0), (at8 212 (.var 248), 14, 0), (at8 243 (.var 248), 15, 0)])
    (ro := [13, 14]) (vregs := [(.mm1, [.var 210, .lit 0]), (.mm2, [.var 218, .lit 0])])

/-- The comparison (`.LBB485_162`): RBX the second block (`8` without cursors), RDX `k - 2`, R15
`m`, XMM1, XMM2 `at2`'s and the step's words. -/
def cmp : Cut2 :=
  ac 1339 [(.rbx, .var 243), (.rbp, .var 227), (.r12, .var 219), (.r13, .ptr 4 0), (.r14, .var 220),
    (.r15, mS), (.rdx, k2S)] amW
    (vregs := [(.mm1, [.var 210]), (.mm2, [.var 218])])

/-- After `bcmp` (1354): EAX its result (252). -/
def bc : Cut2 :=
  ac 1354 [(.rax, .var 252), (.rbx, .var 243), (.rbp, .var 227), (.r12, .var 219), (.r13, .ptr 4 0),
    (.r14, .var 220), (.r15, mS)] amW

/-- After the first `free` (1361): RBX `free`'s address, RBP the first block. -/
def f1 : Cut2 := ac 1361 ((.rbx, .label "free") :: (.rbp, .var 227) :: kR) amW

/-- Before `Prediction::args` (1363). -/
def f2 : Cut2 := ac 1363 kR amW

/-- The arguments' table (`HashMap<u32, Cell>` at body offset `1024`): its control bytes (253),
mask (254), items (255); `k + 1` at `24`. -/
def tW0 : List Write :=
  [⟨0, 1032, 8, .var 253⟩, ⟨0, 1040, 8, .var 254⟩, ⟨0, 1056, 8, .var 255⟩,
    ⟨0, 32, 8, .bin .add .W64 (.var 220) (.lit 1)⟩]

/-- `tW0` and `n`. -/
def tW : List Write := nW :: tW0

/-- `x`'s low 16 bits clear: a 16-aligned address. -/
def align16 (x : Sym) : Sym × Nat := (.bin .and .W64 x (.lit 15), 1)

/-- After `Prediction::args` (1368): the table at body offset `1024`. -/
def ta0 : Cut2 := ac 1368 kR (nW :: tW0.take 3)

/-- The table's first group's load (1372): RBP the control bytes, RBX the mask; the group (region
13, 16-aligned); `k + 1` at `24`. -/
def ta : Cut2 :=
  ac 1372 [(.rbp, .var 253), (.rbx, .var 254), (.r12, .var 219), (.r13, .ptr 4 0)] tW
    (rs := [(253, 16)]) (al := [(.var 253, 13, 0)]) (ro := [13])
    (bnds := [alignFactAt 13 0 16])

/-- The registers of the table's iteration: RCX the items left (256), R10 the group's full mask
(257), RAX the next group (258), R9 the group's first bucket's end (259); RBP the control bytes,
RBX the mask, RDX the cells' count (260), R8 the pages (261), RSI their count (262). -/
def hR : List (Reg64 × Sym) :=
  [(.rcx, .var 256), (.r10, .var 257), (.rax, .var 258), (.r9, .var 259), (.rbp, .var 253),
    (.rbx, .var 254), (.rdx, .var 260), (.r8, .var 261), (.rsi, .var 262), (.r12, .var 219),
    (.r13, .ptr 4 0)]

/-- The table's iteration (`.LBB485_169`). -/
def hl : Cut2 := ac 1383 hR tW

/-- The next group's load (`.LBB485_171`): the group (region 13, 16-aligned). -/
def hg : Cut2 :=
  ac 1388 hR tW (rs := [(258, 16)]) (al := [(.var 258, 13, 0)]) (ro := [13])
    (bnds := [alignFactAt 13 0 16])

/-- A full bucket (directive 1399): R11 `-5 i` (263) for the bucket's index `i` in its group; the
bucket's 40 bytes (region 13, from `r9 + 8 r11 - 40`). -/
def hk : Cut2 :=
  ac 1399 ((.r11, .var 263) :: hR) tW (rs := [(264, 40)])
    (al := [(.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8)), 13, 40)]) (ro := [13])

/-- The bucket's cell, `key` below the cells' count (directive 1406): R14 the key (265), RDI its
page (`key >> 16`); the page's pointer (region 14), the cell (region 15). -/
def hp : Cut2 :=
  ac 1406 ([(.r11, .var 263), (.r14, .var 265), (.rdi, .bin .shr .W32 (.var 265) (.lit 16))] ++ hR)
    tW (rs := [(264, 40), (267, 8), (268, 32)])
    (al := [(.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8)), 13, 40),
      (.bin .add .W64 (.var 261) (.bin .mul .W64 (.bin .shr .W32 (.var 265) (.lit 16)) (.lit 8)), 14, 0),
      (.bin .add .W64 (.load 14 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 265)) (.lit 5)), 15, 0)])
    (ro := [13, 14, 15])

/-- The table's drop (`.LBB485_192`). -/
def fr : Cut2 := ac 1436 [(.rbp, .var 253), (.rbx, .var 254), (.r12, .var 219), (.r13, .ptr 4 0)] tW

/-- After the table's `free` (directive 1450). -/
def fr1 : Cut2 := ac 1450 [(.r12, .var 219), (.r13, .ptr 4 0)] tW

/-- After the iteration (`.LBB485_195`): XMM0 the 16 bytes at body offset `128`. -/
def fe : Cut2 :=
  ac 1451 [(.r12, .var 219), (.r13, .ptr 4 0)] tW (vregs := [(.mm0, [.var 200, .var 318])])

/-! ## The bounds -/

/-- The bounds' `Vec<usize>` (`(0..=segs).map(...)`) from its `__rust_alloc` on: R15 `frame1`'s
block, R14 its alignment. -/
def ba : Cut2 := ac 1471 [(.rax, .var 280), (.r13, .lit 2305843009213693952), (.r14, .lit 8)] tW

/-- The registers of the bounds' loop: RBP, RBX the block (280), R8 `segs`, R9 `n - 6`, RSI
`segs` rounded down to even, RDI `2 (n - 6)`; RCX `c (n - 6)` (281), R13 the index `c` (282). -/
def lR : List (Reg64 × Sym) :=
  [(.rbp, .var 280), (.rbx, .var 280), (.r8, .var 201), (.r9, .var 203),
    (.rsi, .bin .and .W64 (.lit 2305843009213693950) (.var 201)),
    (.rdi, .bin .add .W64 (.lit 18446744073709551604) (.bin .mul .W64 (.var 202) (.lit 2))),
    (.rcx, .var 281), (.r13, .var 282)]

/-- The bounds' loop (`.LBB485_205`), two bounds a turn: the turn's entries (region 13, 16 bytes
at `rbp + 8 r13`); the divisions' results (283 to 286). -/
def bl : Cut2 :=
  ac 1621 lR tW (rs := [(287, 16)]) (al := [(at8 280 (.var 282), 13, 0)])

/-- The registers at the bounds' last: RBP the block, R8 `segs`, R9 `n - 6`, R13 the index. -/
def zR : List (Reg64 × Sym) :=
  [(.rbp, .var 280), (.rbx, .var 280), (.r8, .var 201), (.r9, .var 203), (.r13, .var 282)]

/-- The bounds' last (`.LBB485_214`) for an odd `segs`: the entries at the index (region 13) and at `segs`
(region 14). -/
def bz : Cut2 :=
  ac 1657 zR tW (rs := [(288, 8), (315, 8)]) (al := [(at8 280 (.var 282), 13, 0), (at8 280 (.var 201), 14, 0)])

/-- The same for an even `segs`, where the index is `segs`: that entry (region 13). -/
def bzE : Cut2 := ac 1657 zR tW (rs := [(315, 8)]) (al := [(at8 280 (.var 201), 13, 0)])

/-- Before `Prediction::own` (directive 1707): the bounds' block at `112`, R8 `segs`, R13 the
index. -/
def bw : Cut2 := ac 1707 [(.rbp, .var 280), (.rbx, .var 280), (.r8, .var 201), (.r13, .var 282), (.rcx, .var 289),
    (.r15, .ptr 3 0)]
  (tW0 ++ [⟨0, 120, 8, .var 280⟩]) (rs := [(290, 8)]) (al := [(.var 280, 13, 0)]) (ro := [13])

/-- A failed comparison of the starts (`.LBB485_213`): RBP the first block. -/
def dc : Cut2 := ac 1653 [(.rbp, .var 227)] amW

/-- `free(rbp)` before the prediction's drop (`.LBB485_184`): RBP a block of the function's
(269). -/
def d184 : Cut2 := ac 1541 [(.rbp, .var 269)] []

/-- **`DropPred`'s template** (1545, `.LBB485_185`). -/
def dp : Cut2 := ac 1545 [] []

/-- After the drop's first `free` (`.LBB485_187`). -/
def dp1 : Cut2 := ac 1551 [] []

/-- After the drop's second `free` (directive 1563). -/
def dp2 : Cut2 := ac 1563 [] []

/-- After the drop's third `free` (directive 1573). -/
def dp3 : Cut2 := ac 1573 [] []

/-- The walk failed (`.LBB485_788`): RCX the error's first word (270), AL its next byte (271). -/
def e0 : Cut2 := ac 4858 [(.rcx, .var 221), (.rax, .var 271)] awW

/-- The error's drop of the prediction, after each `free` (4875, 4881, 4887) and `frame1`'s
(4893): RBX `frame1`'s block. -/
def e1 : Cut2 := ac 4875 [(.rbx, .var 206)] []
def e2 : Cut2 := ac 4881 [(.rbx, .var 206)] []
def e3 : Cut2 := ac 4887 [(.rbx, .var 206)] []

/-- After `frame1`'s `free` on the error's path (directive 4893): `Ret` next. -/
def e4 : Cut2 := ac 4893 [] []

/-- The program ended (`.LBB485_796`): `break 'loops`, the prediction dropped, then `Ok(true)`. -/
def h0 : Cut2 := ac 4894 [] []
def h1 : Cut2 := ac 4899 [] []
def h2 : Cut2 := ac 4905 [(.rbx, .var 206)] []
def h3 : Cut2 := ac 4910 [(.rbx, .var 206)] []

/-- After `frame1`'s `free` (`.LBB485_785`): the result `Ok(true)` next. -/
def h4 : Cut2 := ac 4839 [] []

/-- The cuts' and stops' directives of the check. -/
def stops : List Nat :=
  [1123, 1134, 1150, 1175, 1226, 1244, 1251, 1274, 1299, 1328, 1339, 1354, 1361, 1363, 1368, 1372, 1383,
    1388, 1399, 1406, 1436, 1450, 1451, 1541, 1545, 1551, 1563, 1573, 1589, 1653, 4839, 4843,
    4858, 4875, 4881, 4887, 4893, 4894, 4899, 4905, 4910, 1471, 1621, 1657, 1707, 1711]

/-! ## `unseen_is_empty` -/

/-- `Prediction::own`'s result at body offset `1024` (291, 292: the frames' and the heaps' `u32`
pairs) and the bounds' block at `112`. -/
def oW : List Write := [⟨0, 120, 8, .var 280⟩, ⟨0, 1032, 8, .var 291⟩, ⟨0, 1040, 8, .var 292⟩]

/-- After `Prediction::own` (1711): RBP, RBX the bounds' block, R13 the index, R15 the `Mem`. -/
def ow0 : Cut2 := ac 1711 [(.rbp, .var 280), (.rbx, .var 280), (.r13, .var 282), (.r15, .ptr 3 0)] oW

/-- The links' first group's load (1714): RAX the control bytes (314), RCX the items (321); the
group (region 13, 16-aligned). -/
def ow : Cut2 :=
  ac 1714 [(.rax, .var 314), (.rcx, .var 321), (.rbp, .var 280), (.rbx, .var 280),
      (.r13, .bin .add .W64 (.var 282) (.lit 2)), (.r15, .ptr 3 0)]
    oW (rs := [(314, 16)]) (al := [(.var 314, 13, 0)]) (ro := [13])
    (bnds := [alignFactAt 13 0 16])

/-- The registers of the links' iteration: RAX the group's buckets' end (293), RCX the items left
(294), R10 the group's full mask (295), RDX the next group (296), R15 the `Mem`, ESI to R9D the own
ranges' ends. -/
def lkR : List (Reg64 × Sym) :=
  [(.rax, .var 293), (.rcx, .var 294), (.r10, .var 295), (.rdx, .var 296), (.r15, .ptr 3 0),
    (.rsi, .un (.bytes 0 4) .W64 (.var 291)), (.rdi, .un (.bytes 4 4) .W64 (.var 291)),
    (.r8, .un (.bytes 0 4) .W64 (.var 292)), (.r9, .un (.bytes 4 4) .W64 (.var 292)),
    (.rbp, .var 280), (.rbx, .var 280), (.r13, .bin .add .W64 (.var 282) (.lit 2))]

/-- The links' iteration (`.LBB485_226`). -/
def lk : Cut2 := ac 1722 lkR oW

/-- The links' next group (`.LBB485_228`): the group (region 13, 16-aligned). -/
def lg : Cut2 :=
  ac 1727 lkR oW (rs := [(296, 16)]) (al := [(.var 296, 13, 0)]) (ro := [13])
    (bnds := [alignFactAt 13 0 16])

/-- A full bucket of the links (directive 1739): R14 the bucket's end (297); its key (region 13, 4
bytes at `r14 - 32`). -/
def lb : Cut2 :=
  ac 1739 ((.r14, .var 297) :: lkR) oW (rs := [(298, 4)]) (al := [(.var 297, 13, 32)]) (ro := [13])

/-- The frames' scan's registers (`.LBB485_238`, `.LBB485_247`): RBX the bound (299), RAX the last
bound's, ECX `at2.fp`, EDX the stride, RSI the cells' count (300), R8 the pages (301), R12 their
count (302); the bound (region 13). -/
def fsR : List (Reg64 × Sym) :=
  [(.rbx, .var 299),
    (.rax, .bin .add .W64 (.lit 18446744073709551608)
      (.bin .add .W64 (.var 280) (.bin .mul .W64 (.bin .add .W64 (.var 282) (.lit 2)) (.lit 8)))),
    (.rcx, .un (.bytes 0 4) .W64 (.var 210)), (.rdx, .un (.bytes 0 4) .W64 (.var 218)),
    (.rsi, .var 300), (.r8, .var 301), (.r12, .var 302), (.r15, .ptr 3 0), (.rbp, .var 280)]

/-- The words of the frames' scan: the index at `80`. -/
def fsW : List Write := oW ++ [⟨0, 88, 8, .bin .add .W64 (.var 282) (.lit 2)⟩]

/-- A middle bound's frame (`.LBB485_238`). -/
def fs : Cut2 :=
  ac 1782 fsR fsW (rs := [(303, 8)]) (al := [(.var 299, 13, 0)]) (ro := [13])

/-- A middle bound's frame, without cursors (`.LBB485_247`). -/
def fs' : Cut2 :=
  ac 1826 fsR fsW (rs := [(303, 8)]) (al := [(.var 299, 13, 0)]) (ro := [13])

/-- A frame's cell (`.LBB485_241`, `.LBB485_250`): R10 the cell (304), R9 the cells left (305). -/
def fc : Cut2 := ac 1803 ((.r10, .var 304) :: (.r9, .var 305) :: fsR) fsW
def fc' : Cut2 := ac 1847 ((.r10, .var 304) :: (.r9, .var 305) :: fsR) fsW

/-- A frame's cell below the cells' count (directives 1810, 1854): its page's pointer (region 13)
and the cell (region 14). -/
def fpR : List (Reg64 × Sym) := (.r10, .var 304) :: (.r9, .var 305) :: (.rdi, .bin .shr .W64 (.var 304) (.lit 16)) :: fsR
def fpAl : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 301) (.bin .mul .W64 (.bin .shr .W64 (.var 304) (.lit 16)) (.lit 8)), 13, 0),
    (.bin .add .W64 (.load 13 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 304)) (.lit 5)), 14, 0)]
def fp : Cut2 := ac 1810 fpR fsW (rs := [(307, 8), (308, 32)]) (al := fpAl) (ro := [13, 14])
def fp' : Cut2 := ac 1854 fpR fsW (rs := [(307, 8), (308, 32)]) (al := fpAl) (ro := [13, 14])

/-! ## `reserve` and `grow_to` -/

/-- After the scan (`.LBB485_254`): R12 the pages' count (302), R15 the `Mem`. -/
def rs0 : Cut2 := ac 1862 [(.r12, .var 302), (.r15, .ptr 3 0), (.rbp, .var 280)] fsW

/-- The pages enough (`.LBB485_255`). -/
def rz : Cut2 := ac 1867 [(.r15, .ptr 3 0)] oW

/-- **`Ready`'s template** (1873, `.LBB485_256`): RBX the bounds' block. -/
def ready : Cut2 := ac 1873 [(.rbx, .var 280)] oW

/-- After `GPow::extend` (4363). -/
def ex : Cut2 := ac 4363 [(.rbx, .var 280), (.r15, .ptr 3 0)] oW

/-- The pages' loop's registers: R12 the count (309), R14 the target (310), R15 the `Mem`. -/
def pR : List (Reg64 × Sym) := [(.r12, .var 309), (.r14, .var 310), (.r15, .ptr 3 0)]

/-- The pages' loop (`.LBB485_261`, 1903): `calloc` of a page next. -/
def pl : Cut2 := ac 1903 pR oW

/-- After `calloc` of a page (1907): RAX the page (311). -/
def rc : Cut2 := ac 1907 ((.rax, .var 311) :: pR) oW

/-- After `grow_one` of the page table (1914): RBX the page (311). -/
def rg : Cut2 := ac 1914 ((.rbx, .var 311) :: pR) oW

/-- The page's push (`.LBB485_260`): the page table's slot (region 13 at the table's pointer
plus `8 r12`). -/
def rp : Cut2 :=
  ac 1896 ((.rbx, .var 311) :: pR) oW (rs := [(313, 8)])
    (al := [(.bin .add .W64 (.load 3 8 8) (.bin .mul .W64 (.var 309) (.lit 8)), 13, 0)])

/-- The stops of the bounds' divisions. -/
def stopsD : List Nat := [1621, 1657, 1707]

/-- The stops past the bounds. -/
def stops2 : List Nat :=
  [1541, 1545, 1711, 1714, 1722, 1727, 1739, 1782, 1803, 1810, 1826, 1847, 1854, 1862, 1867, 1873, 1896,
    1903, 1907, 1914, 4363]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
