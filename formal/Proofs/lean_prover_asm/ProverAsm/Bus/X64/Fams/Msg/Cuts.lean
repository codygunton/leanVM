module

public import ProverAsm.Bus.X64.Fams.Cuts

/-!
# `fold_and_message_scalar`'s task: the message part's cuts

From `ms` (directive 332) the task sums the summands of its pairs `first .. stop` read from the stage,
the identity pairs' runs skipped: the same algorithm as `round_message_scalar`'s window (`Rms`), its
pairs' scalars from the stage instead of the rows' `Vec`. The cuts keep `Rms`'s ghosts where the two
agree (the accumulators 70 to 97, `accAt`; the totals 120 to 131; the run's sums 132 to 143; the
runs' iterator 100 to 104), so that `Rms`'s facts and invariants over them carry over.

- The second search (`p2`, `f2`, `e2`: 357, 365, 367), the identity pairs' first run that ends past
  `first`, as the first search (`p1`, `f1`, `e1`): ghosts 34 to 39, the runs' count 61 and buffer 62.
- The runs' loop: its head `r427` (the cursor 100, the flag 101, the position 102, the peeked run
  103), the run read `q440` (region 17, 16 bytes, ghost 104).
- The blocks' loop: its head `k459` (the pair 54, the run's end 42), the pairs' loop's head `h994`
  (the pair 54, `8 (pair - first)` 61, `2 pair + 1` 62, the pair's row in the stage 63; the
  accumulators), the pair's low `eq` factor `k1004` (region 17, 24 bytes, ghost 108, after the bounds
  checks), the pair's body `b501s` (its rows in the stage: regions 18 and 19, 96 bytes each, ghosts
  109 and 110, born) or `b501o` (its second row the identity row, region 5), the block's end `e1034`.
- The final store `f1243` and the panics `p1315` … `p1358` (their calls return past them).

The loops' words (`msgG`): the runs' end at 152 (ghost 56), `hi`'s length at 104 (57), `lo`'s at 112
(51), the block's end at 120 (52), the cursor at 208 (37), the run at 144 (38), the stage less `192 ·
first` at 176 (39), `hi`'s address at 184 (40), the low bits at 192 (41), the run's end at 200 (42),
the flag at 160 (43), the next block's start at 216 (44), the block at 224 (45), `lo`'s address at 232
(46), `-1 << loBits` at 240 (47), `-8 · first` at 168 (53), the runs' done byte at 15 (48); the totals
at 448 (12 words), the run's sums at 544 (12 words).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The message part's writes before the final store: the local area's first 712 bytes. -/
def limM : List (Nat × Nat × Nat) := [(7, 0, 712)]

/-- The message part's words: the task's, the rows' count at 128. -/
def msW : List Write := taskW ++ [⟨7, 128, 8, nRows⟩]

/-! ## The second search: the identity pairs' run of `first` -/

/-- The search's registers: RAX the runs' buffer (ghost 62), R8 their count (61), R13 `first`. -/
def s2Regs : List (Reg64 × Sym) := [(.rax, .var 62), (.r8, .var 61), (.r13, first)]

/-- The run probed: the runs' buffer plus R8's offset (ghost 38), region 17. -/
def s2Al : List (Sym × Nat × Int) := taskAl ++ [(.bin .add .W64 (.var 62) (.var 38), 17, 0)]

/-- The search's probe (directive 357): RDX the base (ghost 34), RSI the half (35), R9 the middle
(36), RCX the size (37), RDI `16 mid` (38); the run probed (region 17, 16 bytes, ghost 39). -/
def p2 : Cut2 :=
  mk 357 [(39, 16)] (s2Regs ++ [(.rdx, .var 34), (.rsi, .var 35), (.r9, .var 36), (.rcx, .var 37),
    (.rdi, .var 38)]) msW s2Al

/-- The search's last probe (directive 365): R9 the base (ghost 36), RCX `16 base` (38). -/
def f2 : Cut2 := mk 365 [(39, 16)] (s2Regs ++ [(.r9, .var 36), (.rcx, .var 38)]) msW s2Al

/-- The search done (directive 367): R9 the runs that end at or before `first` (ghost 36). -/
def e2 : Cut2 := mk 367 [] (s2Regs ++ [(.r9, .var 36)]) msW taskAl

/-! ## The loops -/

/-- The loops' words and their ghosts. -/
def msgG : List (Nat × Nat) :=
  [(152, 56), (104, 57), (112, 51), (120, 52), (208, 37), (144, 38), (176, 39), (184, 40), (192, 41),
    (200, 42), (160, 43), (216, 44), (224, 45), (232, 46), (240, 47), (168, 53)]

/-- The loops' words at the offsets `offs`. -/
def lw (offs : List Nat) : List Write :=
  (msgG.filter fun p => offs.contains p.1).map fun p => ⟨7, p.1, 8, .var p.2⟩

/-- The words the setup stores. -/
def setO : List Nat := [152, 192, 240, 232, 112, 104, 184, 176, 168]

/-- Four lanes of ghosts from `j`. -/
def lanes4 (j : Nat) : List Sym := (List.range 4).map fun q => .var (j + q)

/-- The totals (ghosts 120 to 131) in YMM2, YMM1, YMM0; the run's sums (132 to 143) in YMM4, YMM3,
YMM5. -/
def totV : List (RegMm × List Sym) := [(.mm2, lanes4 120), (.mm1, lanes4 124), (.mm0, lanes4 128)]
def runV : List (RegMm × List Sym) := [(.mm4, lanes4 132), (.mm3, lanes4 136), (.mm5, lanes4 140)]

/-- The totals' words at 448, the run's sums' at 544. -/
def totW : List Write := (List.range 12).map fun j => ⟨7, 448 + 8 * j, 8, .var (120 + j)⟩
def runW : List Write := (List.range 12).map fun j => ⟨7, 544 + 8 * j, 8, .var (132 + j)⟩

/-- The runs' done byte. -/
def doneW : Write := ⟨7, 15, 1, .var 48⟩

/-- **The runs' head** (directive 427): RAX the flag (ghost 101), RDX the peeked run (103), R9 the
cursor (100), R13 the position (102), RCX `stop`; the totals. -/
def r427 : Cut2 :=
  mk 427 [] [(.rax, .var 101), (.rdx, .var 103), (.r9, .var 100), (.r13, .var 102), (.rcx, .var 32)]
    (msW ++ lw setO) taskAl [] totV

/-- **The run read** (directive 440): the run (region 17, 16 bytes, ghost 104) at RDX; the flag at 160,
the done byte. -/
def q440 : Cut2 :=
  mk 440 [(104, 16)] [(.rdx, .ptr 17 0), (.r9, .var 100), (.r13, .var 102), (.rcx, .var 32)]
    (msW ++ lw (setO ++ [160]) ++ [doneW]) taskAl [] totV

/-- The blocks' loop's words: the setup's, the run's (the flag, the run, its end, the cursor), the
totals. -/
def runO : List Nat := setO ++ [160, 144, 200, 208]

/-- **The blocks' head** (directive 459): R13 the pair (ghost 54), RSI the run's end (42); the run's
sums. -/
def k459 : Cut2 :=
  mk 459 [] [(.r13, .var 54), (.rsi, .var 42)] (msW ++ lw runO ++ [doneW] ++ totW) taskAl [] runV

/-- The block's words: the blocks' loop's, the block (224), its end (120), the next block's start
(216), the run's sums. -/
def blkW : List Write := msW ++ lw (runO ++ [224, 216, 120]) ++ [doneW] ++ totW ++ runW

/-- The accumulators in general registers (as `Rms.accRegs`, register for register). -/
def accRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 70), (.rcx, .var 71), (.r10, .var 72), (.rdx, .var 73), (.rsi, .var 74), (.rax, .var 75),
    (.r8, .var 76), (.rdi, .var 77), (.rbp, .var 78), (.r12, .var 79)]

/-- The accumulators in vector lanes (YMM10's high lanes copies of RSI and RAX). -/
def accV : List (RegMm × List Sym) :=
  [(.mm7, [.var 90, .var 91]), (.mm12, [.var 92, .var 93]), (.mm5, [.var 94, .var 95]),
    (.mm10, [.var 96, .var 97, .var 74, .var 75])]

/-- The accumulators in the locals. -/
def accW : List Write := (List.range 6).map fun j => ⟨7, 48 + 8 * j, 8, .var (80 + j)⟩

/-- The pairs' loop's registers: R13 the pair (ghost 54), R9 `8 (pair - first)` (61), R14
`2 pair + 1` (62), R15 the pair's row in the stage (63). -/
def pairRegs : List (Reg64 × Sym) := [(.r13, .var 54), (.r9, .var 61), (.r14, .var 62), (.r15, .var 63)]

/-- **The pairs' loop's head** (directive 994): the accumulators. -/
def h994 : Cut2 := mk 994 [] (pairRegs ++ accRegs) (blkW ++ accW) taskAl [] accV

/-- The pair's index into `lo`: `pair & !(-1 << loBits)`, as the code computes it (`andn`). -/
def idxS : Sym := .bin .and .W64 (.un .not .W64 (.var 47)) (.var 54)

/-- The pair's low factor: `lo + 24 · idx`, as the code computes it. -/
def loAt : Sym :=
  .bin .add .W64 (.var 46) (.bin .mul .W64 (.bin .add .W64 idxS (.bin .mul .W64 idxS (.lit 2))) (.lit 8))

/-- The words the bounds checks spill: RDX's accumulator at 40, R10's at 312. -/
def chkW : List Write := [⟨7, 40, 8, .var 73⟩, ⟨7, 312, 8, .var 72⟩]

/-- **The pair's low factor** (directive 1004, after the bounds checks): region 17 (24 bytes, ghost 108)
at `loAt`; R11 the index. -/
def k1004 : Cut2 :=
  mk 1004 [(108, 24)] (pairRegs ++ [(.r11, idxS)] ++ accRegs.filter fun p => p.1 != .rdx && p.1 != .r10)
    (blkW ++ accW ++ chkW) (taskAl ++ [(loAt, 17, 0)]) [] accV

/-- The words the pair's body starts with: the accumulators, those of RBX, R8, RDI, RSI spilled to 280
to 304. -/
def bodyW : List Write :=
  blkW ++ accW ++ chkW ++ [⟨7, 280, 8, .var 70⟩, ⟨7, 288, 8, .var 76⟩, ⟨7, 296, 8, .var 77⟩,
    ⟨7, 304, 8, .var 74⟩]

/-- The pair's body's registers: the low factor's limbs in R8, RDI, RSI (ghosts 111 to 113), the
accumulators left. -/
def bodyRegs : List (Reg64 × Sym) :=
  pairRegs ++ [(.r8, .var 111), (.rdi, .var 112), (.rsi, .var 113), (.rax, .var 75),
    (.rcx, .var 71), (.rbp, .var 78), (.r12, .var 79)]

/-- **The pair's body, its second row in the stage** (directive 501): its rows (regions 18, 19, 96 bytes
each, ghosts 109, 110, born) at R15 and R11. -/
def b501s : Cut2 :=
  mk 501 [(108, 24), (109, 96), (110, 96)] (bodyRegs ++ [(.r11, .ptr 19 0)]) bodyW
    (taskAl ++ [(loAt, 17, 0), (.var 63, 18, 0)]) [18, 19] accV

/-- **The pair's body, its second row the identity row** (directive 501): its first row (region 18,
born) at R15, R11 the identity row. -/
def b501o : Cut2 :=
  mk 501 [(108, 24), (109, 96)] (bodyRegs ++ [(.r11, .label onesL)]) bodyW
    (taskAl ++ [(loAt, 17, 0), (.var 63, 18, 0)]) [18] accV

/-- **The block's end** (directive 1034): its accumulators, those in general registers moved to YMM14,
YMM11, YMM0. -/
def e1034 : Cut2 :=
  mk 1034 [] [] (blkW ++ accW) taskAl []
    (accV ++ [(.mm14, [.var 72, .var 70]), (.mm11, [.var 73, .var 71]), (.mm0, [.var 76, .var 77, .var 78, .var 79])])

/-- `hi[block]`: at `hi`'s address plus 24 times the block, as the code computes it. -/
def hiAt : Sym :=
  .bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2))) (.lit 8))

/-- **The block's sums reduced** (directive 1121): ghosts 150 to 161 (`Rms.redAt`) in the low lanes of
YMM0 to YMM5, the nibbles in YMM15, three times the block in RAX; `hi[block]` (region 17, ghost 105). -/
def x1121 : Cut2 :=
  mk 1121 [(105, 24)] [(.rax, .bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2)))] blkW
    (taskAl ++ [(hiAt, 17, 0)]) []
    ([RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5].zipIdx.map (fun (r, j) => (r, [.var (150 + 2 * j), .var (151 + 2 * j)])) ++
      [(.mm15, [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1, .lit ProverAsm.Field.Lanes.tab0,
        .lit ProverAsm.Field.Lanes.tab1])])

/-- The output's word: the environment's word 56 points to it (region 17, 8 bytes, ghost 106). -/
def outAl : List (Sym × Nat × Int) := taskAl ++ [(.load 2 56 8, 17, 0)]

/-- **The final store** (directive 1243): the totals; the output's word; the head's `memcpy` returns to
1275. -/
def f1243 : Cut2 :=
  mk 1243 [(106, 8)] [] msW outAl [] [(.mm0, lanes4 128), (.mm1, lanes4 124), (.mm2, lanes4 120)] (ret := 1275)

/-- The stream copy's callee-saved registers: RBX the task's rows' address in the output (ghost 70),
RBP `3072 · index` (71), R12 the stage, R13 the output (72), R14 the bytes after the head (73), R15
the head's (74). -/
def copyRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 70), (.rbp, .var 71), (.r12, .ptr 7 712), (.r13, .var 72), (.r14, .var 73), (.r15, .var 74)]

/-- **After the head's `memcpy`** (directive 1275). -/
def c1275 : Cut2 := mk 1275 [] copyRegs msW taskAl (dirtyRes := true)

/-- **The stream copy's loop** (directive 1286): RDI the offset (ghost 75), RAX the streamed bytes
(76), RCX the destination after the head (77), RDX the stage 32 bytes after it (78), RSI the
destination 32 bytes after the head (79); the destination's 64 bytes at the offset (region 17, ghost
107) and the stage's (region 18, ghost 108), both born (the stage lies below the frame, in the outer
memory). -/
def c1286 : Cut2 :=
  mk 1286 [(107, 64), (108, 64)] (copyRegs ++ [(.rdi, .var 75), (.rax, .var 76), (.rcx, .var 77), (.rdx, .var 78),
    (.rsi, .var 79)]) msW
    (taskAl ++ [(.bin .add .W64 (.var 77) (.var 75), 17, 0), (.bin .add .W64 (.var 79) (.var 75), 17, 32),
      (.bin .add .W64 (.var 78) (.var 75), 18, 32)]) [17, 18] (bs := [alignFact 17 32]) (dirtyRes := true)

/-- **The copy's rest** (directive 1296): RAX the streamed bytes (ghost 76); its `memcpy` returns to
1306. -/
def c1296 : Cut2 := mk 1296 [] (copyRegs ++ [(.rax, .var 76)]) msW taskAl (ret := 1306) (dirtyRes := true)

/-- **After the rest's `memcpy`** (directive 1306): the frame's words (region 0) past the local area, for
the pops and the return. -/
def c1306 : Cut2 :=
  mk 1306 [] (copyRegs.take 2 ++ copyRegs.drop 3) msW
    (taskAl ++ (List.range 8).map fun (j : Nat) => (Sym.ptr 7 (3784 + 8 * (j : Int)), 0, 8 * (j : Int))) (dirtyRes := true)

/-- A panic's block at `i`, its call returning to `r`. -/
def pnc (i r : Nat) (dirtyRes : Bool := false) : Cut2 := mk i [] [] [] [] (ret := r) (dirtyRes := dirtyRes)

/-- The pair's bounds checks' panics (`slice_index_fail` for the stage's rows, `panic_bounds_check` for
`lo`), the published rows' (`slice_index_fail`, after the message's store: its region dirty), `hi`'s
(`panic_bounds_check`). -/
def p1315 : Cut2 := pnc 1315 1322
def p1322 : Cut2 := pnc 1322 1330
def p1344 : Cut2 := pnc 1344 1351 true
def p1352 : Cut2 := pnc 1352 1358
def p1358 : Cut2 := pnc 1358 1363


/-! ## The loops' ghosts -/

/-- The loops' words' ghosts (`LF`), and the task's. -/
def lfG : List Nat := [22, 32, 33, 60, 56, 57, 51, 40, 41, 46, 47, 39, 53]

/-- The run's words the blocks' loop keeps: the cursor, the run, its end, the flag, the done byte. -/
def runKG : List Nat := [37, 38, 42, 43, 48]

/-- The block's words: its end, the next block's start, the block. -/
def blkKG : List Nat := [52, 44, 45]

/-- The pair's words: the pair, `8 (pair - first)`, `2 pair + 1`, its row in the stage. -/
def pairKG : List Nat := [54, 61, 62, 63]

/-- The ghosts the blocks' loop keeps but the pair's: the loops', the run's, the block's words, the
totals and the run's sums. -/
def loopG : List Nat := lfG ++ runKG ++ blkKG ++ (List.range 24).map (120 + ·)

/-- What `fstep` reads of an edge's `σ`: the ghosts 18 to 31 kept, the dirty ranges covered. -/
def fOk (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  (List.range 14).all (fun j => σ.lookup (18 + j) == none) && (A.dirty ++ limM).all (covered σ [] A B)

theorem fOk.ok {σ : List (Nat × Sym)} {A B : Cut2} (h : fOk σ A B = true) :
    (List.range 14).all (fun j => σ.lookup (18 + j) == none) = true ∧
      (A.dirty ++ limM).all (covered σ [] A B) = true := Eq.mp (Bool.and_eq_true _ _) h

end

end ProverAsm.Bus.X64.Fams
