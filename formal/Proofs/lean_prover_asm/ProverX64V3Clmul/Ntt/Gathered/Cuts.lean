module

public import ProverX64V3Clmul.Ntt.Gathered.ScrCuts

/-!
# `GatheredPass::run`'s task closure: the cuts of the passes

From directive `102` (`c102`, the scratch taken) on, over `ScrCuts`' regions (`rsG`). The frame's words the whole
body keeps (`takenWords`, `bodyWords` without `lo`'s, which the unstaged loop overwrites with the task).

Ghosts of values: `26` the table, `30` `scratch_len`, `31` `stage_len`, `32` the stage's address (the lines'), `33`
the scratch's, `34` the stream byte; `35` to `38` the drains' alignment words and line counts (`35`, `36` the
scratch's, `37`, `38` the stage's); `40` the task; `41` the block; `42` the first block, `43` the block cursor (the
block, or one past it before `run_layers`); `44` `block_rows`, `45` the window's words a row, `46` its first row, `47`
the pass's words a row, `48` a stride, `49` the first block's first row; `53` the window's words' address, `54` the
step, `55` the group's first word in the window; `60` to `69` the loops'; staged: `70` the octet, `71` the octets, `72`
the octet's bytes, `74` the task, `75` the residue, `76` the transform's words a row, `77` the next octet, `78` to `80`
the inlined `run_layers`' layers; `90` to `97` the divisions' results.

The boundary cuts (each site's loops are cut in `Gathered.Loops*`):

- unstaged: the task's head `166`, its latch `160`; replicas (`178`): the block's head `196`, its latch `189`, the
  gather's loop `245`, its exit `262`, after `run_layers` `281`; in place (`461`): the gather's loop `497`, its exit
  `511`, the block's head `528`, its latch `522`, after `run_layers` `565` (the first block, in the stage) and `610`;
- staged: the octet's head `941`, its latch `935`, the task's head `956`, its latch `951`, after `Stage::fill` `967`,
  the block's head `982`, its latch `976`, the inlined `run_layers` from `1029` to `1203`, after `run_layers` `1178`;
- the drains' heads: streamed `364`, `730`, `776`, `1319`, `1365`; plain `431`, `841`, `905`, `1427`, `1488`;
- the end `1516`.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The calls of the passes' stop entries (`panic_fmt`). -/
def bodyStops : List Nat := [1532, 1537, 1541, 1546, 1550, 1554, 1558, 1562, 1567, 1569]

/-- The heads of the loops the compiler left for a piece longer than its row (`chunks_exact` with no chunk), which
no run enters. -/
def deadLoops : List Nat := [406, 817, 881, 1402, 1466]

/-- The cuts the walks of the passes stop at. -/
def cuts : List Nat :=
  [160, 166, 178, 189, 196, 245, 262, 281, 364, 431, 461, 497, 511, 522, 528, 565, 610, 730, 776, 841, 905, 935, 941,
    951, 956, 967, 976, 982, 1029, 1178, 1203, 1319, 1365, 1427, 1488, 1516] ++ bodyStops ++ deadLoops

/-- The frame's words the body keeps from `c102` on, but `lo`'s. -/
def bodyWords : List Write :=
  [⟨0, 80, 8, .var 20⟩, ⟨0, 216, 8, .var 26⟩, ⟨0, 152, 8, .var 30⟩, ⟨0, 128, 8, .var 31⟩, ⟨0, 104, 8, .var 32⟩,
    ⟨0, 120, 8, .var 33⟩, ⟨0, 71, 1, .var 34⟩]

/-! ## The unstaged passes -/

/-- The unstaged passes' words: the task, the pass's address plus `8`, the drains' checks. -/
def unstWords : List Write :=
  bodyWords ++ [⟨0, 112, 8, .var 40⟩, ⟨0, 224, 8, .bin .add .W64 (.var 20) (.lit 8)⟩, ⟨0, 240, 8, .var 35⟩,
    ⟨0, 232, 8, .var 36⟩,
    ⟨0, 304, 8, .var 37⟩, ⟨0, 296, 8, .var 38⟩]

/-- **A task's head** (directive `166`, `.L…_19`): the task (ghost `40`); the source's tag is
below `4`. -/
def c166 : Cut2 := base 166 [(.r15, .var 20)] unstWords (bounds := [(.load 4 0 8, 4)])

/-- **A task's end** (directive `160`, `.L…_18`). -/
def c160 : Cut2 := base 160 [(.r15, .var 20)] unstWords

/-- **The replicas' arm** (directive `178`, `.L…_20`). -/
def c178 : Cut2 := base 178 [(.r15, .var 20)] unstWords

/-- **The in-place arm** (directive `461`, `.L…_56`): RAX the word holding the window's words' address, RCX the
window's words a row, R10 its first row, RDI the first block's first row. -/
def c461 : Cut2 :=
  base 461 [(.r15, .var 20), (.rax, .var 24), (.rcx, .var 45), (.r10, .var 46), (.rdi, .var 49)] unstWords

/-! ### Replicas -/

/-- The replicas' words between blocks: the first block. -/
def replWords : List Write := unstWords ++ [⟨0, 208, 8, .var 42⟩]

/-- **A block's head** (directive `196`, `.L…_23`): RCX the block (ghost `41`), the frame's cursor (`43`) one past
it. -/
def c196 : Cut2 :=
  base 196 [(.r15, .var 20), (.rcx, .var 41)] (replWords ++ [⟨0, 160, 8, .var 43⟩])

/-- A block's words: the block at `136`, `block_rows`, the window's words a row and first row. -/
def blkWords : List Write :=
  replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 72, 8, .var 44⟩, ⟨0, 88, 8, .var 45⟩, ⟨0, 96, 8, .var 46⟩]

/-- **The gather's loop** (directive `245`, `.L…_28`): R12 the words left (ghost `50`), R13 the scratch's row (`51`),
R15 the window's row (`52`), R14 the pass's words a row (`47`), RBX the stride in bytes (`48`). -/
def c245 : Cut2 :=
  base 245 [(.r12, .var 50), (.r13, .var 51), (.r15, .var 52), (.r14, .var 47), (.rbx, .var 48)]
    (blkWords ++ [⟨0, 160, 8, .var 43⟩])

/-- **The group gathered** (directive `262`, `.L…_30`): R13 the window's words' address (`53`), RBX the step (`54`). -/
def c262 : Cut2 :=
  base 262 [(.r13, .var 53), (.r15, .var 20), (.r14, .var 47), (.rbx, .var 54)]
    (blkWords ++ [⟨0, 160, 8, .var 43⟩]) 281

/-- **After the replicas' `run_layers`** (directive `281`): RSP at its stack arguments; the cursor the block. -/
def c281 : Cut2 :=
  base 281 [(.r13, .var 53), (.r15, .var 20), (.r14, .var 47), (.rbx, .var 54)]
    (blkWords ++ [⟨0, 160, 8, .var 43⟩]) (rsp := 8)

/-- **A block's end** (directive `189`, `.L…_22`): the block at `136` and at the cursor. -/
def c189 : Cut2 := base 189 [] (replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩])

/-! ### In place -/

/-- **The gather's loop** (directive `497`, `.L…_62`): R12 `memcpy`, RBP the words left (ghost `50`), R13 the stage's
row (`51`), R15 the window's row (`52`); the pass's words a row at `72`, the stride in bytes at `88`. -/
def c497 : Cut2 :=
  base 497 [(.r12, .label "memcpy"), (.rbp, .var 50), (.r13, .var 51), (.r15, .var 52)]
    (unstWords ++ [⟨0, 72, 8, .var 47⟩, ⟨0, 88, 8, .var 48⟩])

/-- **The stage gathered** (directive `511`, `.L…_63`). -/
def c511 : Cut2 := base 511 [] unstWords

/-- **A block's head** (directive `528`, `.L…_66`): R11 one past the block (ghost `43`; the block, `41`, at `136`), R12
the table. -/
def c528 : Cut2 :=
  base 528 [(.r15, .var 20), (.r12, .var 26), (.r11, .var 43)]
    (replWords ++ [⟨0, 136, 8, .var 41⟩]) 565

/-- The same cut, for the second of its two calls (each walk's calls return to one place). -/
def c528o : Cut2 := { c528 with ret := 610 }

/-- A block's words after `run_layers`: the block at `136` and `160`, the window's words' address, words a row and
first row. -/
def blkWordsI : List Write :=
  replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩, ⟨0, 72, 8, .var 53⟩, ⟨0, 88, 8, .var 45⟩,
    ⟨0, 96, 8, .var 46⟩]

/-- The registers `run_layers` keeps: RBX the step, R15 the pass's words a row, R14 the group's first word in the
window (ghost `55`), R13 `block_rows`, R12 the table. -/
def regsI : List (Reg64 × Sym) :=
  [(.rbx, .var 54), (.r15, .var 47), (.r14, .var 55), (.r13, .var 44), (.r12, .var 26)]

/-- **After the first block's `run_layers`**, in the stage (directive `565`). -/
def c565 : Cut2 := base 565 regsI blkWordsI (rsp := 8)

/-- **After another block's `run_layers`**, from the stage into the scratch (directive `610`). -/
def c610 : Cut2 := base 610 regsI blkWordsI (rsp := 8)

/-- **A block's end** (directive `522`, `.L…_65`): R12 the table. -/
def c522 : Cut2 :=
  base 522 [(.r12, .var 26)] (replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩])

/-! ## The staged pass -/

/-- The staged pass's words: `lo`, `staging`'s address, the drains' checks, the octets. -/
def stgWords : List Write :=
  bodyWords ++ [⟨0, 112, 8, .var 4⟩, ⟨0, 440, 8, .bin .add .W64 (.var 20) (.lit 32)⟩, ⟨0, 488, 8, .var 35⟩,
    ⟨0, 472, 8, .var 36⟩,
    ⟨0, 480, 8, .var 37⟩, ⟨0, 464, 8, .var 38⟩, ⟨0, 424, 8, .var 71⟩]

/-- **An octet's head** (directive `941`, `.L…_118`): RAX the octet (ghost `70`), its bytes at `288`. -/
def c941 : Cut2 :=
  base 941 [(.r15, .var 20), (.r12, .var 26), (.rax, .var 70)]
    (stgWords ++ [⟨0, 288, 8, .var 72⟩])

/-- An octet's words: the next octet, the octet, its first lane, its bytes. -/
def octWords : List Write :=
  stgWords ++ [⟨0, 288, 8, .var 72⟩,
    ⟨0, 432, 8, .var 77⟩, ⟨0, 448, 8, .var 70⟩,
    ⟨0, 296, 8, .bin .mul .W64 (.var 70) (.lit 8)⟩]

/-- **An octet's end** (directive `935`, `.L…_117`). -/
def c935 : Cut2 := base 935 [(.r15, .var 20), (.r12, .var 26)] octWords

/-- **A staged task's head** (directive `956`, `.L…_120`): RAX the task (ghost `74`). -/
def c956 : Cut2 := base 956 [(.r15, .var 20), (.r12, .var 26), (.rax, .var 74)] octWords 967

/-- A staged task's words: the task, its first residue (ghost `75`). -/
def stskWords : List Write := octWords ++ [⟨0, 456, 8, .var 74⟩, ⟨0, 136, 8, .var 75⟩]

/-- **A staged task's end** (directive `951`, `.L…_119`). -/
def c951 : Cut2 := base 951 [(.r15, .var 20), (.r12, .var 26)] stskWords

/-- **After `Stage::fill`** (directive `967`). -/
def c967 : Cut2 := base 967 [(.r15, .var 20), (.r12, .var 26)] stskWords

/-- **A staged block's head** (directive `982`, `.L…_124`): R14 one past the block (ghost `43`; the block, `41`, at
`208`), the first block at `304`. -/
def c982 : Cut2 :=
  base 982 [(.r15, .var 20), (.r12, .var 26), (.r14, .var 43)]
    (stskWords ++ [⟨0, 304, 8, .var 42⟩, ⟨0, 208, 8, .var 41⟩]) 1178

/-- A staged block's words: the block, `block_rows`, the window's first row and words a row, the group's first word in
the window (ghost `55`). -/
def sblkWords : List Write :=
  stskWords ++ [⟨0, 304, 8, .var 42⟩, ⟨0, 208, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩, ⟨0, 96, 8, .var 44⟩,
    ⟨0, 232, 8, .var 46⟩, ⟨0, 240, 8, .var 45⟩, ⟨0, 88, 8, .var 55⟩]

/-- **After a staged block's `run_layers`**, from the stage into the scratch (directive `1178`): R13 the window's
words' address, RBP the step, RBX the pass's words a row. -/
def c1178 : Cut2 :=
  base 1178 [(.r15, .var 20), (.r12, .var 26), (.r13, .var 53), (.rbp, .var 54), (.rbx, .var 47)] sblkWords
    (rsp := 8)

/-- The first staged block's words: the window's words' address, the pass's words a row, the step, the transform's
words a row (ghost `76`), the block (`run_layers`' `sub_idx`). -/
def sfstWords : List Write :=
  sblkWords ++ [⟨0, 224, 8, .var 53⟩, ⟨0, 144, 8, .var 47⟩, ⟨0, 72, 8, .var 54⟩, ⟨0, 280, 8, .var 76⟩,
    ⟨0, 496, 8, .var 43⟩]

/-- **The inlined `run_layers`' loop** (directive `1029`, `.L…_129`): RAX the layer (ghost `78`, at `192`), RBP the
first layer (`79`), R14 the last one plus one (`80`), no source at `392`. -/
def c1029 : Cut2 :=
  base 1029 [(.r15, .var 20), (.r12, .var 26), (.rax, .var 78), (.rbp, .var 79), (.r14, .var 80)]
    (sfstWords ++ [⟨0, 192, 8, .var 78⟩, ⟨0, 392, 8, .lit 0⟩])

/-- **The inlined `run_layers` done** (directive `1203`, `.L…_148`). -/
def c1203 : Cut2 := base 1203 [(.r15, .var 20), (.r12, .var 26)] sfstWords

/-- **A staged block's end** (directive `976`, `.L…_123`): the block at `208` and the cursor. -/
def c976 : Cut2 :=
  base 976 [(.r15, .var 20)] (stskWords ++ [⟨0, 304, 8, .var 42⟩, ⟨0, 208, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩])

/-! ## The drains' heads

Streamed: the lines left (`60`), a row's lines (`61`), the group's first word's address in the window (`62`), the row
(`63`), the buffer's row (`64`), the rows' stride in words (`65`). Plain: the words left (`60`), a row's words (`61`),
the window's row (`62`), the buffer's row (`64`), the rows' stride in bytes (`65`), a piece's words (`66`), the pieces'
stride in bytes (`67`), a row's words less their remainder by a piece's (`68`, a row's). -/

/-- The line counts' registers of a streamed drain of an unstaged group. -/
def strRegs : List (Reg64 × Sym) :=
  [(.rax, .var 60), (.rcx, .var 61), (.rdx, .var 62), (.rsi, .bin .shl .W64 (.var 61) (.lit 6)), (.rdi, .var 63),
    (.r8, .var 64)]

/-- **The replicas' streamed drain** (directive `364`, `.L…_45`). -/
def c364 : Cut2 :=
  base 364 (strRegs ++ [(.r14, .var 65)]) (replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩])

/-- The in-place words between a block's `run_layers` and its end. -/
def endWordsI : List Write := replWords ++ [⟨0, 136, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩]

/-- **The first block's streamed drain**, from the stage (directive `730`, `.L…_95`). -/
def c730 : Cut2 := base 730 (strRegs ++ [(.rbx, .var 65), (.r12, .var 26)]) endWordsI

/-- **Another block's streamed drain**, from the scratch (directive `776`, `.L…_100`). -/
def c776 : Cut2 := base 776 (strRegs ++ [(.rbx, .var 65), (.r12, .var 26)]) endWordsI

/-- The words of a plain drain of an unstaged group: a row's words left at a row's start, a row's bytes, its words, the
rows' stride. -/
def plWords : List Write :=
  endWordsI ++ [⟨0, 144, 8, .var 68⟩, ⟨0, 168, 8, .bin .mul .W64 (.var 61) (.lit 8)⟩, ⟨0, 176, 8, .var 61⟩,
    ⟨0, 184, 8, .var 65⟩]

/-- **The replicas' plain drain** (directive `431`, `.L…_52`). -/
def c431 : Cut2 :=
  base 431 [(.rdi, .var 60), (.r13, .var 64), (.rbx, .var 62), (.rsi, .var 61), (.r12, .var 66),
    (.r15, .bin .mul .W64 (.var 66) (.lit 8)), (.rbp, .var 67)] plWords

/-- The registers of the in-place plain drains, the window's row in `r`. -/
def plRegsI (r : Reg64) : List (Reg64 × Sym) :=
  [(.rdi, .var 60), (.r13, .var 64), (r, .var 62), (.rsi, .var 61), (.r14, .var 66),
    (.r15, .bin .mul .W64 (.var 66) (.lit 8)), (.rbp, .var 67)]

/-- **The first block's plain drain**, from the stage (directive `841`, `.L…_107`). -/
def c841 : Cut2 := base 841 (plRegsI .rax) plWords

/-- **Another block's plain drain**, from the scratch (directive `905`, `.L…_114`). -/
def c905 : Cut2 := base 905 (plRegsI .rcx) plWords

/-- The staged drains' words: a staged block's end's. -/
def endWordsS : List Write :=
  stskWords ++ [⟨0, 304, 8, .var 42⟩, ⟨0, 208, 8, .var 41⟩, ⟨0, 160, 8, .var 43⟩]

/-- The registers of the staged streamed drains. -/
def strRegsS : List (Reg64 × Sym) :=
  [(.r15, .var 20), (.rax, .var 60), (.rcx, .var 61), (.rdx, .var 62), (.rsi, .bin .shl .W64 (.var 61) (.lit 6)),
    (.r8, .var 63), (.rdi, .var 64)]

/-- **A staged block's streamed drain**, from the scratch (directive `1319`, `.L…_169`). -/
def c1319 : Cut2 := base 1319 (strRegsS ++ [(.r11, .var 65)]) endWordsS

/-- **The first staged block's streamed drain**, from the stage (directive `1365`, `.L…_175`): the rows' stride at
`72`. -/
def c1365 : Cut2 := base 1365 strRegsS (endWordsS ++ [⟨0, 72, 8, .var 65⟩])

/-- **A staged block's plain drain**, from the scratch (directive `1427`, `.L…_182`). -/
def c1427 : Cut2 :=
  base 1427 [(.r8, .var 60), (.r13, .var 64), (.rbx, .var 62), (.rdi, .var 61), (.r12, .var 66),
    (.r14, .bin .mul .W64 (.var 66) (.lit 8)), (.rbp, .var 67), (.r11, .var 65), (.r15, .var 20)]
    (endWordsS ++ [⟨0, 144, 8, .var 68⟩, ⟨0, 168, 8, .bin .mul .W64 (.var 61) (.lit 8)⟩, ⟨0, 176, 8, .var 61⟩,
      ⟨0, 184, 8, .var 65⟩])

/-- **The first staged block's plain drain**, from the stage (directive `1488`, `.L…_189`). -/
def c1488 : Cut2 :=
  base 1488 [(.r9, .var 60), (.rbx, .var 64), (.r13, .var 62), (.r8, .var 61), (.r12, .var 66),
    (.r14, .bin .mul .W64 (.var 66) (.lit 8)), (.rbp, .var 67), (.r15, .var 20)]
    (endWordsS ++ [⟨0, 184, 8, .var 68⟩, ⟨0, 168, 8, .bin .mul .W64 (.var 61) (.lit 8)⟩, ⟨0, 176, 8, .var 61⟩,
      ⟨0, 72, 8, .var 65⟩])

/-! ## The end -/

/-- **The passes done** (directive `1516`, `.L…_192`): the stream byte's test, the borrow's release, the return. -/
def c1516 : Cut2 := base 1516 [] [⟨0, 71, 1, .var 34⟩]

end

end ProverX64V3Clmul.Ntt.Gathered
