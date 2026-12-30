module

public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Model.KeccakGkr.Open.Model
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract

/-!
# `step_sums::<K>`' sums trampoline: its cuts (x86-64)

The cut proof of `for_each_chunks_mut`'s closure for `step_sums`' sums runs on these cuts, for both instances: `K = 1` in `open`
(`OpenStepSumsClosure03.code`, layout `L1`) and `K = 2` in `Witness::prove` (`OpenStepSumsClosure04.code`, layout `L2`). The two codes have the
same shape; the layout `Lay` has what differs: the frame's size, the registers of the loops, the directives' indices, and a group's table, which is
`0` for `K = 1` (the code tests it and keeps no word of it).

The frame (region `0`, ghost `17`) is the bytes below the entry's RSP, the return address and, at its start, the word a call pushes; `d` is its
growth from `K = 1`'s (`d / 2` below the group's table's word). Its locals, by their offsets in region `0` for `d = 0`: the callees' stack arguments (`8`, `16`), `committed`'s pointer and
length (`24`, `32`), the group's slots (`40`), the chunk's first step `512 t` (`48`), its first entry (`56`), the task (`64`), `pr` (`72`), `stop`
(`80`), the folds' and the groups' buffers (`88`, `96`), the groups' count (`104`), the next group (`112`), the chunk's end (`120`), `out`'s `64`
`F192`s (`128`), the six pushes (`1664` to `1704`).

Every cut has the regions the claim reads (`restRs`, read-only, their words `readWords`): `1` the environment (RDI), `2` `pr`, `3` the chunks'
view, `4` `fr`, `5` `step_sums`' closure, `6` `groups`' `Vec`, `7` `folds`' `Vec`, `8` `n`'s word; and two label regions: `9` `memset`'s GOT slot,
`10` the permutation table `.Lanon…67` (`stepOf q` at `8 q`). The cuts:

- `entry`; `c21` (a task's start: the chunk, then `memset` of `out`); `c261` (the division by zero's panic); `c69` (`memset` returned); `c15` (the
  next task);
- `c98` (a group's start: its entry, region `11`);
- `c115` (a block's start); `c127`, `c135`, `c144`, `c155` (`fold_group` for `4`, `2`, `1` and `8` slots; `c144` reads the one slot, region `11`);
  `c133`, `c142`, `c153`, `c164` (the calls' returns);
- `c170` (the block's entries of the group's table, region `11`: the `64` XORs, whose loop the walk unrolls);
- `c192` (the epilogue).

Ghosts: `18`, `19` the label regions' bases; `20`–`26` the regions' bases; `30` the buffer, `31` the chunks' width `w`, `32` `n`, `33`, `34`
`committed`'s pointer and length, `35`, `36` `groups`' buffer and length, `37`, `38` `folds`'; `50` the task, `51` the chunk's blocks, `52` its first
entry's address, `53` the groups' count, `54` the chunk's end, `55` `512 t`; `40` the group's entry, `44` its table, `45` the group, `46` its slots,
`47` their count, `48` the next group, `49` the group's `BitFold`; `56` the block, `57` its first entry's address, `58` the base of the XORs' region,
`59` the block's first step.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.Prove

@[expose] public section

/-- **What the two instances' codes differ in.** -/
structure Lay where
  /-- The tables. -/
  K : Nat
  /-- The frame's growth from `K = 1`'s, half of it below the word of the group's table. -/
  d : Nat
  /-- The registers of the permutation table, `n`'s word, the group's `BitFold`, its slots' count, the block, its first entry, the group. -/
  pT : Reg64
  nW : Reg64
  bf : Reg64
  sl : Reg64
  bk : Reg64
  en : Reg64
  gr : Reg64
  /-- The frame's word of the group's table, if the code keeps one. -/
  tabW : List Write
  /-- RAX and the first entry's register at the XORs, the base of the XORs' region and the next block's first entry from a block's. -/
  ax : Sym
  enx : Sym
  xb : Sym
  nx : Sym
  /-- The size of the XORs' region. -/
  xsz : Nat
  /-- The cuts' directives. -/
  iB : Nat
  i32 : Nat
  r32 : Nat
  i16 : Nat
  r16 : Nat
  i8 : Nat
  r8 : Nat
  i64 : Nat
  r64 : Nat
  iX : Nat
  iE : Nat
  iBad : Nat
  iP : Nat
  rP : Nat

/-- `step_sums::<1>`'s trampoline. -/
def L1 : Lay where
  K := 1
  d := 0
  pT := .r12
  nW := .rbp
  bf := .r15
  sl := .rbx
  bk := .r13
  en := .r14
  gr := .rsi
  tabW := []
  ax := .var 57
  enx := .ptr 11 0
  xb := .var 57
  nx := .bin .add .W64 (.lit 1536) (.var 57)
  xsz := 1536
  iB := 114
  i32 := 126
  r32 := 132
  i16 := 134
  r16 := 141
  i8 := 143
  r8 := 152
  i64 := 154
  r64 := 163
  iX := 166
  iE := 188
  iBad := 197
  iP := 257
  rP := 260

/-- `step_sums::<2>`'s trampoline. -/
def L2 : Lay where
  K := 2
  d := 16
  pT := .rbp
  nW := .r12
  bf := .rbx
  sl := .r13
  bk := .r14
  en := .r15
  gr := .rdi
  tabW := [⟨0, 80, 8, .var 44⟩]
  ax := .ptr 11 0
  enx := .var 57
  xb := .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .add .W64 (.var 44) (.bin .mul .W64 (.var 44) (.lit 2))) (.lit 8))
  nx := .bin .add .W64 (.lit 3072) (.var 57)
  xsz := 3048
  iB := 115
  i32 := 127
  r32 := 133
  i16 := 135
  r16 := 142
  i8 := 144
  r8 := 153
  i64 := 155
  r64 := 164
  iX := 170
  iE := 192
  iBad := 201
  iP := 261
  rP := 264

variable (L : Lay)

/-- The frame below the return address. -/
abbrev fsz : Nat := 1712 + L.d

/-- `memset`'s GOT slot. -/
def msGot : Label := gotLabel "memset"

/-- The regions past the frame: the environment (RDI), `pr`, the view, `fr`, the closure, `groups`'
and `folds`' `Vec`s, `n`'s word. -/
def restRs : List (Nat × Nat) :=
  [(5, 8), (20, 16), (21, 24), (22, 8), (23, 40), (24, 24), (25, 24), (26, 8)]

/-- The label regions: `memset`'s GOT slot (region `9`), the permutation table (`10`). -/
def labs : List (Label × Nat) := [(msGot, 8), (permLabel, 512)]

/-- Every cut's regions: the frame, `restRs`, the label regions. -/
def rsB : List (Nat × Nat) := (17, fsz L + 8) :: restRs ++ [(18, 8), (19, 512)]

/-- The read-only regions: all but the frame. -/
def roB : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Every cut's labels. -/
def labsB : List (Label × Nat) := [(msGot, 9), (permLabel, 10)]

/-- The pushed registers and the return address; `stop` (`88`) and `pr` (`80`). -/
def savedWords : List Write :=
  [⟨0, 1712 + L.d, 8, .var 16⟩, ⟨0, 1704 + L.d, 8, .var 7⟩, ⟨0, 1696 + L.d, 8, .var 15⟩, ⟨0, 1688 + L.d, 8, .var 14⟩,
    ⟨0, 1680 + L.d, 8, .var 13⟩, ⟨0, 1672 + L.d, 8, .var 12⟩, ⟨0, 1664 + L.d, 8, .var 1⟩]

/-- The environment's chain: `e → pr → (fr, view)`, `fr → f`, `f`'s words, `groups`' and `folds`'
`Vec`s, `n`. -/
def chainWords : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 4 0⟩, ⟨2, 8, 8, .ptr 3 0⟩, ⟨3, 0, 8, .var 30⟩,
    ⟨3, 8, 8, .var 31⟩, ⟨3, 16, 8, .var 32⟩, ⟨4, 0, 8, .ptr 5 0⟩, ⟨5, 0, 8, .ptr 6 0⟩,
    ⟨5, 8, 8, .ptr 7 0⟩, ⟨5, 16, 8, .var 33⟩, ⟨5, 24, 8, .var 34⟩, ⟨5, 32, 8, .ptr 8 0⟩,
    ⟨6, 8, 8, .var 35⟩, ⟨6, 16, 8, .var 36⟩, ⟨7, 8, 8, .var 37⟩, ⟨7, 16, 8, .var 38⟩,
    ⟨8, 0, 8, .var 32⟩]

/-- The permutation table's words. -/
def permWords : List Write :=
  (List.range 64).map fun q ↦ ⟨10, 8 * q, 8, .lit (ProverAsm.Model.KeccakGkr.stepOf q)⟩

/-- The label regions' words: `memset`'s address, the table. -/
def labWords : List Write := ⟨9, 0, 8, .label "memset"⟩ :: permWords

/-- The words every cut knows. -/
def readWords : List Write := chainWords ++ labWords

/-- The words from the prologue on: the saves, `stop`, `pr`. -/
def baseWords : List Write := (savedWords L) ++ [⟨0, 80 + L.d, 8, .var 3⟩, ⟨0, 72 + L.d, 8, .ptr 2 0⟩] ++ readWords

/-- The frame's dirty range: the locals and the saves. -/
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 1712 + L.d)]

/-- A cut over the base regions. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  { i, rs := (rsB L), regs, words, ret, ro := roB, labels := labsB, dirty := (dirtyF L) }

/-- **The entry**. -/
def entry : Cut2 := { Cut2.entry (fsz L) restRs labs readWords 0 roB with ro := roB }

/-- RSP the frame's bottom, `pT` the permutation table. -/
def regsB : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (L.pT, .label permLabel)]

/-- **A task's start**: RAX `pr`, RSI the task. -/
def c21 : Cut2 := mk L 21 (regsB L ++ [(.rax, .ptr 2 0), (.rsi, .var 50)]) (baseWords L)

/-- The division's registers: RDI the width, RBX `n`, RCX `fr`, R8 the view, RSI the task. -/
def divRegs : List (Reg64 × Sym) :=
  (regsB L) ++ [(.rdi, .var 31), (.rbx, .var 32), (.rcx, .ptr 4 0), (.r8, .ptr 3 0), (.rsi, .var 50)]

/-- **`divq %rdi`**: RAX `n`, RDX `0`. -/
def c34 : Cut2 := mk L 34 (divRegs L ++ [(.rax, .var 32), (.rdx, .lit 0)]) (baseWords L)

/-- **`divl %edi`** (directive `40`, `n` and the width below `2 ^ 32`): RAX `n`'s low half, RDX `0`. -/
def c40 : Cut2 := mk L 40 (divRegs L ++ [(.rax, .un .trunc .W32 (.var 32)), (.rdx, .lit 0)]) (baseWords L)

/-- **After the division** (directive `35` after `divq`; `.LBB226_6`, `41`, after `divl`): RAX the
quotient (ghost `60`), RDX the remainder (`61`). -/
def cQuot (i : Nat) (ret : Nat := 0) : Cut2 :=
  mk L i (divRegs L ++ [(.rax, .var 60), (.rdx, .var 61)]) (baseWords L) ret

def c35 : Cut2 := cQuot L 35
def c41 : Cut2 := cQuot L 41 69

/-- **The division by zero's panic**, back at `264`. -/
def c261 : Cut2 := mk L L.iP (regsB L) (baseWords L) L.rP

/-- The task's words: its chunk's first entry (`56`), the task (`64`). -/
def taskWords : List Write := (baseWords L) ++ [⟨0, 56 + L.d / 2, 8, .var 52⟩, ⟨0, 64 + L.d / 2, 8, .var 50⟩]

/-- **`memset` returned**: RBX the chunk's blocks, R14 the closure. -/
def c69 : Cut2 := mk L 69 (regsB L ++ [(.rbx, .var 51), (.r14, .ptr 5 0)]) (taskWords L)

/-- **The next task**. -/
def c15 : Cut2 := mk L 15 (regsB L) (taskWords L)

/-- The group loop's words: `committed` (`24`, `32`), `512 t` (`48`), the folds' (`96`) and groups'
(`104`) buffers, the groups' count (`112`), the chunk's end (`128`). -/
def groupWords : List Write :=
  (taskWords L) ++ [⟨0, 24 + L.d / 2, 8, .var 33⟩, ⟨0, 32 + L.d / 2, 8, .var 34⟩, ⟨0, 48 + L.d / 2, 8, .var 55⟩, ⟨0, 88 + L.d, 8, .var 37⟩,
    ⟨0, 96 + L.d, 8, .var 35⟩, ⟨0, 104 + L.d, 8, .var 53⟩, ⟨0, 120 + L.d, 8, .var 54⟩]

/-- Group `g`'s entry's address, as the code computes it: `groups + 8 · 3 g`. -/
def entryA : Sym :=
  .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 45) (.bin .mul .W64 (.var 45) (.lit 2)))
    (.lit 8))

/-- **A group's start**: the group, `n`'s word; its entry,
region `11`. -/
def c98 : Cut2 :=
  { mk L 98 (regsB L ++ [(L.gr, .var 45), (L.nW, .ptr 8 0)]) (groupWords L) with
    rs := (rsB L) ++ [(40, 24)], ro := roB ++ [11], aliases := [(entryA, 11, 0)] }

/-- The block loop's words: the group's slots, the next group, its table. -/
def blockWords : List Write :=
  groupWords L ++ [⟨0, 40 + L.d / 2, 8, .var 46⟩, ⟨0, 112 + L.d, 8, .var 48⟩] ++ L.tabW

/-- The block loop's registers: the group's `BitFold`, `n`'s word, the slots' count, the block, its first entry's address. -/
def blockRegs : List (Reg64 × Sym) :=
  (regsB L) ++ [(L.bf, .var 49), (L.nW, .ptr 8 0), (L.sl, .var 47), (L.bk, .var 56), (L.en, .var 57)]

/-- **A block's start**. -/
def c115 : Cut2 := mk L L.iB (blockRegs L) (blockWords L)

/-- A call's registers: RCX `n`, R9 the block's first step. -/
def callRegs : List (Reg64 × Sym) := (blockRegs L) ++ [(.rcx, .var 32), (.r9, .var 59)]

/-- **`fold_group::<32>`'s call**, back at `133`. -/
def c127 : Cut2 := mk L L.i32 (callRegs L ++ [(.rax, .ptr 0 (128 + L.d : Nat))]) (blockWords L) L.r32

/-- **`fold_group::<16>`'s call**, back at `142`. -/
def c135 : Cut2 := mk L L.i16 (callRegs L ++ [(.rax, .ptr 0 (128 + L.d : Nat))]) (blockWords L) L.r16

/-- **`fold_group::<8>`'s call**, back at `153`: the one slot,
region `11`. -/
def c144 : Cut2 :=
  { mk L L.i8 (callRegs L) (blockWords L) L.r8 with
    rs := (rsB L) ++ [(46, 8)], ro := roB ++ [11], aliases := [(.var 46, 11, 0)] }

/-- **`fold_group::<64>`'s call**, back at `164`. -/
def c155 : Cut2 := mk L L.i64 (callRegs L ++ [(.rax, .ptr 0 (128 + L.d : Nat))]) (blockWords L) L.r64

/-- The registers after a call: the callee-saved ones. -/
def retRegs : List (Reg64 × Sym) :=
  (regsB L) ++ [(L.bf, .var 49), (L.nW, .ptr 8 0), (L.sl, .var 47), (L.bk, .var 56), (L.en, .var 57)]

/-- **A call's return** (directives `133`, `142`, `153`; `.LBB226_22`, `164`). -/
def cRet (i : Nat) : Cut2 := mk L i (retRegs L) (blockWords L)

def c133 : Cut2 := cRet L L.r32
def c142 : Cut2 := cRet L L.r16
def c153 : Cut2 := cRet L L.r8
def c164 : Cut2 := cRet L L.r64

/-- **The block's XORs**: region `11` the block's entries of the group's
table, from its first. -/
def c170 : Cut2 :=
  { mk L L.iX (regsB L ++ [(.rax, L.ax), (L.bf, .var 49), (L.nW, .ptr 8 0), (L.sl, .var 47),
      (L.bk, .var 56), (L.en, L.enx)]) (blockWords L) with
    rs := (rsB L) ++ [(58, L.xsz)], born := [11] }

/-- **The epilogue**. -/
def c192 : Cut2 := mk L L.iE [(.rsp, .ptr 0 8)] (savedWords L ++ readWords)

/-! ## The edges' ghosts -/

/-- From the entry to the first task: the task `start` (RSI). -/
def σE : List (Nat × Sym) := [(50, .var 4)]

/-- To the next task. -/
def σNextT : List (Nat × Sym) := [(50, .bin .add .W64 (.var 50) (.lit 1))]

/-- `w · t`, as the code computes it (`imulq %rsi, %rax`). -/
def wtS : Sym := .bin .mul .W64 (.var 31) (.var 50)

/-- The chunk's first entry, `buf + 24 K · w · t` (`leaq (%rax,%rax,2)`, `shlq`). -/
def chunkS : Sym :=
  .bin .add .W64 (.var 30) (.bin .shl .W64 (.bin .add .W64 wtS (.bin .mul .W64 wtS (.lit 2))) (.lit (L.K + 2)))

/-- The chunk's blocks, `min (n - w t) w / 64` (`cmovaeq`, `shrq $6`). -/
def blocksS : Sym :=
  .bin .shr .W64 (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 32) wtS) (.var 31))) (.var 31)
    (.bin .sub .W64 (.var 32) wtS)) (.lit 6)

/-- Past the chunks (`t ≥ ⌈n / w⌉`): no block, the dangling `8`. -/
def σEmpty : List (Nat × Sym) := [(51, .lit 0), (52, .lit 8)]

/-- A chunk: its blocks and first entry. -/
def σChunk : List (Nat × Sym) := [(51, blocksS), (52, (chunkS L))]

/-- The groups' count, `min (groups.len, folds.len)` (`cmovbq`). -/
def groupsS : Sym := .ite (.cmp .ult .W64 (.var 38) (.var 36)) (.var 38) (.var 36)

/-- The chunk's end, its first entry plus `1536 K` a block. -/
def endS : Sym :=
  .bin .add .W64 (.var 52) (.bin .shl .W64 (.bin .add .W64 (.var 51) (.bin .mul .W64 (.var 51) (.lit 2)))
    (.lit (L.K + 8)))

/-- From `memset`'s return to the first group: group `0` (its entry the groups' buffer), the
groups' count, the chunk's end, `512 t`. -/
def σGroups : List (Nat × Sym) :=
  [(40, .var 35), (45, .lit 0), (53, groupsS), (54, (endS L)), (55, .bin .shl .W64 (.var 50) (.lit 9))]

/-- From a group's start to its first block: its table, slots and count from its entry (region
`11`), the next group, its `BitFold`, block `0` at the chunk's first entry. -/
def σGroup : List (Nat × Sym) :=
  [(44, .load 11 0 8), (46, .load 11 8 8), (47, .load 11 16 8), (48, .bin .add .W64 (.var 45) (.lit 1)),
    (49, .bin .add .W64 (.var 37) (.bin .mul .W64 (.var 45) (.lit 56))), (56, .lit 0), (57, .var 52)]

/-- From a block's start to `fold_group`'s call: the block's first step `512 t + 64 b`. -/
def σCall : List (Nat × Sym) :=
  [(59, .bin .add .W64 (.var 55) (.bin .shl .W64 (.var 56) (.lit 6)))]

/-- From the calls' join to the XORs: the next block, its first entry, region `11` the block's entries of the group's table. -/
def σXor : List (Nat × Sym) := [(56, .bin .add .W64 (.var 56) (.lit 1)), (57, L.nx), (58, L.xb)]

/-- From the XORs to the next group (its entry). -/
def σNextG : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.var 35) (.bin .mul .W64 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 48)
    (.lit 2))) (.lit 8))), (45, .var 48)]

/-- The writes from the entry: the pushes and the locals. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 1712 + L.d)]

/-- The writes from a cut over the base regions: the locals. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 1664 + L.d)]

/-- The writes from the XORs: the locals and region `11`. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 1664 + L.d), (11, 0, L.xsz)]

/-- The callees' writes: `out`'s `1536` bytes. -/
def climOut : List (Nat × Nat × Nat) := [(0, 128 + L.d, 1664 + L.d)]

/-- The cuts the walks stop at; `iBad` (a table not below `K`) is never reached. -/
def cuts : List Nat :=
  [15, 21, 34, 35, 40, 41, 69, 98, L.iB, L.i32, L.r32, L.i16, L.r16, L.i8, L.r8, L.i64, L.r64, L.iX, L.iE, L.iBad, L.iP]

end

end ProverX64V3Clmul.KeccakGkr.StepSums
