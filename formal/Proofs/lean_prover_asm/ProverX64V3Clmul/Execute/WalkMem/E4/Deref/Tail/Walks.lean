module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the tail's walks

From the bumps (`5262`) to the back edge (`5720`), the walks of `Deref.States`' cuts, and their
leaves' facts (each checked in this module, standing rule 14):

- `w5262`, `w6757`: `used ≤ a2` (R13) calls `Mem::grow` (6756, back at 6757), then the bump of `a2`
  (`5265`).
- `w5265`, `w6763`: the bump of `a2` (its count at the cell's `24`, the `Mem`'s largest count at
  `760`), then `used ≤ a3` (R15) calls `Mem::grow` (6762) before the bump of `a3` (`5285`).
- `w5285`: the bump of `a3`; the row count's low 14 bits zero: a new chunk (`5309`); else the
  chunks' pointer (R13) and count (RBX) loaded (`5330`).
- `w5309`, `w5314`, `w5322`: `malloc(CHUNK · 24)`; null: on to `handle_error`'s call (8304, `Set`'s
  `wNull`); the chunks' `Vec` full: `grow_one` (back at 5322); the new chunk's header and the
  chunks' count.
- `w5330`, `w5335`, `w5340`: the last chunk's header, its length against its capacity, the row.

The last six walks' facts are `newChunkWalks_deref` and `rowWalks_deref`.

The same code pushes `Xor`'s, `Mul`'s and `Jump`'s rows (their tables at other slots, the row's
counts from other places): `PushCode` names one copy's directives and table, `RowWalksAt` and
`NewChunkWalksAt` state what its walks must give, `rowWalks_deref` and `newChunkWalks_deref` are
`Deref`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref

set_option Elab.async false

/-! ## The bumps -/

/-- The bump's writes: the `Mem`'s largest count, the cell's count; with a call, its return
address. -/
@[expose] public def bumpLim : List (Nat × Nat × Nat) := [(0, 0, 8), (2, 760, 764), (6, 24, 28)]

/-- **A bump's leaf**: memory written only in `bumpLim`, the cell's count `cntS` and the largest
count `maxS`. -/
public abbrev BumpLeaf (S : SState) : Prop :=
  writesWithin S bumpLim = true ∧ (∀ i < 4, findWrite 6 (24 + i) S.mem = some (E3.Set.cntS, i)) ∧
    ∀ i < 4, findWrite 2 (760 + i) S.mem = some (E3.Set.maxS, i)

/-- The check `used ≤ a`, `a` in register `r`. -/
@[expose] public def usedLe (r : Reg64) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.reg r)) (.cmp .eq .W64 (.load 2 736 8) (.reg r))

/-- The page check `a >> 16 < pages`, `a` in register `r`. -/
@[expose] public def pageLt (r : Reg64) : SBool :=
  .cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)) (.load 2 16 8)

sym_walk w5262 := run code jt [5265] 5262 s5262

/-- `used ≤ a2`: `Mem::grow(self, a2)`, the return at `R - 8`; else on, nothing written. -/
public theorem l5262 :
    writesWithin w5262.S0 [(0, 0, 8)] = true ∧ w5262.S0.reg .rsp = some (.ptr 0 0) ∧
    w5262.S0.reg .rdi = some (.ptr 2 0) ∧ w5262.S0.reg .rsi = some (.reg .r13) ∧
    w5262.S0.reg .r13 = some (.reg .r13) ∧ w5262.S0.reg .r15 = some (.reg .r15) ∧
    w5262.S1.mem = [] ∧ w5262.S1.reg .rsp = some (.ptr 0 8) ∧
    w5262.S1.reg .r13 = some (.reg .r13) ∧ w5262.S1.reg .r15 = some (.reg .r15) := by
  decide +kernel

sym_walk w6757 := run code jt [5265] 6757 sNone

/-- `Mem::grow`'s return: on to the bump. -/
public theorem l6757 : w6757.S0.mem = [] ∧ w6757.S0.reg .rsp = some (.ptr 0 8) ∧
    w6757.S0.reg .r13 = some (.reg .r13) ∧ w6757.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

sym_walk w5265 := run code jt [5285, 8083] 5265 (sCell .r13)

/-- The bump of `a2`: its page past the table (8083); or bumped, then `used ≤ a3`:
`Mem::grow(self, a3)` (S1); else on (S2). R14 `a2`'s count before. -/
public theorem l5265 :
    w5265.S0.mem = [] ∧
    BumpLeaf w5265.S1 ∧ w5265.S1.reg .rsp = some (.ptr 0 0) ∧
    w5265.S1.reg .rdi = some (.ptr 2 0) ∧ w5265.S1.reg .rsi = some (.reg .r15) ∧
    w5265.S1.reg .r13 = some (.reg .r13) ∧ w5265.S1.reg .r15 = some (.reg .r15) ∧
    w5265.S1.reg .r14 = some (.load 6 24 4) ∧
    BumpLeaf w5265.S2 ∧ w5265.S2.reg .rsp = some (.ptr 0 8) ∧
    w5265.S2.reg .rsi = some (.ptr 2 0) ∧
    w5265.S2.reg .r13 = some (.reg .r13) ∧ w5265.S2.reg .r15 = some (.reg .r15) ∧
    w5265.S2.reg .r14 = some (.load 6 24 4) := by
  decide +kernel

sym_walk w6763 := run code jt [5285] 6763 sNone

/-- `Mem::grow`'s return: on to the bump of `a3`. -/
public theorem l6763 : w6763.S0.mem = [] ∧ w6763.S0.reg .rsp = some (.ptr 0 8) ∧
    w6763.S0.reg .r13 = some (.reg .r13) ∧ w6763.S0.reg .r15 = some (.reg .r15) ∧
    w6763.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

sym_walk w5285 := run code jt [5309, 5330, 8083] 5285 (sCell .r15)

/-- The bump of `a3`: its page past the table (8083); or bumped, then the row count's low 14 bits
zero: a new chunk (S1, 5309); else the chunks' pointer and count (S2, 5330). R12 `a3`'s count. -/
public theorem l5285 :
    w5285.S0.mem = [] ∧
    BumpLeaf w5285.S1 ∧ w5285.S1.reg .rsp = some (.ptr 0 8) ∧
    w5285.S1.reg .r12 = some (.load 6 24 4) ∧ w5285.S1.reg .r14 = some (.reg .r14) ∧
    BumpLeaf w5285.S2 ∧ w5285.S2.reg .rsp = some (.ptr 0 8) ∧
    w5285.S2.reg .r12 = some (.load 6 24 4) ∧ w5285.S2.reg .r14 = some (.reg .r14) ∧
    w5285.S2.reg .r13 = some (.load 0 1600 8) ∧ w5285.S2.reg .rbx = some (.load 0 1608 8) := by
  decide +kernel

/-! ## The row -/

/-- The last chunk's header (`5330`): `24 (n - 1)` past the chunks' pointer `rP` (R13 for `Deref`),
RBX `n` chunks. -/
@[expose] public def lastHdr (rP : Reg64) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg rP)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)))
    (.lit 18446744073709551592)

sym_walk w5330 := run code jt [5335] 5330 sNone

sym_walk w5335 := run code jt [5340] 5335 (s5335 .r13 .rbp)

sym_walk w5340 := run code jt [5720] 5340 (s5340 .r13 .rbp)

/-! ## A new chunk -/

sym_walk w5309 := run code jt [5314] 5309 s5309

sym_walk w5314 := run code jt [8304, 5322] 5314 sNone

sym_walk w5322 := run code jt [5330] 5322 (s5322 1584)

/-! ## A copy of the push -/

/-- **One copy of the inlined `Rows::push`** (`Drow` rows, 24 bytes): its table `j` of the
`RowSet` (at slot `1488 + 32 j`); `malloc`'s block `iM`, its return `iR`, the new chunk's header
`iH`; the last chunk's header `i0`, its length test `i1`, the row `i2`, then `iE` (the back edge
`5720`, or `Jump`'s branch). At `i0` the chunks' pointer is in `rP` and the walk puts `3 n` in
`rN`; every walk keeps the callee-saved registers `rK` and R12. The row's counts are the frame's
word at `c0`, the frame's at `c1` (`rK` where `none`) and R12; its bytecode count the frame's at
`1264`. -/
public structure PushCode where
  j : Nat
  iM : Nat
  iR : Nat
  iH : Nat
  i0 : Nat
  i1 : Nat
  i2 : Nat
  iE : Nat
  rP : Reg64
  rN : Reg64
  rK : Reg64
  c0 : Nat
  c1 : Option Nat

/-- The row's second count, as the row's walk reads it: `rK`, or the frame's word at `c1`. -/
@[expose] public def PushCode.v1 (P : PushCode) : Sym :=
  match P.c1 with
  | none => .reg P.rK
  | some o => .load 0 (o + 8) 8

/-- The table's slot: `1488 + 32 j`. -/
@[expose] public def PushCode.t (P : PushCode) : Nat := 1488 + 32 * P.j

/-- `malloc`'s result null. -/
@[expose] public def nullC : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- The chunks' `Vec` not full: its length (`t + 16`) against its capacity (`t`). -/
@[expose] public def roomC (t : Nat) : SBool :=
  .not (.cmp .eq .W64 (.load 0 (t + 16 + 8) 8) (.load 0 (t + 8) 8))

/-- The last chunk not full: its length against its capacity. -/
@[expose] public def chunkRoomC : SBool := .not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))

/-- **The push into the last chunk's walks** (`i0`, `i1`, `i2`, to `iE`), as `Deref`'s `w5330`,
`w5335`, `w5340`: the last chunk's header in RBX (`lastHdr rP`, `rN` `3 n`); not full, R15 its
length; the row's six `u32`s (the pc, `fp`, the counts at `c0`, `v1` and R12, the bytecode count at
`1264`), the chunk's length and the row count (`t + 24`) one more, EDI the pc; `rK` and R12 kept
throughout. -/
@[expose] public def RowWalksAt (P : PushCode) : Prop :=
  (∃ S, run code jt [P.i1] P.i0 sNone = some [⟨[], S, .at P.i1⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rbx = some (.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx))
      (.lit 0))) (lastHdr P.rP) (.reg .rbx)) ∧
    S.reg P.rN = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    S.reg P.rP = some (.reg P.rP) ∧ S.reg P.rK = some (.reg P.rK) ∧
    S.reg .r12 = some (.reg .r12)) ∧
  (∃ S S' l, run code jt [P.i2] P.i1 (s5335 P.rP P.rN) = some [⟨[(chunkRoomC, true)], S, .at P.i2⟩,
      ⟨[(chunkRoomC, false)], S', .call l P.i2⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.load 5 16 8) ∧
    S.reg .rbx = some (.ptr 5 0) ∧ S.reg P.rP = some (.reg P.rP) ∧
    S.reg P.rN = some (.reg P.rN) ∧ S.reg P.rK = some (.reg P.rK) ∧
    S.reg .r12 = some (.reg .r12)) ∧
  (∃ S, run code jt [P.iE] P.i2 (s5340 P.rP P.rN) = some [⟨[], S, .at P.iE⟩] ∧
    writesWithin S [(0, P.t + 24 + 8, P.t + 24 + 16), (5, 16, 24), (6, 0, 24)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.load 0 28 4) ∧
    S.reg P.rK = some (.reg P.rK) ∧
    (∀ i < 8, findWrite 0 (P.t + 24 + 8 + i) S.mem =
      some (.bin .add .W64 (.load 0 (P.t + 24 + 8) 8) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) S.mem = some (.bin .add .W64 (.reg .r15) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 6 i S.mem = some (.load 0 28 4, i)) ∧
    (∀ i < 4, findWrite 6 (4 + i) S.mem = some (.load 0 100 4, i)) ∧
    (∀ i < 4, findWrite 6 (8 + i) S.mem = some (.un .trunc .W32 (.load 0 (P.c0 + 8) 8), i)) ∧
    (∀ i < 4, findWrite 6 (12 + i) S.mem = some (.un .trunc .W32 P.v1, i)) ∧
    (∀ i < 4, findWrite 6 (16 + i) S.mem = some (.un .trunc .W32 (.reg .r12), i)) ∧
    ∀ i < 4, findWrite 6 (20 + i) S.mem = some (.un .trunc .W32 (.load 0 1272 8), i))

/-- **The push into a new chunk's walks** (`iM`, `iR`, `iH`, to `i0`), as `Deref`'s `w5309`,
`w5314`, `w5322`: `malloc(CHUNK · 24)`; null, `handle_error`'s call (8304); the chunks' `Vec` with
room, on; full, `grow_one` of the table's `RawVecInner` (RDI `t`); then the new chunk's header
`(CHUNK, R15, 0)`, the chunks' count one more (RBX too), `rP` the chunks' pointer; `rK` and R12
kept throughout. -/
@[expose] public def NewChunkWalksAt (P : PushCode) : Prop :=
  (∃ S, run code jt [P.iR] P.iM s5309 = some [⟨[], S, .call "malloc" P.iR⟩] ∧
    writesWithin S [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.lit 393216) ∧ S.reg P.rK = some (.reg P.rK) ∧
    S.reg .r12 = some (.reg .r12)) ∧
  (∃ S0 S1 S2, run code jt [8304, P.iH] P.iR sNone = some [⟨[(nullC, true)], S0, .at 8304⟩,
      ⟨[(roomC P.t, true), (nullC, false)], S1, .at P.iH⟩,
      ⟨[(roomC P.t, false), (nullC, false)], S2,
        .call ProverAsm.Runtime.X64.GrowOneCopies.drowVecGrowOneSym P.iH⟩] ∧
    S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
    S1.mem = [] ∧ S1.reg .rsp = some (.ptr 0 8) ∧
    S1.reg .rbx = some (.load 0 (P.t + 16 + 8) 8) ∧ S1.reg .r15 = some (.reg .rax) ∧
    S1.reg P.rK = some (.reg P.rK) ∧ S1.reg .r12 = some (.reg .r12) ∧
    writesWithin S2 [(0, 0, 8)] = true ∧ S2.reg .rsp = some (.ptr 0 0) ∧
    S2.reg .rdi = some (.ptr 0 ((P.t + 8 : Nat) : Int)) ∧
    S2.reg .rbx = some (.load 0 (P.t + 16 + 8) 8) ∧ S2.reg .r15 = some (.reg .rax) ∧
    S2.reg P.rK = some (.reg P.rK) ∧ S2.reg .r12 = some (.reg .r12)) ∧
  (∃ S, run code jt [P.i0] P.iH (s5322 P.t) = some [⟨[], S, .at P.i0⟩] ∧
    writesWithin S [(0, P.t + 16 + 8, P.t + 16 + 16), (5, 0, 24)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (P.t + 16 + 8 + i) S.mem =
      some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (0 + i) S.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 5 (8 + i) S.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) S.mem = some (.lit 0, i)) ∧
    S.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    S.reg P.rP = some (.load 0 (P.t + 8 + 8) 8) ∧ S.reg P.rK = some (.reg P.rK) ∧
    S.reg .r12 = some (.reg .r12))

/-- `Deref`'s copy: the `Drow` table (`3`, `1584(%rsp)`), from `5309` and `5330` to the back edge;
R13 the chunks' pointer, RBP `3 n`, R14 (`a2`'s count) kept; the row's counts `a1`'s at
`720(%rsp)`, `a2`'s in R14, `a3`'s in R12. -/
@[expose] public def derefPush : PushCode :=
  { j := 3, iM := 5309, iR := 5314, iH := 5322, i0 := 5330, i1 := 5335, i2 := 5340, iE := 5720,
    rP := .r13, rN := .rbp, rK := .r14, c0 := 720, c1 := none }

/-- `Deref`'s push into the last chunk meets `RowWalksAt`. -/
public theorem rowWalks_deref : RowWalksAt derefPush :=
  ⟨⟨_, w5330, by decide +kernel⟩, ⟨_, _, _, w5335, by decide +kernel⟩,
    ⟨_, w5340, by decide +kernel⟩⟩

/-- `Deref`'s push into a new chunk meets `NewChunkWalksAt`. -/
public theorem newChunkWalks_deref : NewChunkWalksAt derefPush :=
  ⟨⟨_, w5309, by decide +kernel⟩, ⟨_, _, _, w5314, by decide +kernel⟩,
    ⟨_, w5322, by decide +kernel⟩⟩

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
