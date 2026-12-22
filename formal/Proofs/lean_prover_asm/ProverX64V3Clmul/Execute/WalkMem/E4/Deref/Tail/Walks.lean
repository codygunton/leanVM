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

/-- The last chunk's header (`5330`): `24 (n - 1)` past the chunks' pointer R13, RBX `n` chunks. -/
@[expose] public def lastHdr : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .r13)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)))
    (.lit 18446744073709551592)

sym_walk w5330 := run code jt [5335] 5330 sNone

/-- The last chunk's header: RBX (and RDI) the header when there is a chunk, RBP `3 n`. -/
public theorem l5330 : w5330.S0.mem = [] ∧ w5330.S0.reg .rsp = some (.ptr 0 8) ∧
    w5330.S0.reg .rbx = some (.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx))
      (.lit 0))) lastHdr (.reg .rbx)) ∧
    w5330.S0.reg .rbp = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    w5330.S0.reg .r13 = some (.reg .r13) ∧ w5330.S0.reg .r12 = some (.reg .r12) ∧
    w5330.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

sym_walk w5335 := run code jt [5340] 5335 s5335

/-- The last chunk's length against its capacity: not full, on to the row (R15 the length); full,
`grow_one<Drow>`. -/
public theorem l5335 : w5335.S0.mem = [] ∧ w5335.S0.reg .rsp = some (.ptr 0 8) ∧
    w5335.S0.reg .r15 = some (.load 5 16 8) ∧ w5335.S0.reg .rbx = some (.ptr 5 0) ∧
    w5335.S0.reg .r13 = some (.reg .r13) ∧ w5335.S0.reg .rbp = some (.reg .rbp) ∧
    w5335.S0.reg .r12 = some (.reg .r12) ∧ w5335.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

sym_walk w5340 := run code jt [5720] 5340 s5340

/-- **The row** (`5340`): the `Drow`'s six `u32`s (the pc, `fp`, the three counts, the bytecode
count), the chunk's length and the table's row count one more; EDI the pc. -/
public theorem l5340 :
    writesWithin w5340.S0 [(0, 1616, 1624), (5, 16, 24), (6, 0, 24)] = true ∧
    w5340.S0.reg .rsp = some (.ptr 0 8) ∧ w5340.S0.reg .rdi = some (.load 0 28 4) ∧
    (∀ i < 8, findWrite 0 (1616 + i) w5340.S0.mem =
      some (.bin .add .W64 (.load 0 1616 8) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) w5340.S0.mem =
      some (.bin .add .W64 (.reg .r15) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 6 i w5340.S0.mem = some (.load 0 28 4, i)) ∧
    (∀ i < 4, findWrite 6 (4 + i) w5340.S0.mem = some (.load 0 100 4, i)) ∧
    (∀ i < 4, findWrite 6 (8 + i) w5340.S0.mem = some (.un .trunc .W32 (.load 0 728 8), i)) ∧
    (∀ i < 4, findWrite 6 (12 + i) w5340.S0.mem = some (.un .trunc .W32 (.reg .r14), i)) ∧
    (∀ i < 4, findWrite 6 (16 + i) w5340.S0.mem = some (.un .trunc .W32 (.reg .r12), i)) ∧
    (∀ i < 4, findWrite 6 (20 + i) w5340.S0.mem = some (.un .trunc .W32 (.load 0 1272 8), i)) := by
  decide +kernel

/-! ## A new chunk -/

sym_walk w5309 := run code jt [5314] 5309 s5309

/-- `malloc(CHUNK · 24)`: the return slot written. -/
public theorem l5309 : writesWithin w5309.S0 [(0, 0, 8)] = true ∧
    w5309.S0.reg .rsp = some (.ptr 0 0) ∧ w5309.S0.reg .rdi = some (.lit 393216) := by
  decide +kernel

sym_walk w5314 := run code jt [8304, 5322] 5314 sNone

/-- `malloc`'s result: null, on to `handle_error`'s call (S0, 8304); the chunks' `Vec` not full, on
(S1); full, `grow_one` of the chunks' `RawVecInner` at `1584(%rsp)` (S2, back at 5322). RBX the
chunks' count, R15 the chunk. -/
public theorem l5314 :
    w5314.S0.mem = [] ∧ w5314.S0.reg .rsp = some (.ptr 0 8) ∧
    w5314.S1.mem = [] ∧ w5314.S1.reg .rsp = some (.ptr 0 8) ∧
    w5314.S1.reg .rbx = some (.load 0 1608 8) ∧ w5314.S1.reg .r15 = some (.reg .rax) ∧
    writesWithin w5314.S2 [(0, 0, 8)] = true ∧ w5314.S2.reg .rsp = some (.ptr 0 0) ∧
    w5314.S2.reg .rdi = some (.ptr 0 1592) ∧ w5314.S2.reg .rbx = some (.load 0 1608 8) ∧
    w5314.S2.reg .r15 = some (.reg .rax) := by
  decide +kernel

sym_walk w5322 := run code jt [5330] 5322 s5322

/-- **The new chunk's header** (`5322`): `(CHUNK, R15, 0)` at the end of the chunks' headers, the
chunks' count RBX one more (also in RBX); R13 the chunks' pointer. -/
public theorem l5322 :
    writesWithin w5322.S0 [(0, 1608, 1616), (5, 0, 24)] = true ∧
    w5322.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (1608 + i) w5322.S0.mem =
      some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (0 + i) w5322.S0.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 5 (8 + i) w5322.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) w5322.S0.mem = some (.lit 0, i)) ∧
    w5322.S0.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    w5322.S0.reg .r13 = some (.load 0 1600 8) := by
  decide +kernel


end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
