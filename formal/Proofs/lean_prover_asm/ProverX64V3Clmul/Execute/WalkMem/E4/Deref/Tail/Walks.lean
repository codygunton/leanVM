module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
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
- `w5309`, `w5314`, `w5322`: `malloc(CHUNK · 24)`; null: `handle_error` (8304); the chunks' `Vec`
  full: `grow_one` (5321); the new chunk's header and the chunks' count.
- `w5330`, `w5335`, `w5340`: the last chunk's header, its length against its capacity, the row.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref

set_option Elab.async false

/-! ## The bumps -/

/-- A cell's count advanced, as the bump computes it from the cell (region `6`). -/
@[expose] public def cntV : Sym := .un .trunc .W32 (.bin .add .W64 (.load 6 24 4) (.lit 1))

/-- The `Mem`'s largest count raised to `cntV` (`cmova`). -/
@[expose] public def maxV : Sym :=
  .ite (SBool.and (SBool.not (.cmp .ult .W32 cntV (.load 2 760 4)))
    (SBool.not (.cmp .eq .W32 cntV (.load 2 760 4)))) cntV (.load 2 760 4)

/-- The bump's stores: the largest count, the cell's count. -/
@[expose] public def bumpMem : List Write := [⟨2, 760, 4, .un .trunc .W32 maxV⟩, ⟨6, 24, 4, cntV⟩]

/-- The bump's writes: the cell's count and the `Mem`'s largest count. -/
@[expose] public def bumpLim : List (Nat × Nat × Nat) := [(2, 760, 764), (6, 24, 28)]

/-- The check `used ≤ a`, `a` in register `r`. -/
@[expose] public def usedLe (r : Reg64) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (.reg r)) (.cmp .eq .W64 (.load 2 736 8) (.reg r))

/-- The page check `a >> 16 < pages`, `a` in register `r`. -/
@[expose] public def pageLt (r : Reg64) : SBool :=
  .cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)) (.load 2 16 8)

sym_walk w5262 := run code jt [5265] 5262 s5262

/-- `used ≤ a2`: `Mem::grow(self, a2)`, the return at `R - 8`; else on, nothing written. -/
public theorem l5262 :
    w5262.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ w5262.S0.reg .rsp = some (.ptr 0 0) ∧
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
    w5265.S1.mem = ⟨0, 0, 8, .retAddr⟩ :: bumpMem ∧ w5265.S1.reg .rsp = some (.ptr 0 0) ∧
    w5265.S1.reg .rdi = some (.ptr 2 0) ∧ w5265.S1.reg .rsi = some (.reg .r15) ∧
    w5265.S1.reg .r13 = some (.reg .r13) ∧ w5265.S1.reg .r15 = some (.reg .r15) ∧
    w5265.S1.reg .r14 = some (.load 6 24 4) ∧
    w5265.S2.mem = bumpMem ∧ w5265.S2.reg .rsp = some (.ptr 0 8) ∧
    w5265.S2.reg .rsi = some (.ptr 2 0) ∧
    w5265.S2.reg .r13 = some (.reg .r13) ∧ w5265.S2.reg .r15 = some (.reg .r15) ∧
    w5265.S2.reg .r14 = some (.load 6 24 4) ∧
    writesWithin w5265.S1 ((0, 0, 8) :: bumpLim) = true ∧
    writesWithin w5265.S2 bumpLim = true := by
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
    w5285.S1.mem = bumpMem ∧ w5285.S1.reg .rsp = some (.ptr 0 8) ∧
    w5285.S1.reg .r12 = some (.load 6 24 4) ∧ w5285.S1.reg .r14 = some (.reg .r14) ∧
    w5285.S2.mem = bumpMem ∧ w5285.S2.reg .rsp = some (.ptr 0 8) ∧
    w5285.S2.reg .r12 = some (.load 6 24 4) ∧ w5285.S2.reg .r14 = some (.reg .r14) ∧
    w5285.S2.reg .r13 = some (.load 0 1600 8) ∧ w5285.S2.reg .rbx = some (.load 0 1608 8) ∧
    writesWithin w5285.S1 bumpLim = true ∧ writesWithin w5285.S2 bumpLim = true := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
