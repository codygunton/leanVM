module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the allocation's walks

The allocation (`.LBB484_405`, 2450; `execute.rs:1063`), R15 `ptr`, R13 `size`, RBP the `Mem`
(`FieldLimbs.sLimb`); the walks between the g-power table's calls and the pointer cell's put
(`Alloc.PutWalks`):

| directive | what |
|---|---|
| `2450` (`t2450`) | the pointer cell `fp + ptr` (R14): past `MAX_CELLS`, `2456`; else `2469` |
| `2456`, `2464` (`tOom`, `tOomR`) | `ExecError::new` (`OutOfMemory`), then the error exit; the `Ok` niche to `2469` |
| `2469` (`t2469`) | `next_free + size` (R13) past `MAX_CELLS`, `7050`; its stride not covered, `3023`; `next_free`'s (R12) not covered, `3034`; else `2484` |
| `7050`, `7060` (`tRun`, `tRunR`) | `ExecError::new` (`OutOfMemory`), then the error exit |
| `3023`, `3028` (`t3023`, `t3028`) | `GPow::extend(next_free + size)` (`3027`); `next_free`'s stride against the count: `2484` or `3034` |
| `2484` (`t2484`) | the stride's bounds check (a panic), `2487` |
| `2541` (`t2541`) | past the note: `next_free < next_free + size` and `next_free + size - 1` at or past `used`, `3050`; else `2549` |
| `3050`, `3054` (`tEns`, `tEnsR`) | `Mem::grow(next_free + size - 1)`, back to `2549` |
| `2605` (`tEnd`) | `next_free + size` to `956(%rsp)` (and `1476(%rsp)`), the hint loop (`242`) |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (sLimb sNone)

set_option Elab.async false

sym_walk t2450 := run code jt [2456, 2469] 2450 sLimb
sym_walk tOom := run code jt [] 2456 sNone
sym_walk tOomR := run code jt [7658, 2469] 2464 sNone
sym_walk t2469 := run code jt [7050, 3023, 3034, 2484] 2469 sLimb
sym_walk tRun := run code jt [] 7050 sNone
sym_walk tRunR := run code jt [7658] 7060 sNone
sym_walk t3023 := run code jt [3027] 3023 sNone
sym_walk t3028 := run code jt [2484, 3034] 3028 sNone
sym_walk t2484 := run code jt [2487] 2484 sNone
sym_walk t2541 := run code jt [2549, 3050] 2541 sNone
sym_walk tEns := run code jt [] 3050 sNone
sym_walk tEnsR := run code jt [2549] 3054 sNone
sym_walk tEnd := run code jt [242] 2605 sNone

@[expose] public section

/-- The pointer cell: `fp` (`48(%rsp)`) plus `ptr` (R15). -/
def cellS : Sym := .bin .add .W64 (.load 0 56 8) (.reg .r15)

/-- `next_free` (`956(%rsp)`, a `u32`). -/
def nfS : Sym := .load 0 964 4

/-- `next_free + size`: `next_free` plus R13's low half. -/
def endS : Sym := .bin .add .W64 nfS (.un .trunc .W32 (.reg .r13))

/-- `next_free`'s stride. -/
def nfHiS : Sym := .bin .shr .W32 nfS (.lit 6)

/-- `x` at or past `y`: `jae`'s condition. -/
def geC (w : Width) (x y : Sym) : SBool := (SBool.cmp .ult w x y).not

/-- **`t2450`'s leaves**: the cell `fp + ptr` past `MAX_CELLS` (2456) or below it (2469, R14 the
cell); nothing written, R13 and RBP kept. -/
theorem t2450_eq : run code jt [2456, 2469] 2450 sLimb =
    some [⟨[(geC .W64 cellS (.lit 268435456), true)], t2450.S0, .at 2456⟩,
      ⟨[(geC .W64 cellS (.lit 268435456), false)], t2450.S1, .at 2469⟩] := t2450

theorem t2450_leaves : t2450.S0.mem = [] ∧ t2450.S0.reg .rsp = some (.ptr 0 8) ∧
    t2450.S1.mem = [] ∧ t2450.S1.reg .rsp = some (.ptr 0 8) ∧ t2450.S1.reg .r14 = some cellS ∧
    t2450.S1.reg .r13 = some (.reg .r13) ∧ t2450.S1.reg .rbp = some (.ptr 2 0) := by
  heavy_decide

/-- **`tOom`'s leaf**: `ExecError::new` into slot `144` with `OutOfMemory` (tag `6`) at slot
`464`, the program from slot `72`. -/
theorem tOom_leaf : tOom.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    tOom.S0.reg .rdi = some (.ptr 0 152) ∧ tOom.S0.reg .rcx = some (.ptr 0 472) ∧
    tOom.S0.reg .rsi = some (.load 0 80 8) ∧ tOom.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin tOom.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true := by heavy_decide

theorem tOomR_eq : run code jt [7658, 2469] 2464 sNone =
    some [⟨[(nicheC, true)], tOomR.S0, .at 7658⟩, ⟨[(nicheC, false)], tOomR.S1, .at 2469⟩] := tOomR

/-- **`tOomR`'s error leaf**: the result's 104 bytes from slot `144`. -/
theorem tOomR_leaf : copiesAt tOomR.S0.mem 1 0 104 152 = true ∧
    writesWithin tOomR.S0 [(1, 0, 104)] = true ∧ tOomR.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

/-- **`t2469`'s leaves**: `next_free + size` (R13) past `MAX_CELLS` (7050); its stride not
covered (3023); `next_free`'s (R12) not covered (3034); else 2484. -/
theorem t2469_eq : run code jt [7050, 3023, 3034, 2484] 2469 sLimb =
    some [⟨[(geC .W64 endS (.lit 268435457), true)], t2469.S0, .at 7050⟩,
      ⟨[(geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8), true),
        (geC .W64 endS (.lit 268435457), false)], t2469.S1, .at 3023⟩,
      ⟨[(geC .W64 nfHiS (.load 2 64 8), true),
        (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8), false),
        (geC .W64 endS (.lit 268435457), false)], t2469.S2, .at 3034⟩,
      ⟨[(geC .W64 nfHiS (.load 2 64 8), false),
        (geC .W64 (.bin .shr .W64 endS (.lit 6)) (.load 2 64 8), false),
        (geC .W64 endS (.lit 268435457), false)], t2469.S2, .at 2484⟩] := t2469

theorem t2469_leaves : t2469.S0.mem = [] ∧ t2469.S0.reg .rsp = some (.ptr 0 8) ∧
    t2469.S1.mem = [] ∧ t2469.S1.reg .rsp = some (.ptr 0 8) ∧ t2469.S1.reg .r13 = some endS ∧
    t2469.S1.reg .rbx = some nfS ∧ t2469.S1.reg .r14 = some (.reg .r14) ∧
    t2469.S2.mem = [] ∧ t2469.S2.reg .rsp = some (.ptr 0 8) ∧ t2469.S2.reg .r13 = some endS ∧
    t2469.S2.reg .rbx = some nfS ∧ t2469.S2.reg .r12 = some nfHiS ∧
    t2469.S2.reg .rsi = some (.load 2 64 8) ∧ t2469.S2.reg .r14 = some (.reg .r14) := by
  heavy_decide

/-- **`tRun`'s leaf**: `ExecError::new` into slot `144` with `OutOfMemory` (tag `6`) at slot
`464`, the program from slot `40`. -/
theorem tRun_leaf : tRun.S0.reg .rdi = some (.ptr 0 152) ∧ tRun.S0.reg .rcx = some (.ptr 0 472) ∧
    tRun.S0.reg .rsi = some (.load 0 48 8) ∧ tRun.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin tRun.S0 [(0, 0, 8), (0, 472, 480)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 480)] = true ∧
    (List.range 4).all (fun t ↦ findWrite 0 (472 + t) tRun.S0.mem == some (.lit 6, t)) = true := by
  heavy_decide

theorem tRun_eq : run code jt [] 7050 sNone =
    some [⟨[], tRun.S0, .call SegWalk.execErrorNewLabel 7060⟩] := tRun

/-- **`tRunR`'s leaf**: the result's 104 bytes from slot `144`. -/
theorem tRunR_leaf : copiesAt tRunR.S0.mem 1 0 104 152 = true ∧
    writesWithin tRunR.S0 [(1, 0, 104)] = true ∧ tRunR.S0.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
