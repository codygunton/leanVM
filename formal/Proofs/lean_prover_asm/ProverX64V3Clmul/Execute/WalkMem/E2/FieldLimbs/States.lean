module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.KeccakData

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the walks' states

`RHint::FieldLimbs { value, base, len }` (`execute.rs:1201`): `assert!((1..=3).contains(len))`,
`v = m.get(at(fp, value)?)`, `base = run(fp, base, len)?`, then `m.put(base + j, limbs[j])` for
`j < len`, `Machine::put` inlined three times. Directives of `ExecuteMem.code`:

| directive | what |
|---|---|
| `893` (`.LBB484_146`) | the entry: the assert (`8066`, `panic_fmt`), the value's cell `fp + value` |
| `902` | past `MAX_CELLS`: `ExecError::new`, back at `909`, then the error exit `7658` |
| `914` (`.LBB484_151`) | `Mem::get`: below `used`, `918`, the page's lookup; else `1752` |
| `918`, `1752` | the word's three limbs (the cell's, or `Cell::UNWRITTEN`'s at `.Lanon…58`), `run`'s check |
| `1768` | the run past `MAX_CELLS`: `ExecError::new`, back at `1775`, then `7658` or `1781` |
| `1781` (`.LBB484_286`) | limb `0` at `fp + base`: `Mem::grow` (`3159`, back at `3160`) past `used` |
| `1793` (`.LBB484_288`) | its page's lookup, the state byte: `Mem::conflict` (`3142`, back at `3143`), the store, `Mem::spread` (`3167`, back at `3168`); `len = 1`: `242` |
| `1827` (`.LBB484_296`), `1836` | limb `1`, as limb `0` (`3198`; `3181`, `3206`); `len = 2`: `242` |
| `1870` (`.LBB484_305`), `1879` | limb `2` (`3237`; `3220`, `3245`), then `1911`: `len = 3`, `242` |

Every walk's state is `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then
the extra ones below.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The page table's entry of the cell in `r`: the table's pointer (`8` of the `Mem`) plus
`8 (r >> 16)`. -/
def ptA (r : Reg64) : Sym :=
  .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16))
    (.lit 8))

/-- The cell `r`'s address in its page (region `pr`): `32 (r & 0xFFFF)` past the page, `r` a
`u32` zero-extended (`movl`). -/
def cellA (pr : Nat) (r : Reg64) : Sym :=
  .bin .add .W64 (.load pr 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg r)) (.lit 5))

/-- At the entry (`893`, and `914`): region `5` the hint (R14, read-only), RBP the `Mem`. -/
def sEnt : SState := handlerS [40] [5] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] []

/-- The fixed regions alone. -/
def sNone : SState := handlerS [] [] [] []

/-- At `918`, the cell below `used`: region `5` the hint, `6` the page's entry, `7` the cell's 24
bytes, `8` `Cell::UNWRITTEN`'s (the `cmove`'s other side). -/
def s918 : SState :=
  handlerS [40, 8, 24, 24] [5, 6, 7, 8] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)] []
    [(ptA .rax, 6, 0), (cellA 6 .rax, 7, 0)] [(WalkMem.zeroWordLabel, 8)]

/-- At `1752`, the cell past `used`: region `5` the hint, `6` `Cell::UNWRITTEN`'s 24 bytes. -/
def s1752 : SState :=
  handlerS [40, 24] [5, 6] [(.r14, .ptr 5 0)] [] [] [(WalkMem.zeroWordLabel, 6)]

/-- After the second `ExecError::new` (`1775`): region `5` the hint, its address at `96`. -/
def s1775 : SState := handlerS [40] [5] [] [⟨0, 104, 8, .ptr 5 0⟩]

/-- At limb `1`'s and `2`'s start (`1827`, `1870`): RBP the `Mem`. -/
def sLimb : SState := handlerS [] [] [(.rbp, .ptr 2 0)] []

/-- At a limb's lookup: the `Mem` in `mr`, the cell in `r`; region `5` the page's entry, `6` the
cell's 32 bytes (written). -/
def sLook (mr r : Reg64) : SState :=
  handlerS [8, 32] [5] [(mr, .ptr 2 0)] [] [(ptA r, 5, 0), (cellA 5 r, 6, 0)]

/-- The lookups of limbs `0`, `1`, `2`. -/
def s1793 : SState := sLook .r13 .rbx
def s1836 : SState := sLook .rbp .rbx
def s1879 : SState := sLook .rbp .r15

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
