module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the walks' states

`Op::Set { o, k }` (`execute.rs`, `put_counted(at(fp, o)?, k)` then the `Srow` push), with
`Mem::put` (`Mem::store`, `Machine::ensure`) and `Machine::bump` and `Rows::push` inlined.
Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`:

| directive | what |
|---|---|
| `3490` (`.LBB484_584`) | the entry: `a = fp + o` (`48(%rsp)` plus R9), its check against `MAX_CELLS` |
| `3653` | `a ≥ MAX_CELLS`: `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`, back at `3661` |
| `3661` | the error's `Ok` niche test; `.LBB484_1048` copies the error to the result, then `7658` |
| `6716` (`.LBB484_983`) | `a ≥ used`: `Mem::grow(ma, a)`, back at `6721`, then `3673` |
| `3673` (`.LBB484_612`) | the cell's page and the cell; written with another word: `6689`; else stored |
| `6689` (`.LBB484_980`) | `Mem::conflict(144(%rsp), ma, a, &k)`, back at `6696`, then the error exit |
| `3703` (`.LBB484_618`) | was linked: `6722`; not covered: `6734`; else `3709` |
| `6722` (`.LBB484_984`) | `Mem::spread(144(%rsp), ma, a, &k)`, back at `6728`: an error, or `3709`/`6734` |
| `6734` (`.LBB484_987`) | `Mem::grow(ma, a)`, back at `6739`, then `3709` |
| `3709` (`.LBB484_620`) | the bump: the cell's count, `counts`; the `Srow` table's row count |
| `3955` (`.LBB484_661`) | a full last chunk: `malloc(CHUNK · 16)`, back at `3960` |
| `3960` | `malloc`'s null: `handle_error`; the chunks' `Vec` full: `grow_one` (`3966`) |
| `3968` (`.LBB484_664`) | the new chunk's header |
| `3976` (`.LBB484_665`) | the last chunk's header (`cmov`), `3981` its length against its capacity |
| `3981` | a full chunk: `grow_one<Srow>` (`3984`); else the row, then the back edge `5720` |

The panics (`panic_bounds_check`, `8083`; `handle_error`, `8304`) are stops. Every walk's states
are `handlerS` (`WalkMem/Bridge.lean`): the loop's fixed regions `0`–`4`, then the extra ones.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

/-- `a`'s page, `a >> 16` in 32 bits, as the code forms it from R15. -/
def pageS : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)

/-- The page table's entry for `a` (the table's pointer at the `Mem`'s `8`). -/
def entryA : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 pageS (.lit 8))

/-- The cell `a`: the page plus `32 (a & 0xffff)`. -/
def cellA : Sym :=
  .bin .add .W64 (.load 5 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .r15)) (.lit 5))

/-- At the lookup (`3673`): region `5` the page's entry (read-only), `6` the cell. -/
def s3673 : SState := handlerS [8, 32] [5] [] [] [(entryA, 5, 0), (cellA, 6, 0)]

/-- The bump's entry: R12 `a`'s page. -/
def entryB : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.reg .r12) (.lit 8))

/-- The bump's cell: R13 `a & 0xffff`. -/
def cellB : Sym := .bin .add .W64 (.load 5 0 8) (.bin .shl .W32 (.reg .r13) (.lit 5))

/-- At the bump (`3709`): region `5` the page's entry (read-only), `6` the cell. -/
def s3709 : SState := handlerS [8, 32] [5] [] [] [(entryB, 5, 0), (cellB, 6, 0)]

/-- At `malloc`'s call (`3955`): region `5` its GOT slot. -/
def s3955 : SState :=
  handlerS [8] [5] [] [⟨5, 0, 8, .label "malloc"⟩] [] [(gotLabel "malloc", 5)]

/-- The new chunk's header: `24 n` past the chunks' pointer (`1560(%rsp)`), RBX `n` (`1568`). -/
def newHdrA : Sym :=
  .bin .add .W64 (.load 0 1568 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))

/-- At the new chunk's header (`3968`): region `5` the header. -/
def s3968 : SState := handlerS [24] [] [] [] [(newHdrA, 5, 0)]

/-- The end of the chunks' headers: R12 the chunks' pointer, R13 `3 n`. -/
def endA : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- The row: the last chunk's pointer plus `16` times its length. -/
def rowA : Sym := .bin .add .W64 (.load 5 8 8) (.bin .shl .W64 (.load 5 16 8) (.lit 4))

/-- At the row (`3981`): RBX the last chunk's header, region `5` (the end of the headers `24` past
it); region `6` the row. -/
def s3981 : SState := handlerS [24, 16] [] [(.rbx, .ptr 5 0)] [] [(endA, 5, 24), (rowA, 6, 0)]

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
