module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the row's walks

The `Jrow` table is table `4` of the `RowSet`, at `1616(%rsp)` (its chunks' `Vec`: capacity
`1616`, pointer `1624`, length `1632`; the row count `1640`). From the chunk test (3949):

| walk | from | what |
|---|---|---|
| `w4002`, `w4007`, `w4015` | `4002` | a new chunk: `malloc(CHUNK · 24)`; null: `handle_error`; the chunks' `Vec` full: `grow_one` (back at 4015); the header `(CHUNK, R15, 0)` and the chunks' count |
| `w4023` | `4023` | the last chunk's header (RBX), R13 three times the chunks' count |
| `w4028` | `4028` | its length against its capacity (`grow_one<Drow>` when full) |
| `w4033` | `4033` | the row: the pc, `fp`, the three counts, the bytecode count; the chunk's length and the row count one more; then `c`'s low lane (`96(%rsp)`) zero: the back edge 5720, else the jump (4053) |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (s5309 rowA)

@[expose] public section

/-- The new chunk's header: `24 n` past the chunks' pointer (`1624(%rsp)`), RBX `n`. -/
def newHdrJ : Sym :=
  .bin .add .W64 (.load 0 1632 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))

/-- At the new chunk's header (`4015`): region `5` the header. -/
def s4015 : SState := handlerS [24] [] [] [] [(newHdrJ, 5, 0)]

/-- The end of the chunks' headers: R14 the chunks' pointer, R13 `3 n`. -/
def endJ : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- At the last chunk's capacity test (`4028`): RBX the last chunk's header, region `5`. -/
def s4028 : SState := handlerS [24] [] [(.rbx, .ptr 5 0)] [] [(endJ, 5, 24)]

/-- At the row (`4033`): RBX the last chunk's header, region `5`; region `6` the row. -/
def s4033 : SState := handlerS [24, 24] [] [(.rbx, .ptr 5 0)] [] [(endJ, 5, 24), (rowA, 6, 0)]

end

set_option Elab.async false

sym_walk w4002 := run code jt [] 4002 s5309
sym_walk w4007 := run code jt [4015, 8309] 4007 sNone
sym_walk w4015 := run code jt [4023] 4015 s4015
sym_walk w4023 := run code jt [4028] 4023 sNone
sym_walk w4028 := run code jt [4033] 4028 s4028
sym_walk w4033 := run code jt [5720, 4053] 4033 s4033

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
