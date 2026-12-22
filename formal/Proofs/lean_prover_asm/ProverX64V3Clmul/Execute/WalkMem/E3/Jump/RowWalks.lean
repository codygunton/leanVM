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
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (lastHdr)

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
sym_walk w4007 := run code jt [4015, 8304] 4007 sNone
sym_walk w4015 := run code jt [4023] 4015 s4015
sym_walk w4023 := run code jt [4028] 4023 sNone
sym_walk w4028 := run code jt [4033] 4028 s4028
sym_walk w4033 := run code jt [4051] 4033 s4033
sym_walk wBr := run code jt [5720, 4053] 4051 sNone

/-! ## The leaves -/

/-- The last chunk's header, from R14 (`lastHdr`'s with R14 for R13). -/
@[expose] public def lastHdrJ : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .r14)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)))
    (.lit 18446744073709551592)

/-- `malloc(CHUNK · 24)` (`4002`): the return slot written; RBP kept. -/
public theorem l4002 : writesWithin w4002.S0 [(0, 0, 8)] = true ∧
    w4002.S0.reg .rsp = some (.ptr 0 0) ∧ w4002.S0.reg .rdi = some (.lit 393216) ∧
    w4002.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- `malloc`'s result (`4007`): null, on to `handle_error`'s call (S0, 8304); the chunks' `Vec`
not full, on (S1); full, `grow_one` of the chunks' `RawVecInner` at `1616(%rsp)` (S2, back at
4015). RBX the chunks' count, R15 the chunk, RBP kept. -/
public theorem l4007 :
    w4007.S0.mem = [] ∧ w4007.S0.reg .rsp = some (.ptr 0 8) ∧
    w4007.S1.mem = [] ∧ w4007.S1.reg .rsp = some (.ptr 0 8) ∧
    w4007.S1.reg .rbx = some (.load 0 1640 8) ∧ w4007.S1.reg .r15 = some (.reg .rax) ∧
    w4007.S1.reg .rbp = some (.reg .rbp) ∧
    writesWithin w4007.S2 [(0, 0, 8)] = true ∧ w4007.S2.reg .rsp = some (.ptr 0 0) ∧
    w4007.S2.reg .rdi = some (.ptr 0 1624) ∧ w4007.S2.reg .rbx = some (.load 0 1640 8) ∧
    w4007.S2.reg .r15 = some (.reg .rax) ∧ w4007.S2.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- **The new chunk's header** (`4015`): `(CHUNK, R15, 0)` at the end of the chunks' headers, the
chunks' count RBX one more (also in RBX); R14 the chunks' pointer; RBP kept. -/
public theorem l4015 :
    writesWithin w4015.S0 [(0, 1640, 1648), (5, 0, 24)] = true ∧
    w4015.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (1640 + i) w4015.S0.mem =
      some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (0 + i) w4015.S0.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 5 (8 + i) w4015.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) w4015.S0.mem = some (.lit 0, i)) ∧
    w4015.S0.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    w4015.S0.reg .r14 = some (.load 0 1632 8) ∧ w4015.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- The last chunk's header (`4023`): RBX the header when there is a chunk, R13 `3 n`; R14, RBP
kept. -/
public theorem l4023 : w4023.S0.mem = [] ∧ w4023.S0.reg .rsp = some (.ptr 0 8) ∧
    w4023.S0.reg .rbx = some (.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx))
      (.lit 0))) lastHdrJ (.reg .rbx)) ∧
    w4023.S0.reg .r13 = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    w4023.S0.reg .r14 = some (.reg .r14) ∧ w4023.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- The last chunk's length against its capacity (`4028`): not full, on to the row (R15 the
length); RBX the header, R13, R14, RBP kept. -/
public theorem l4028 : w4028.S0.mem = [] ∧ w4028.S0.reg .rsp = some (.ptr 0 8) ∧
    w4028.S0.reg .r15 = some (.load 5 16 8) ∧ w4028.S0.reg .rbx = some (.ptr 5 0) ∧
    w4028.S0.reg .r14 = some (.reg .r14) ∧ w4028.S0.reg .r13 = some (.reg .r13) ∧
    w4028.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- **The row** (`4033`): the `Jrow`'s six `u32`s (the pc, `fp`, the three counts, the bytecode
count), the chunk's length and the table's row count one more; EDI the pc; RBP kept. -/
public theorem l4033 :
    writesWithin w4033.S0 [(0, 1648, 1656), (5, 16, 24), (6, 0, 24)] = true ∧
    w4033.S0.reg .rsp = some (.ptr 0 8) ∧ w4033.S0.reg .rdi = some (.load 0 28 4) ∧
    (∀ i < 8, findWrite 0 (1648 + i) w4033.S0.mem =
      some (.bin .add .W64 (.load 0 1648 8) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) w4033.S0.mem =
      some (.bin .add .W64 (.reg .r15) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 6 i w4033.S0.mem = some (.load 0 28 4, i)) ∧
    (∀ i < 4, findWrite 6 (4 + i) w4033.S0.mem = some (.load 0 100 4, i)) ∧
    (∀ i < 4, findWrite 6 (8 + i) w4033.S0.mem = some (.un .trunc .W32 (.load 0 56 8), i)) ∧
    (∀ i < 4, findWrite 6 (12 + i) w4033.S0.mem = some (.un .trunc .W32 (.load 0 456 8), i)) ∧
    (∀ i < 4, findWrite 6 (16 + i) w4033.S0.mem = some (.un .trunc .W32 (.reg .r12), i)) ∧
    (∀ i < 4, findWrite 6 (20 + i) w4033.S0.mem = some (.un .trunc .W32 (.load 0 1272 8), i)) ∧
    w4033.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- **The branch** (`4051`): `c`'s low lane (`96(%rsp)`) zero, the back edge (`S0`, 5720); else
the jump (4053). No store; RSP `R`, RDI, RBP kept. -/
public theorem lBr : wBr.S0.mem = [] ∧ wBr.S0.reg .rsp = some (.ptr 0 8) ∧
    wBr.S0.reg .rdi = some (.reg .rdi) ∧ wBr.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
