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
`1616`, pointer `1624`, length `1632`; the row count `1640`). Its push is `Deref`'s code
(`PushCode`), `jumpPush`: R14 the chunks' pointer, R13 `3 n`, RBP (`d`'s low lane) kept, to the
branch 4051 in place of the back edge. From the chunk test (3949):

| walk | from | what |
|---|---|---|
| `jpM`, `jpR`, `jpH` | `4002` | a new chunk: `malloc(CHUNK · 24)`; null: `handle_error`; the chunks' `Vec` full: `grow_one` (back at 4015); the header `(CHUNK, R15, 0)` and the chunks' count |
| `jp0`, `jp1`, `jp2` | `4023` | the last chunk's header, its length against its capacity, the row (the pc, `fp`, the three counts, the bytecode count; the chunk's length and the row count one more) |
| `wBr` | `4051` | `c`'s low lane (`96(%rsp)`) zero: the back edge 5720, else the jump (4053) |

`rowWalks_jump` and `newChunkWalks_jump` state the push's walks as `RowWalksAt` and
`NewChunkWalksAt` take them.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (s5309 s5322 s5335 s5340)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (PushCode RowWalksAt NewChunkWalksAt)

/-- `Jump`'s copy of the push: the `Jrow` table (`4`, `1616(%rsp)`), from `4002` and `4023` to the
branch `4051`; R14 the chunks' pointer, R13 `3 n`, RBP kept. -/
@[expose] public def jumpPush : PushCode :=
  { j := 4, iM := 4002, iR := 4007, iH := 4015, i0 := 4023, i1 := 4028, i2 := 4033, iE := 4051,
    rP := .r14, rN := .r13, rK := .rbp }

set_option Elab.async false

sym_walk jpM := run code jt [4007] 4002 s5309
sym_walk jpR := run code jt [8304, 4015] 4007 E4.Deref.sNone
sym_walk jpH := run code jt [4023] 4015 (s5322 1616)
sym_walk jp0 := run code jt [4028] 4023 E4.Deref.sNone
sym_walk jp1 := run code jt [4033] 4028 (s5335 .r14 .r13)
sym_walk jp2 := run code jt [4051] 4033 (s5340 .r14 .r13)

sym_walk wBr := run code jt [5720, 4053] 4051 sNone

/-! ## The leaves -/

/-- `Jump`'s push into the last chunk of its table. -/
public theorem rowWalks_jump : RowWalksAt jumpPush :=
  ⟨⟨_, jp0, by decide +kernel⟩, ⟨_, _, _, jp1, by decide +kernel⟩,
    ⟨_, jp2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ⟨.load 0 56 8, by decide +kernel⟩
        · exact ⟨.load 0 456 8, by decide +kernel⟩
        · exact ⟨.reg .r12, by decide +kernel⟩
        · exact ⟨.load 0 1272 8, by decide +kernel⟩⟩⟩

/-- `Jump`'s push into a new chunk of its table. -/
public theorem newChunkWalks_jump : NewChunkWalksAt jumpPush :=
  ⟨⟨_, jpM, by decide +kernel⟩, ⟨_, _, _, jpR, by decide +kernel⟩, ⟨_, jpH, by decide +kernel⟩⟩

/-- **The branch** (`4051`): `c`'s low lane (`96(%rsp)`) zero, the back edge (`S0`, 5720); else
the jump (4053). No store; RSP `R`, RDI, RBP kept. -/
public theorem lBr : wBr.S0.mem = [] ∧ wBr.S0.reg .rsp = some (.ptr 0 8) ∧
    wBr.S0.reg .rdi = some (.reg .rdi) ∧ wBr.S0.reg .rbp = some (.reg .rbp) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
