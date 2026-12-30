module

public import ProverX64V3Clmul.Execute.WalkMem.EndsExitWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.EndsExitWalks
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s prologue: its walk (x86-64)

`wEntry`, from the entry (directive 0) to the loop's head `.LBB484_1` (126): six pushes and
2632 bytes of frame; the run's parts taken (the streams, the bytecode counts, the profile and the
`RowSet`, copied to the frame at `1488`, their placeholders left in the `Run`), the stop's fields,
the plan's slices and the step limit `max(steps, MAX_STEPS)` into the frame's slots.

The walk's regions: the fixed ones (`Ctx.fixedRegs`, the frame `R - 8` to the return address),
then `5` the plan's words `8` to `80`, `6` the stop, `7` the program's word `16` (the ops' length);
all three read-only.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The extra regions' sizes. -/
def entrySizes : List Nat := [72, 24, 8]

/-- The read-only regions. -/
def entryRo : List Nat := [5, 6, 7]

/-- **The walk's state at the entry**: RSP the frame's `2688` (the return address), RDI, RDX, RCX,
R8 the result, the `Mem`, the `Run`, the `Vec<Lanes>`; RSI the plan (region `5` from its word `8`),
R9 the stop; the program's word `16` region `7`. -/
def entryS : SState :=
  initRo entryRo (fixedSizes ++ entrySizes)
    [(.rsp, .ptr 0 2688), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0), (.rcx, .ptr 3 0), (.r8, .ptr 4 0),
      (.rsi, .ptr 5 (-8)), (.r9, .ptr 6 0)] [] [] [(.load 5 64 8, 7, -16)]

/-- `ending_pc`: the ops' length less one, a `u32`. -/
abbrev endS : Sym := .bin .sub .W32 (.load 7 0 4) (.lit 1)

/-- The step limit `max(steps, MAX_STEPS)` (`cmovae`). -/
abbrev limS : Sym :=
  .ite (.not (.cmp .ult .W64 (.load 3 264 8) (.lit 134217729))) (.load 3 264 8) (.lit 134217728)

/-- The stop's stream's address in the streams, `streams + 40 stream`. -/
abbrev stopStreamS : Sym :=
  .bin .add .W64 (.load 3 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 6 8 4) (.bin .mul .W64 (.load 6 8 4) (.lit 4))) (.lit 8))

/-- The newest writes to bytes `o` to `o + n` of region `r` are `v`'s bytes. -/
def wrote (mem : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun j ↦ findWrite r (o + j) mem == some (v, j)

theorem wrote_spec {mem : List Write} {r o n : Nat} {v : Sym} (h : wrote mem r o n v = true) :
    ∀ j < n, findWrite r (o + j) mem = some (v, j) := fun j hj ↦ by
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa using this

end

set_option Elab.async false

sym_walk wEntry := run ExecuteMem.code jt [126] 0 entryS

public section

/-- **The leaf's registers**: RSP the frame's `8` (`R`), EDI the pc, EDX `ending_pc`, RCX the step
count, RAX the lists' count, RBP the `Mem`, R14 the `Run`; the writes in the frame's `16` to
`2688` (below the return address) and the `Run`'s first `248` bytes. -/
theorem wEntry_regs : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S0.reg .rdi = some (.load 3 272 4) ∧ wEntry.S0.reg .rdx = some endS ∧
    wEntry.S0.reg .rcx = some (.load 3 264 8) ∧ wEntry.S0.reg .rax = some (.load 5 32 8) ∧
    wEntry.S0.reg .rbp = some (.ptr 2 0) ∧ wEntry.S0.reg .r14 = some (.ptr 3 0) ∧
    writesWithin wEntry.S0 [(0, 16, 2688), (3, 0, 248)] = true := by decide +kernel

/-- **The fixed locals written** (a slot `o` at `o + 8` of region `0`): the objects' and the
plan's words, the taken parts' headers, the stop's fields, the limit, the saved registers. -/
theorem wEntry_slots :
    wrote wEntry.S0.mem 0 16 8 (.ptr 2 0) = true ∧ wrote wEntry.S0.mem 0 32 8 (.ptr 1 0) = true ∧
    wrote wEntry.S0.mem 0 48 8 (.load 5 64 8) = true ∧ wrote wEntry.S0.mem 0 452 4 endS = true ∧
    wrote wEntry.S0.mem 0 712 8 (.ptr 2 48) = true ∧ wrote wEntry.S0.mem 0 1232 8 (.ptr 2 24) = true ∧
    wrote wEntry.S0.mem 0 1368 8 (.ptr 2 72) = true ∧ wrote wEntry.S0.mem 0 992 8 (.ptr 3 0) = true ∧
    wrote wEntry.S0.mem 0 2104 8 (.ptr 3 48) = true ∧
    wrote wEntry.S0.mem 0 1000 8 (.load 5 32 8) = true ∧
    wrote wEntry.S0.mem 0 1432 8 (.ptr 4 0) = true ∧ wrote wEntry.S0.mem 0 1448 8 (.load 3 0 8) = true ∧
    wrote wEntry.S0.mem 0 1280 8 (.load 3 8 8) = true ∧ wrote wEntry.S0.mem 0 720 8 (.load 3 16 8) = true ∧
    wrote wEntry.S0.mem 0 1440 8 (.load 3 24 8) = true ∧
    wrote wEntry.S0.mem 0 1384 8 (.load 3 32 8) = true ∧
    wrote wEntry.S0.mem 0 1464 8 (.load 3 40 8) = true ∧
    wrote wEntry.S0.mem 0 1392 8 (.load 3 240 8) = true ∧
    wrote wEntry.S0.mem 0 1832 8 (.load 5 0 8) = true ∧ wrote wEntry.S0.mem 0 1824 8 (.load 5 8 8) = true ∧
    wrote wEntry.S0.mem 0 1816 8 (.load 5 24 8) = true ∧
    wrote wEntry.S0.mem 0 2128 8 (.load 5 48 8) = true ∧
    wrote wEntry.S0.mem 0 1808 8 (.load 5 56 8) = true ∧ wrote wEntry.S0.mem 0 2136 8 limS = true ∧
    wrote wEntry.S0.mem 0 2096 8 (.lit (2 ^ 60 - 1)) = true ∧
    wrote wEntry.S0.mem 0 1488 4 (.load 6 0 4) = true ∧ wrote wEntry.S0.mem 0 1364 4 (.load 6 4 4) = true ∧
    wrote wEntry.S0.mem 0 1800 8 (.load 6 8 4) = true ∧
    wrote wEntry.S0.mem 0 2120 8 (.load 6 16 8) = true ∧ wrote wEntry.S0.mem 0 2112 8 stopStreamS = true ∧
    wrote wEntry.S0.mem 0 2640 8 (.reg .rbx) = true ∧ wrote wEntry.S0.mem 0 2648 8 (.reg .r12) = true ∧
    wrote wEntry.S0.mem 0 2656 8 (.reg .r13) = true ∧ wrote wEntry.S0.mem 0 2664 8 (.reg .r14) = true ∧
    wrote wEntry.S0.mem 0 2672 8 (.reg .r15) = true ∧
    wrote wEntry.S0.mem 0 2680 8 (.reg .rbp) = true := by decide +kernel

/-- **The run's parts taken**: `fp` and `next_free` to the frame (`92`, `956`), the `RowSet` copied
to the frame's `1488`; the `Run`'s placeholders: empty streams and counts, an empty `RowSet`, the
profile `None`. -/
theorem wEntry_taken :
    wrote wEntry.S0.mem 0 100 4 (.load 3 276 4) = true ∧
    wrote wEntry.S0.mem 0 964 4 (.load 3 280 4) = true ∧
    (∀ k < 24, wrote wEntry.S0.mem 0 (1496 + 8 * k) 8 (.load 3 (48 + 8 * k) 8) = true) ∧
    wrote wEntry.S0.mem 3 0 8 (.lit 0) = true ∧ wrote wEntry.S0.mem 3 8 8 (.lit 8) = true ∧
    wrote wEntry.S0.mem 3 16 8 (.lit 0) = true ∧ wrote wEntry.S0.mem 3 24 8 (.lit 0) = true ∧
    wrote wEntry.S0.mem 3 32 8 (.lit 4) = true ∧ wrote wEntry.S0.mem 3 40 8 (.lit 0) = true ∧
    (∀ j < 6, wrote wEntry.S0.mem 3 (48 + 32 * j) 8 (.lit 0) = true ∧
      wrote wEntry.S0.mem 3 (56 + 32 * j) 8 (.lit 8) = true ∧
      wrote wEntry.S0.mem 3 (64 + 32 * j) 8 (.lit 0) = true ∧
      wrote wEntry.S0.mem 3 (72 + 32 * j) 8 (.lit 0) = true) ∧
    wrote wEntry.S0.mem 3 240 8 (.lit (2 ^ 64 - 1)) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem
