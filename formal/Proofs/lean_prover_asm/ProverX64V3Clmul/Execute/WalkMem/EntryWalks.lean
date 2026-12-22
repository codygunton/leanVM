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

end

set_option Elab.async false

sym_walk wEntry := run ExecuteMem.code jt [126] 0 entryS

end ProverX64V3Clmul.Execute.WalkMem
