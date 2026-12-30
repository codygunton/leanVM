module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Types
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.Ends.Basic
public import ProverX64V3Clmul.Execute.Ends.Drop
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.Ends.Drop

/-!
# `segments::run`'s epilogue (x86-64): its walk

From 4843 (`.LBB485_786`): RSP back over the locals, the six pushed registers popped, `ret`. Nothing
is written; the registers and the return address are the frame's words from `R + 2392` up.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.Ends (LSpec meets)
open ProverX64V3Clmul.Execute.SegmentsRun
@[expose] public section
/-- The registers at the return: the pushed ones, RSP past the return address. -/
def epiRegs : List (Reg64 × Sym) :=
  [(.rbx, .load 0 2400 8), (.r12, .load 0 2408 8), (.r13, .load 0 2416 8), (.r14, .load 0 2424 8),
    (.r15, .load 0 2432 8), (.rbp, .load 0 2440 8), (.rsp, .ptr 0 2456)]
/-- The epilogue's shape: nothing written, `ret` to the word at `R + 2440`. -/
def epiSp : List LSpec := [⟨[], .ret (.load 0 2448 8), [], epiRegs⟩]
end
set_option Elab.async false
sym_walk wEpi := run code jumpTargets [] 4843 (Ends.exitS 2456)
/-- **The epilogue's walk.** -/
public theorem epi_meets : ∃ lv, run code jumpTargets [] 4843 (Ends.exitS 2456) = some lv ∧
    meets lv epiSp = true := ⟨_, wEpi, by decide +kernel⟩
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
