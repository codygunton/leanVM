module

public import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import ProverX64V3Clmul.Ntt.GatheredRun.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the walks of its two streamed copies

A task writes a group's rows to the window. If the window's lines are aligned, it moves each line of 64 bytes with two
`vmovntdq`. The code has this copy twice: for the first block, whose group is in the stage (`A`: 1319 to 1347), and for
the other blocks, whose group is in the scratch (`B`: 1365 to 1391). Each copy is two loops:

- `wAo`, `wBo`: the head of the loop over rows (1319, 1365), to the head of the loop over lines;
- `wAi`, `wBi`: one line (1328, 1373). Region `0` is the line in the window, region `1` the line of the group, region
  `2` the pass (193 bytes, read-only). `alignFact 0 32` states the alignment that `vmovntdq` asks;
- `wAe`, `wBe`: the end of a row (1342, 1387), to the next row or to the end of the block (976).

`A` has the row's stride in R11, and saves it in R12. `B` has it in the frame, at 24.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- The jumps of the two copies, each with its target. -/
def jtS : List (Nat × Nat) := [(1341, 1328), (1346, 1319), (1347, 976), (1386, 1373), (1390, 1365), (1391, 976)]

/-- The cuts: the heads of the four loops, the ends of the two over lines, the end of a block. -/
def cutsS : List Nat := [976, 1319, 1328, 1342, 1365, 1373, 1387]

/-- The address of a line in the window: the row's address, and the line's number by the stride. -/
def lineS : Sym := .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.bin .mul .W64 (.reg .r11) (.load 2 184 8)) (.lit 8))

/-- The state at a line. -/
def sLine : SState := initRo [1, 2] [64, 64, 193] [(.r9, .ptr 1 0), (.r15, .ptr 2 0)] [] [alignFact 0 32]
  [(lineS, 0, 0), (.bin .add .W64 (.lit 32) lineS, 0, 32)]

/-- The state at a row of `B`: the frame is region `0`. -/
def sRowB : SState := initRo [0] [520] [(.rsp, .ptr 0 8)]

sym_walk wAo := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1319 (initRo [] [])

sym_walk wAi := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1328 sLine

sym_walk wAe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1342 (initRo [] [])

sym_walk wBo := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1365 sRowB

sym_walk wBi := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1373 sLine

sym_walk wBe := run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1387 (initRo [] [])

/-- A line is not the row's last. -/
def cLine : SBool := .not (.cmp .eq .W64 (.ptr 1 64) (.reg .rdi))

/-- The words left after a row. -/
def leftS : Sym := .bin .sub .W64 (.reg .rax) (.reg .rcx)

/-- A row is not the last. -/
def cRow : SBool := .or (.cmp .ult .W64 (.reg .rcx) leftS) (.cmp .eq .W64 (.reg .rcx) leftS)

/-- `S` keeps each register that is not in `l`. -/
def keepsRegs (l : List Reg64) (S : SState) : Bool :=
  allRegs.all fun r => l.contains r || decide (S.reg r = some (.reg r))

/-- **A leaf of a line**: the 64 bytes moved, the next line's address and number, the other registers kept. -/
def lineOk (S : SState) : Bool :=
  decide (S.reg .r9 = some (.ptr 1 64)) && decide (S.reg .r11 = some (.bin .add .W64 (.reg .r11) (.lit 1))) &&
    decide (S.reg .r15 = some (.ptr 2 0)) && keepsRegs [.rbx, .r9, .r11, .r14, .r15] S &&
    ProverX64V3Clmul.Trace.writesIn [0] S &&
    (List.range 64).all fun i => decide (findWrite 0 i S.mem = some (.load 1 (8 * (i / 8)) 8, i % 8))

/-- **A leaf of a row's head**, `r` the row's stride: the first line of the row. -/
def rowOk (r : Sym) (S : SState) : Bool :=
  decide (S.reg .r9 = some (.reg .rdi)) && decide (S.reg .rdi = some (.bin .add .W64 (.reg .rsi) (.reg .rdi))) &&
    decide (S.reg .r10 =
      some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .mul .W64 (.reg .r8) r) (.lit 8)))) &&
    decide (S.reg .r11 = some (.lit 0)) && ProverX64V3Clmul.Trace.writesIn [] S

/-- **A leaf of a row's end**: the words left, the row's number. -/
def endOk (S : SState) : Bool :=
  decide (S.reg .rax = some leftS) && decide (S.reg .r8 = some (.bin .add .W64 (.reg .r8) (.lit 1))) &&
    ProverX64V3Clmul.Trace.writesIn [] S

end

public section

theorem wAi_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1328 sLine =
    some [⟨[(cLine, true)], wAi.S0, .at 1328⟩, ⟨[(cLine, false)], wAi.S0, .at 1342⟩] := wAi

theorem wBi_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1373 sLine =
    some [⟨[(cLine, true)], wBi.S0, .at 1373⟩, ⟨[(cLine, false)], wBi.S0, .at 1387⟩] := wBi

theorem wAe_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1342 (initRo [] []) =
    some [⟨[(cRow, true)], wAe.S0, .at 1319⟩, ⟨[(cRow, false)], wAe.S0, .at 976⟩] := wAe

theorem wBe_run : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS 1387 (initRo [] []) =
    some [⟨[(cRow, true)], wBe.S0, .at 1365⟩, ⟨[(cRow, false)], wBe.S0, .at 976⟩] := wBe

theorem wAi_ok : lineOk wAi.S0 = true := by
  decide +kernel

theorem wBi_ok : lineOk wBi.S0 = true := by
  decide +kernel

theorem wAo_ok : rowOk (.reg .r11) wAo.S0 = true ∧ wAo.S0.reg .r12 = some (.reg .r11) ∧
    keepsRegs [.r9, .rdi, .r10, .r11, .r12] wAo.S0 = true := by
  decide +kernel

theorem wBo_ok : rowOk (.load 0 24 8) wBo.S0 = true ∧ wBo.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsRegs [.r9, .rdi, .r10, .r11, .rsp] wBo.S0 = true := by
  decide +kernel

theorem wAe_ok : endOk wAe.S0 = true ∧ wAe.S0.reg .r11 = some (.reg .r12) ∧
    keepsRegs [.rax, .r8, .r11] wAe.S0 = true := by
  decide +kernel

theorem wBe_ok : endOk wBe.S0 = true ∧ keepsRegs [.rax, .r8] wBe.S0 = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.GatheredRun
