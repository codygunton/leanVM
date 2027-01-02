module

public import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-!
# `vertical::message`'s task: the padded copy's walks

From `gp` (`wG`): the padding (the local area's 1536 bytes from 4104, each row `F192::ONE`'s two
words from the constant, region 5, and a zero word, `padS`), then `slice_index_fail` (to 2245, the
group's rows past 64: never) or `memcpy` of the rows into the padding (to `pc`). From `pc` (`wPc`):
the slots loaded from the copy (`σSlots 6 4104`) to the block's test. Each edge checked.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The padding's word `c` of a row: `F192::ONE`'s first two words from the constant, then zero. -/
def padS (c : Nat) : Sym := if c = 0 then .load 5 0 8 else if c = 1 then .load 5 8 8 else .lit 0

/-- The rows' count before the group, `min(len, 64 j)`. -/
def minS : Sym := .ite (.cmp .ult .W64 (.var 26) (.var 46)) (.var 26) (.var 46)

/-- `memcpy`'s source, the group's first row. -/
def srcS : Sym := .bin .add .W64 (.var 27) (.bin .mul .W64 (.bin .add .W64 minS (.bin .mul .W64 minS (.lit 2))) (.lit 8))

/-- The rows' bytes copied: `24 (len - min)`. -/
def lenS : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.bin .sub .W64 (.var 26) minS) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.bin .sub .W64 (.var 26) minS) (.lit 3)) (.lit 2))

end

sym_walk wG := run code jt (gcuts ++ [2245]) gp.i gp.S
sym_walk wPc := run code jt gcuts pc.i pc.S

public section

theorem pc_kinds : kindsOk pc ksB 8 = true := by decide

/-- The padding at `memcpy`'s call. -/
theorem pad_writes : ∀ i < 1536, findWrite 6 (4104 + i) wG.S1.mem = some (padS (i % 24 / 8), i % 8) := by
  heavy_decide

/-- `memcpy`'s arguments; RSP at the return slot. -/
theorem wG1_regs : wG.S1.reg .rdi = some (.ptr 6 4104) ∧ wG.S1.reg .rsi = some srcS ∧
    wG.S1.reg .rdx = some lenS ∧ wG.S1.reg .rsp = some (.ptr 6 (-8)) := by
  heavy_decide

theorem eMc : callOk2 [] [] [] gp pc 8 wG.S1 dirtyB [(6, 4104, 4104 + 1536)] [] = true ∧
    (gp.dirty ++ dirtyB ++ [(6, 4104, 4104 + 1536)]).all (covered [] (exOf [] []) gp pc) = true := by
  heavy_decide

theorem ePc : edgeOk2 (σSlots 6 4104) pc bt 8 wPc.S0 dirtyB = true ∧
    (pc.dirty ++ dirtyB).all (covered (σSlots 6 4104) [] pc bt) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
