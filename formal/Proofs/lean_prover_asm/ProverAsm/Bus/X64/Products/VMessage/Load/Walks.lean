module

public import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.WalksState
public import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public import ProverAsm.Bus.X64.Products.VMessage.Search.Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public meta import ProverAsm.Bus.X64.Products.VMessage.Search.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0
import ProverAsm.Heavy

/-!
# `vertical::message`'s task: the group's walks

From `sn` (`wN`: the group within the rows to `gi`, else to the padded copy `gp`); the group in place
(`wI`: its 48 slots' lanes loaded, `slotOff`, to the block's test `bt`); the block's test (`wT`: the
block current to `bk`, else `flush`). Each edge checked; the block current's walk is `Load.Block`'s
`wKk`.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

end

sym_walk wN := run code jt gcuts sn.i sn.S
sym_walk wI := run code jt gcuts gi.i gi.S
sym_walk wT := run code jt gcuts bt.i bt.S
sym_walk wR := run code jt gcuts fr.i fr.S

public section

theorem eNp : edgeOk2 σNp sn gp 8 wN.S0 dirtyB = true ∧ (sn.dirty ++ dirtyB).all (covered σNp [] sn gp) = true := by
  heavy_decide
theorem eNi : edgeOk2 σNi sn gi 8 wN.S0 dirtyB = true ∧ (sn.dirty ++ dirtyB).all (covered σNi [] sn gi) = true := by
  heavy_decide
theorem eI : edgeOk2 (σSlots 8 0) gi bt 8 wI.S0 dirtyB = true ∧
    (gi.dirty ++ dirtyB).all (covered (σSlots 8 0) [] gi bt) = true := by
  heavy_decide
/-- The call to `flush`: RSP at the return slot, RDI the `Message` at 1792. -/
theorem wT1_regs : wT.S1.reg .rsp = some (.ptr 6 (-8)) ∧ wT.S1.reg .rdi = some (.ptr 6 1792) := by
  heavy_decide

/-- The call to `flush` leaves the `Message`'s 496 bytes as the block's test has them. -/
theorem wT1_free : ∀ i < 496, findWrite 6 (1792 + i) wT.S1.mem = none := by
  heavy_decide

theorem eFl : callOk2 σFl [] resF bt fr 9 wT.S1 dirtyB [(6, 1792, 1792 + 480)] [] = true ∧
    (bt.dirty ++ dirtyB ++ [(6, 1792, 1792 + 480)]).all (covered σFl (exOf [] resF) bt fr) = true := by
  heavy_decide

theorem eR : edgeOk2 σR fr bk 8 wR.S0 dirtyB = true ∧ (fr.dirty ++ dirtyB).all (covered σR [] fr bk) = true := by
  heavy_decide

theorem eT : edgeOk2 σT bt bk 8 wT.S0 dirtyB = true ∧ (bt.dirty ++ dirtyB).all (covered σT [] bt bk) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
