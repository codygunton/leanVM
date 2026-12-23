module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-!
# `vertical::message`'s task: the walks into the loop

`wEn`, the entry to `f` (the frame pushed, RSP realigned); `wFt`, `f` to the loop's body `lc` (the
accumulators and the message zeroed, the loop's words stored) or to the exit (no group); `wHd`, the
loop's head to `lc` (the next group) or to the exit (the last). Each edge checked.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

sym_walk wEn := run code jt [f.i] entryT.i entryT.S

sym_walk wFt := run code jt [lc.i, 2220] f.i f.S

sym_walk wHd := run code jt [lc.i, 2220] head.i head.S

public section

theorem edgeE : edgeOk2 σF entryT f 6 wEn.S0 [(0, 0, 48)] = true := by heavy_decide

theorem edgeF : edgeOk2 (σAt wFt.S1 lc 23) f lc 8 wFt.S1 dirtyB = true := by heavy_decide

theorem edgeH : edgeOk2 (σAt wHd.S0 lc 23) head lc 8 wHd.S0 dirtyB = true := by heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
