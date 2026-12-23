module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Next
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.Next
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-!
# `vertical::message`'s task: the exit's walks

From `ex` (`wX`): `memcpy` of the `Message`'s 512 bytes from 1792 to 2304, to `xm`. From `xm`
(`wXm`): `flush` of the copy, to `xf`, the copy's totals loaded (`resX`). From `xf` (`wXf`): the
totals stored to the result at the entry's RDI (the local word 712), the frame popped, the return.
Each edge checked.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- After the exit's `memcpy` (directive 2227): the head's words, R14 the copy at 2304; its call
`flush`'s returning to 2229. -/
def xm : Cut2 :=
  { head with i := 2227, ret := 2229, regs := [(.rsp, .ptr 6 0), (.rbp, .ptr 0 40), (.r14, .ptr 6 2304)] }

/-- `flush`'s results at the exit: the copy's totals, its words from 2688 (ghosts 360 to 371). -/
def resX : List (Nat × Nat × Nat) := (List.range 12).map fun i => (6, 2688 + 8 * i, 360 + i)

/-- The copy's totals' words. -/
def totW : List Write := (List.range 12).map fun i => ⟨6, 2688 + 8 * i, 8, .var (360 + i)⟩

/-- After the exit's `flush` (directive 2229): the frame, the label regions, the loop's words, the
copy's totals. -/
def xf : Cut2 :=
  { head with i := 2229, regs := [(.rsp, .ptr 6 0), (.rbp, .ptr 0 40)], words := pushW ++ labW ++ localW ++ totW }

end

sym_walk wX := run code jt [] ex.i ex.S
sym_walk wXm := run code jt [] xm.i xm.S
sym_walk wXf := run code jt [] xf.i xf.S

public section

theorem xm_kinds : kindsOk xm ksB 8 = true := by decide
theorem xf_kinds : kindsOk xf ksB 8 = true := by decide

/-- `memcpy`'s arguments at the exit: the copy at 2304, the `Message` at 1792, 512 bytes; RSP at the
return slot. -/
theorem wX_regs : wX.S0.reg .rdi = some (.ptr 6 2304) ∧ wX.S0.reg .rsi = some (.ptr 6 1792) ∧
    wX.S0.reg .rdx = some (.lit 512) ∧ wX.S0.reg .rsp = some (.ptr 6 (-8)) := by
  decide +kernel

/-- The exit's walk to `memcpy` leaves the `Message` as `ex` has it. -/
theorem wX_free : ∀ i < 496, findWrite 6 (1792 + i) wX.S0.mem = none := by
  decide +kernel

theorem eX : callOk2 [] [] [] ex xm 8 wX.S0 dirtyB [(6, 2304, 2304 + 512)] [] = true ∧
    (ex.dirty ++ dirtyB ++ [(6, 2304, 2304 + 512)]).all (covered [] (exOf [] []) ex xm) = true := by
  decide +kernel

/-- `flush`'s argument at the exit: the copy at 2304; RSP at the return slot. -/
theorem wXm_regs : wXm.S0.reg .rdi = some (.ptr 6 2304) ∧ wXm.S0.reg .rsp = some (.ptr 6 (-8)) := by
  decide +kernel

/-- The walk to `flush` leaves the copy as `memcpy` wrote it. -/
theorem wXm_free : ∀ i < 496, findWrite 6 (2304 + i) wXm.S0.mem = none := by
  decide +kernel

theorem eXf : callOk2 [] [] resX xm xf 8 wXm.S0 dirtyB [(6, 2304, 2304 + 480)] [] = true ∧
    (xm.dirty ++ dirtyB ++ [(6, 2304, 2304 + 480)]).all (covered [] (exOf [] resX) xm xf) = true := by
  decide +kernel

/-- The totals stored to the result: its word `i` the copy's total word `i`. -/
theorem storeX : ∀ i < 12, ∀ t < 8, findWrite 1 (8 * i + t) wXf.S0.mem = some (.var (360 + i), t) := by
  decide +kernel

theorem exitX : exitOk 48 xf.toCut wXf.S0 (.var 16) (dirtyB ++ [(1, 0, 96)]) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Products.VMessage
