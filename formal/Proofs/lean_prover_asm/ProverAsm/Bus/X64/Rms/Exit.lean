module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Products.Defs
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import Bridge.ProverX64V3Clmul.Code.Bus.RoundMessageScalarClosure1

/-!
# `round_message_scalar`'s window: the final store

From `f923` the totals stored to the message and the return (`exit923`).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

sym_walk w923 := run code jt [] f923.i f923.S

public section

/-- The message's words the final store writes: ghost `j` at offset `o` of the message. -/
@[expose] def msgW : List (Nat × Nat) :=
  [(128, 0), (129, 8), (130, 16), (131, 24), (124, 32), (125, 40), (126, 48), (127, 56), (120, 64), (121, 72),
    (122, 80), (123, 88)]

theorem store923 : msgW.all (fun q => (List.range 8).all fun t =>
    findWrite 1 (q.2 + t) w923.S0.mem == some (.var q.1, t)) = true := by decide +kernel

theorem exit923 : exitOk 728 f923.toCut w923.S0 (.var 16) (dirtyB ++ [(1, 0, 96)]) = true := by decide +kernel


end

end ProverAsm.Bus.X64.Rms
