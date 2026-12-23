module

public import ProverAsm.Bus.X64.Fams.Msg.Cuts
public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Products.Closure.KitExit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Cuts
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import ProverAsm.Bus.X64.Products.Closure.KitExit
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the message's store and the rows' stream copy, their walks

From the final store (`wF`): the message stored to RDI, then the published rows' length check's panic
or the head's `memcpy`. After it (`w1275`): the loop (`c1286`) or the rest (`c1296`); the loop's 64
bytes (`w1286`); the rest's `memcpy` (`w1296`); the return (`w1306`, RSP by the frame's alias).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wF := run code jumpTargets [p1344.i] f1243.i f1243.S
sym_walk w1275 := run code jumpTargets [c1286.i, c1296.i] c1275.i c1275.S
sym_walk w1286 := run code jumpTargets [c1286.i, c1296.i] c1286.i c1286.S
sym_walk w1296 := run code jumpTargets [] c1296.i c1296.S
sym_walk w1306 := run code jumpTargets [] c1306.i c1306.S

public section

/-- The final store's writes: the local area's first 712 bytes, the message. -/
@[expose] def limF1 : List (Nat × Nat × Nat) := [(7, 0, 712), (1, 0, 96)]

/-- The loop's writes: the destination's 64 bytes. -/
@[expose] def limS : List (Nat × Nat × Nat) := [(7, 0, 712), (17, 0, 64)]

/-- The message's words the final store writes: ghost `j` at offset `o` of the message. -/
@[expose] def msgW : List (Nat × Nat) :=
  [(128, 0), (129, 8), (130, 16), (131, 24), (124, 32), (125, 40), (126, 48), (127, 56), (120, 64), (121, 72),
    (122, 80), (123, 88)]

theorem storeF : msgW.all (fun q => (List.range 8).all fun t =>
    findWrite 1 (q.2 + t) wF.S0.mem == some (.var q.1, t) && findWrite 1 (q.2 + t) wF.S1.mem == some (.var q.1, t)) =
    true := by decide +kernel

theorem eF_p : edgeOk2 (σE wF.S0 p1344 17 70) f1243 p1344 17 wF.S0 limF1 = true := by decide +kernel

theorem e1275_r : edgeOk2 (σE w1275.S0 c1296 17 70) c1275 c1296 17 w1275.S0 limM = true := by decide +kernel

theorem e1275_l : edgeOk2 (σE w1275.S1 c1286 17 70) c1275 c1286 17 w1275.S1 limM = true := by decide +kernel

theorem e1286_l : edgeOk2 (σE w1286.S0 c1286 19 70) c1286 c1286 19 w1286.S0 limS = true := by decide +kernel

theorem e1286_r : edgeOk2 (σE w1286.S0 c1296 17 70) c1286 c1296 17 w1286.S0 limS = true := by decide +kernel

theorem exit1306 : exitAlOk 48 c1306.toCut w1306.S0 (.var 16) [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Fams
