module

public import ProverAsm.Bus.X64.Fams.Msg.Cuts
public import ProverAsm.Bus.X64.Fams.Fold
public import ProverAsm.Bus.X64.FoldWindow.Pk
public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Rms.Exit
public import ProverAsm.Bus.X64.Products.Closure.KitExit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Msg.Cuts
public meta import ProverAsm.Bus.X64.Fams.Fold
public meta import ProverAsm.Bus.X64.FoldWindow.Pk
public meta import ProverAsm.Bus.X64.Rms.Ctl
public meta import ProverAsm.Bus.X64.Rms.Exit
public meta import ProverAsm.Bus.X64.Products.Closure.KitExit
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: the message's store and the rows' stream copy, their walks

From the final store (`wFS`): the message stored to RDI, then the published rows' length check's panic
(`slice_index_fail`, the cut `p1344`, `w1344`) or the head's `memcpy` (`σFS`). After it (`w1275`): the
loop (`c1286`) or the rest (`c1296`); the loop's 64 bytes (`w1286`); the rest's `memcpy` (`w1296`,
`σ96`); the return (`w1306`, RSP by the frame's alias). Each fact on a walk's leaf is checked here, in
the walk's module.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Rms (σE keeps msgW)
open ProverAsm.Bus.X64.FoldWindow (minS)
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0 (code jumpTargets)

set_option Elab.async false

sym_walk wFS := run code jumpTargets [p1344.i] f1243.i f1243.S
sym_walk w1344 := run code jumpTargets [] p1344.i p1344.S
sym_walk w1275 := run code jumpTargets [c1286.i, c1296.i] c1275.i c1275.S
sym_walk w1286 := run code jumpTargets [c1286.i, c1296.i] c1286.i c1286.S
sym_walk w1296 := run code jumpTargets [] c1296.i c1296.S
sym_walk w1306 := run code jumpTargets [] c1306.i c1306.S

public section

/-- A walk to a call's write of the return address: the return slot. -/
@[expose] def limRet : List (Nat × Nat × Nat) := [(8, 0, 8)]

/-- The final store's writes but the return address: the local area's first 712 bytes, the message. -/
@[expose] def limWB : List (Nat × Nat × Nat) := [(7, 0, 712), (1, 0, 96)]

/-- The loop's writes: the destination's 64 bytes. -/
@[expose] def limL : List (Nat × Nat × Nat) := [(17, 0, 64)]

/-- The edges' `σ`s: the head's `memcpy` to `c1275`, `c1275` to the rest and to the loop, the loop to
itself and to the rest, the rest's `memcpy` to `c1306`. -/
@[expose] def σFS : List (Nat × Sym) := σE wFS.S1 c1275 17 70
@[expose] def σ75r : List (Nat × Sym) := σE w1275.S0 c1296 17 70
@[expose] def σ75l : List (Nat × Sym) := σE w1275.S1 c1286 17 70
@[expose] def σ86l : List (Nat × Sym) := σE w1286.S0 c1286 17 70
@[expose] def σ86r : List (Nat × Sym) := σE w1286.S0 c1296 17 70
@[expose] def σ96 : List (Nat × Sym) := σE w1296.S0 c1306 17 70

/-- The task's rows' bytes, `96 · (endRow - 2 first)`, as the code computes them. -/
@[expose] def lS : Sym :=
  .bin .add .W64 (.bin .shl .W64 nRows (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 nRows (.lit 5)) (.lit 2))

/-- The task's rows' address in the output. -/
@[expose] def oS : Sym := .bin .add .W64 m3072 (.load 17 0 8)

/-- The bytes to the output's next 64-byte boundary from the task's rows. -/
@[expose] def gS : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.load 17 0 8) (.bin .add .W64 m3072 (.lit 56)))
    (.lit 18446744073709551552)) oS

/-! ## The final store and the head's `memcpy` -/

@[expose] def σP : List (Nat × Sym) := σE wFS.S0 p1344 17 70

theorem eFP : edgeOk2 σP f1243 p1344 17 wFS.S0 limWB = true := by decide +kernel

theorem kFP : (List.range 14).all (fun j => σP.lookup (18 + j) == none) &&
    (f1243.dirty ++ [(7, 0, 712)]).all (covered σP [] f1243 p1344) = true := by decide +kernel

theorem storeFS : ∀ q ∈ msgW, ∀ t < 8, findWrite 1 (q.2 + t) wFS.S1.mem = some (.var q.1, t) := by
  have h : msgW.all (fun q => (List.range 8).all fun t => findWrite 1 (q.2 + t) wFS.S1.mem == some (.var q.1, t)) =
      true := by decide +kernel
  intro q hq t ht
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h q hq) t (List.mem_range.mpr ht)

theorem cF : callOk2 σFS [] [] f1243 c1275 17 wFS.S1 (limWB ++ limRet) [] [] = true := by decide +kernel

theorem kF : (List.range 14).all (fun j => σFS.lookup (18 + j) == none) && keeps σFS [22, 32, 33, 60] &&
    (f1243.dirty ++ limWB).all (covered σFS [] f1243 c1275) = true := by decide +kernel

theorem aF : wFS.S1.reg .rsp = some (.ptr 7 (-8)) ∧ wFS.S1.reg .rdi = some oS ∧ wFS.S1.reg .rsi = some (.ptr 7 712) ∧
    wFS.S1.reg .rdx = some (minS lS gS) := by decide +kernel

theorem vF : σFS.lookup 70 = some oS ∧ σFS.lookup 71 = some m3072 ∧ σFS.lookup 72 = some (.load 17 0 8) ∧
    σFS.lookup 73 = some (.bin .sub .W64 lS (minS lS gS)) ∧ σFS.lookup 74 = some (minS lS gS) := by decide +kernel

/-! ## After the head -/

theorem e75r : edgeOk2 σ75r c1275 c1296 17 w1275.S0 limM = true := by decide +kernel
theorem e75l : edgeOk2 σ75l c1275 c1286 17 w1275.S1 limM = true := by decide +kernel

theorem k75r : (List.range 14).all (fun j => σ75r.lookup (18 + j) == none) &&
    keeps σ75r [22, 32, 33, 60] && keeps σ75r [70, 73, 74] &&
    (c1275.dirty ++ limM).all (covered σ75r [] c1275 c1296) = true := by
  decide +kernel
theorem k75l : (List.range 14).all (fun j => σ75l.lookup (18 + j) == none) &&
    keeps σ75l [22, 32, 33, 60] && keeps σ75l [70, 72, 73, 74] &&
    (c1275.dirty ++ limM).all (covered σ75l [] c1275 c1286) = true := by
  decide +kernel

theorem v75r : σ75r.lookup 76 = some (.bin .and .W64 (.var 73) (.lit 18446744073709551552)) := by decide +kernel

theorem v75l : σ75l.lookup 75 = some (.lit 0) ∧
    σ75l.lookup 76 = some (.bin .and .W64 (.var 73) (.lit 18446744073709551552)) ∧
    σ75l.lookup 77 = some (.bin .add .W64 (.var 70) (.var 74)) ∧
    σ75l.lookup 78 = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74) (.ptr 7 712))) ∧
    σ75l.lookup 79 = some (.bin .add .W64 (.var 72) (.bin .add .W64 (.bin .add .W64 (.var 74) (.var 71)) (.lit 32))) ∧
    σ75l.lookup 71 = some (.bin .add .W64 (.var 74) (.var 71)) ∧
    σ75l.lookup 107 = some (.bin .add .W64 (.bin .add .W64 (.var 70) (.var 74)) (.lit 0)) ∧
    σ75l.lookup 108 = some (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74)
      (.ptr 7 712))) (.lit 0)) (.lit 32)) := by decide +kernel

/-! ## The loop -/

theorem e86l : edgeOk2 σ86l c1286 c1286 17 w1286.S0 (limM ++ limL) = true := by decide +kernel
theorem e86r : edgeOk2 σ86r c1286 c1296 17 w1286.S0 (limM ++ limL) = true := by decide +kernel

theorem k86l : (List.range 14).all (fun j => σ86l.lookup (18 + j) == none) &&
    keeps σ86l [22, 32, 33, 60] && keeps σ86l [70, 73, 74, 76, 77, 78, 79] &&
    (c1286.dirty ++ limM).all (covered σ86l [] c1286 c1286) = true := by decide +kernel
theorem k86r : (List.range 14).all (fun j => σ86r.lookup (18 + j) == none) &&
    keeps σ86r [22, 32, 33, 60] && keeps σ86r [70, 73, 74, 76] &&
    (c1286.dirty ++ limM).all (covered σ86r [] c1286 c1296) = true := by decide +kernel

theorem v86l : σ86l.lookup 75 = some (.bin .add .W64 (.lit 64) (.var 75)) ∧
    σ86l.lookup 107 = some (.bin .add .W64 (.var 77) (.bin .add .W64 (.lit 64) (.var 75))) ∧
    σ86l.lookup 108 = some (.bin .sub .W64 (.bin .add .W64 (.var 78) (.bin .add .W64 (.lit 64) (.var 75))) (.lit 32)) := by
  decide +kernel

/-- The loop writes only the destination's 64 bytes (region 17): byte `q` of the stage's (region 18). -/
theorem w86_r17 : w1286.S0.mem.all (fun w => w.r == 17 && decide (w.off + w.n ≤ 64)) = true := by decide +kernel
theorem w86_cp : (List.range 64).all (fun q =>
    findWrite 17 q w1286.S0.mem == some (.load 18 (8 * (q / 8)) 8, q % 8)) = true := by decide +kernel

/-! ## The rest's `memcpy` and the return -/

theorem c96 : callOk2 σ96 [] [] c1296 c1306 17 w1296.S0 ([] ++ limRet) [] [] = true := by decide +kernel

theorem k96 : (List.range 14).all (fun j => σ96.lookup (18 + j) == none) && keeps σ96 [22, 32, 33, 60] &&
    (c1296.dirty ++ []).all (covered σ96 [] c1296 c1306) = true := by decide +kernel

theorem a96 : w1296.S0.reg .rsp = some (.ptr 7 (-8)) ∧
    w1296.S0.reg .rdi = some (.bin .add .W64 (.bin .or .W64 (.var 76) (.var 74)) (.var 70)) ∧
    w1296.S0.reg .rsi = some (.bin .add .W64 (.lit 712) (.bin .add .W64 (.ptr 7 0) (.bin .or .W64 (.var 76) (.var 74)))) ∧
    w1296.S0.reg .rdx = some (.bin .and .W32 (.var 73) (.lit 56)) := by decide +kernel

theorem v96 : σ96.lookup 70 = some (.bin .add .W64 (.bin .or .W64 (.var 76) (.var 74)) (.var 70)) := by decide +kernel

theorem exit1306 : exitAlOk 48 c1306.toCut w1306.S0 (.var 16) [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.Fams
