module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Cuts
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure03
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import ProverX64V3Clmul.KeccakGkr.StepSums.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure03
import Elf.X64.Sym.Cfg.DecideFast
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.DecideFast

/-!
# `step_sums::<1>`'s sums trampoline: its walks (x86-64)

The walks of `Cuts` at the layout `L1`, one per cut.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums.K1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.StepSums
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure03

set_option Elab.async false

sym_walk wE := run code (jumpTable code) (cuts L1) (entry L1).i (entry L1).S
sym_walk w15 := run code (jumpTable code) (cuts L1) (c15 L1).i (c15 L1).S
sym_walk w21 := run code (jumpTable code) (cuts L1) (c21 L1).i (c21 L1).S
sym_walk w34 := run code (jumpTable code) (cuts L1) (c34 L1).i (c34 L1).S
sym_walk w35 := run code (jumpTable code) (cuts L1) (c35 L1).i (c35 L1).S
sym_walk w40 := run code (jumpTable code) (cuts L1) (c40 L1).i (c40 L1).S
sym_walk w41 := run code (jumpTable code) (cuts L1) (c41 L1).i (c41 L1).S
sym_walk w69 := run code (jumpTable code) (cuts L1) (c69 L1).i (c69 L1).S
sym_walk w98 := run code (jumpTable code) (cuts L1) (c98 L1).i (c98 L1).S
sym_walk w115 := run code (jumpTable code) (cuts L1) (c115 L1).i (c115 L1).S
sym_walk w127 := run code (jumpTable code) (cuts L1) (c127 L1).i (c127 L1).S
sym_walk w133 := run code (jumpTable code) (cuts L1) (c133 L1).i (c133 L1).S
sym_walk w135 := run code (jumpTable code) (cuts L1) (c135 L1).i (c135 L1).S
sym_walk w142 := run code (jumpTable code) (cuts L1) (c142 L1).i (c142 L1).S
sym_walk w144 := run code (jumpTable code) (cuts L1) (c144 L1).i (c144 L1).S
sym_walk w153 := run code (jumpTable code) (cuts L1) (c153 L1).i (c153 L1).S
sym_walk w155 := run code (jumpTable code) (cuts L1) (c155 L1).i (c155 L1).S
sym_walk w164 := run code (jumpTable code) (cuts L1) (c164 L1).i (c164 L1).S
sym_walk w170 := run code (jumpTable code) (cuts L1) (c170 L1).i (c170 L1).S
sym_walk w192 := run code (jumpTable code) (cuts L1) (c192 L1).i (c192 L1).S
sym_walk w261 := run code (jumpTable code) (cuts L1) (c261 L1).i (c261 L1).S


/-! ## The leaves' checks -/

public section

theorem ok_wE_end : edgeOkF 18 [] (entry L1) (c192 L1) 11 wE.S0 (limE L1) = true ∧
    ((entry L1).dirty ++ (limE L1)).all (covered [] [] (entry L1) (c192 L1)) = true := by heavy_decide

theorem ok_wE : edgeOkF 18 σE (entry L1) (c21 L1) 11 wE.S1 (limE L1) = true ∧
    ((entry L1).dirty ++ (limE L1)).all (covered σE [] (entry L1) (c21 L1)) = true := by heavy_decide

theorem ok_w15_end : edgeOkF 18 [] (c15 L1) (c192 L1) 11 w15.S0 (limF L1) = true ∧
    ((c15 L1).dirty ++ (limF L1)).all (covered [] [] (c15 L1) (c192 L1)) = true := by heavy_decide

theorem ok_w15 : edgeOkF 18 σNextT (c15 L1) (c21 L1) 11 w15.S0 (limF L1) = true ∧
    ((c15 L1).dirty ++ (limF L1)).all (covered σNextT [] (c15 L1) (c21 L1)) = true := by heavy_decide

theorem ok_w21_panic : edgeOkF 18 [] (c21 L1) (c261 L1) 11 w21.S0 (limF L1) = true ∧
    ((c21 L1).dirty ++ (limF L1)).all (covered [] [] (c21 L1) (c261 L1)) = true := by heavy_decide

theorem ok_w21_32 : edgeOkF 18 [] (c21 L1) (c40 L1) 11 w21.S1 (limF L1) = true ∧
    ((c21 L1).dirty ++ (limF L1)).all (covered [] [] (c21 L1) (c40 L1)) = true := by heavy_decide

theorem ok_w21_64 : edgeOkF 18 [] (c21 L1) (c34 L1) 11 w21.S2 (limF L1) = true ∧
    ((c21 L1).dirty ++ (limF L1)).all (covered [] [] (c21 L1) (c34 L1)) = true := by heavy_decide

theorem ok_w35 : edgeOkF 18 [] (c35 L1) (c41 L1) 11 w35.S0 (limF L1) = true ∧
    ((c35 L1).dirty ++ (limF L1)).all (covered [] [] (c35 L1) (c41 L1)) = true := by heavy_decide

theorem ok_w41_empty : callOk2 σEmpty [] [] (c41 L1) (c69 L1) 11 w41.S0 (limF L1) (climOut L1) [] = true ∧
    ((c41 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered σEmpty [] (c41 L1) (c69 L1)) = true ∧
    w41.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w41 : callOk2 (σChunk L1) [] [] (c41 L1) (c69 L1) 11 w41.S1 (limF L1) (climOut L1) [] = true ∧
    ((c41 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered (σChunk L1) [] (c41 L1) (c69 L1)) = true ∧
    w41.S1.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w69_none : edgeOkF 18 [] (c69 L1) (c15 L1) 11 w69.S0 (limF L1) = true ∧
    ((c69 L1).dirty ++ (limF L1)).all (covered [] [] (c69 L1) (c15 L1)) = true := by heavy_decide

theorem ok_w69_noblock : edgeOkF 18 [] (c69 L1) (c15 L1) 11 w69.S1 (limF L1) = true ∧
    ((c69 L1).dirty ++ (limF L1)).all (covered [] [] (c69 L1) (c15 L1)) = true := by heavy_decide

theorem ok_w69 : edgeOkF 18 (σGroups L1) (c69 L1) (c98 L1) 11 w69.S2 (limF L1) = true ∧
    ((c69 L1).dirty ++ (limF L1)).all (covered (σGroups L1) [] (c69 L1) (c98 L1)) = true := by heavy_decide

theorem ok_w98 : edgeOkF 18 σGroup (c98 L1) (c115 L1) 11 w98.S1 (limF L1) = true ∧
    ((c98 L1).dirty ++ (limF L1)).all (covered σGroup [] (c98 L1) (c115 L1)) = true := by heavy_decide

theorem ok_w115_8 : edgeOkF 18 σCall (c115 L1) (c144 L1) 11 w115.S0 (limF L1) = true ∧
    ((c115 L1).dirty ++ (limF L1)).all (covered σCall [] (c115 L1) (c144 L1)) = true := by heavy_decide

theorem ok_w115_16 : edgeOkF 18 σCall (c115 L1) (c135 L1) 11 w115.S1 (limF L1) = true ∧
    ((c115 L1).dirty ++ (limF L1)).all (covered σCall [] (c115 L1) (c135 L1)) = true := by heavy_decide

theorem ok_w115_64 : edgeOkF 18 σCall (c115 L1) (c155 L1) 11 w115.S2 (limF L1) = true ∧
    ((c115 L1).dirty ++ (limF L1)).all (covered σCall [] (c115 L1) (c155 L1)) = true := by heavy_decide

theorem ok_w115_32 : edgeOkF 18 σCall (c115 L1) (c127 L1) 11 w115.S2 (limF L1) = true ∧
    ((c115 L1).dirty ++ (limF L1)).all (covered σCall [] (c115 L1) (c127 L1)) = true := by heavy_decide

theorem ok_w127 : callOk2 [] [] [] (c127 L1) (c133 L1) 11 w127.S0 (limF L1) (climOut L1) [] = true ∧
    ((c127 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered [] [] (c127 L1) (c133 L1)) = true ∧
    w127.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w135 : callOk2 [] [] [] (c135 L1) (c142 L1) 11 w135.S0 (limF L1) (climOut L1) [] = true ∧
    ((c135 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered [] [] (c135 L1) (c142 L1)) = true ∧
    w135.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w144 : callOk2 [] [] [] (c144 L1) (c153 L1) 11 w144.S0 (limF L1) (climOut L1) [] = true ∧
    ((c144 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered [] [] (c144 L1) (c153 L1)) = true ∧
    w144.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w155 : callOk2 [] [] [] (c155 L1) (c164 L1) 11 w155.S0 (limF L1) (climOut L1) [] = true ∧
    ((c155 L1).dirty ++ (limF L1) ++ (climOut L1)).all (covered [] [] (c155 L1) (c164 L1)) = true ∧
    w155.S0.reg .rsp = some (.ptr 0 0) := by heavy_decide

theorem ok_w133 : edgeOkF 18 [] (c133 L1) (c164 L1) 11 w133.S0 (limF L1) = true ∧
    ((c133 L1).dirty ++ (limF L1)).all (covered [] [] (c133 L1) (c164 L1)) = true := by heavy_decide

theorem ok_w142 : edgeOkF 18 [] (c142 L1) (c164 L1) 11 w142.S0 (limF L1) = true ∧
    ((c142 L1).dirty ++ (limF L1)).all (covered [] [] (c142 L1) (c164 L1)) = true := by heavy_decide

theorem ok_w153 : edgeOkF 18 [] (c153 L1) (c164 L1) 11 w153.S0 (limF L1) = true ∧
    ((c153 L1).dirty ++ (limF L1)).all (covered [] [] (c153 L1) (c164 L1)) = true := by heavy_decide

theorem ok_w164 : edgeOkF 18 (σXor L1) (c164 L1) (c170 L1) 11 w164.S0 (limF L1) = true ∧
    ((c164 L1).dirty ++ (limF L1)).all (covered (σXor L1) [] (c164 L1) (c170 L1)) = true := by heavy_decide

theorem ok_w170_block : edgeOkF 18 [] (c170 L1) (c115 L1) 11 w170.S0 (limX L1) = true ∧
    ((c170 L1).dirty ++ (limF L1)).all (covered [] [] (c170 L1) (c115 L1)) = true := by heavy_decide

theorem ok_w170_group : edgeOkF 18 σNextG (c170 L1) (c98 L1) 11 w170.S1 (limX L1) = true ∧
    ((c170 L1).dirty ++ (limF L1)).all (covered σNextG [] (c170 L1) (c98 L1)) = true := by heavy_decide

theorem ok_w170_task : edgeOkF 18 [] (c170 L1) (c15 L1) 11 w170.S1 (limX L1) = true ∧
    ((c170 L1).dirty ++ (limF L1)).all (covered [] [] (c170 L1) (c15 L1)) = true := by heavy_decide

theorem ok_w192 : exitOk (fsz L1) (c192 L1).toCut w192.S0 (.var 16) [] = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.StepSums.K1
