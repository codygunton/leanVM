module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks2

/-!
# `continue 'loops` (x86-64): its leaves

From 1589 and 4753 the test of `frame1`'s buffer's flag (the byte at `R + 7`): on to the loop's head (44), or to the buffer's `free` (1591). The `free`
returns to 1600, which goes on to the head. Each edge's check, and the writes (all in the frame, none at the frame's word `64`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)

@[expose] public section

/-- The writes before `free`: the return address, two spills. -/
def limFr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 108, 112), (0, 208, 216)]

/-- The writes after it: the next pass's words. -/
def limFr1 : List (Nat × Nat × Nat) :=
  [(0, 44, 48), (0, 80, 84), (0, 96, 100), (0, 168, 176), (0, 176, 180), (0, 184, 192), (0, 200, 208), (0, 256, 264)]

theorem limFr_fr : FrLim limFr := by decide

theorem limFr1_fr : FrLim limFr1 := by decide

/-- The buffer's `free` (`fr`), whose call returns to 1600. -/
def frR : Cut2 := { fr with ret := 1600 }

/-- 1589 to the head. -/
theorem ag1589_head : writesWithin wAg1589.S0 [] = true ∧ edgeOk2 [] ag1589 head 13 wAg1589.S0 [] = true ∧
    (ag1589.dirty ++ []).all (covered [] [] ag1589 head) = true := by decide +kernel

/-- 1589 to the buffer's `free`. -/
theorem ag1589_free : writesWithin wAg1589.S0 [] = true ∧ edgeOk2 [] ag1589 frR 13 wAg1589.S0 [] = true ∧
    (ag1589.dirty ++ []).all (covered [] [] ag1589 frR) = true := by decide +kernel

/-- 4753 to the head. -/
theorem ag4753_head : writesWithin wAg4753.S0 [] = true ∧ edgeOk2 [] ag4753 head 13 wAg4753.S0 [] = true ∧
    (ag4753.dirty ++ []).all (covered [] [] ag4753 head) = true := by decide +kernel

/-- 4753 to the buffer's `free`: R12 its pointer, the frame's word `48`. -/
theorem ag4753_free : writesWithin wAg4753.S0 [] = true ∧
    edgeOk2 [(180, .load 0 56 8)] ag4753 frR 13 wAg4753.S0 [] = true ∧
    (ag4753.dirty ++ []).all (covered [(180, .load 0 56 8)] [] ag4753 frR) = true := by decide +kernel

/-- The `free`'s call. -/
theorem fr_leaf : writesWithin wFr.S0 limFr = true ∧ wFr.S0.reg .rsp = some (.ptr 0 0) ∧ wFr.S0.reg .rdi = some (.var 180) ∧
    callOk2 [] [] [] frR fr1 13 wFr.S0 [(0, 0, 2400)] [] [] = true ∧
    (frR.dirty ++ [(0, 0, 2400)] ++ []).all (covered [] (exOf [] []) frR fr1) = true := by decide +kernel

/-- 1600 to the head. -/
theorem fr1_head : writesWithin wFr1.S0 limFr1 = true ∧ edgeOk2 [] fr1 head 13 wFr1.S0 limFr1 = true ∧
    (fr1.dirty ++ limFr1).all (covered [] [] fr1 head) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
