module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps31
public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps46

/-!
# The segment worker (x86-64): the output path's steps (nodes 31 to 46)

`out_steps`: from each cut past `walk::<Segment>`, nodes `31` to `46`, the worker steps to a cut of
lower measure or a stop, given the callees' contracts: `memcpy`, `free` and the out's drop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {k : Nat} {c : Call T}

/-- **The output path's steps**: from each cut of nodes `31` to `46`. -/
theorem out_steps (he : c.Entry) (hp : Placed code k) (hcpy : MemcpySpec c.S)
    (hfree : FreeSpec c.rt c.S) (hdrop : OutDropSpec c.K c.rt c.S) (j : Nat) (hj1 : 31 ≤ j)
    (hj2 : j ≤ 46) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 frameSize c.Out (heap c j) (node j) (fact c j) g st) : Goal k c j g st := by
  obtain ⟨i, rfl⟩ : ∃ i, j = 31 + i := ⟨j - 31, by omega⟩
  match i, hj2, hA with
  | 0, _, hA => exact postWalk_step he hcpy hp hA
  | 1, _, hA => exact mc1_step he hcpy hp hA
  | 2, _, hA => exact mc2_step he hdrop hp hA
  | 3, _, hA => exact someO_step he hcpy hp hA
  | 4, _, hA => exact mc3_step he hp hA
  | 5, _, hA => exact dropOk_step he hp hA
  | 6, _, hA => exact errO_step he hcpy hp hA
  | 7, _, hA => exact mcE1_step he hcpy hp hA
  | 8, _, hA => exact mcE2_step he hdrop hp hA
  | 9, _, hA => exact dropE_step he hfree hp hA
  | 10, _, hA => exact fE1_step he hfree hp hA
  | 11, _, hA => exact fE2_step he hp hA
  | 12, _, hA => exact fr1_step he hfree hp hA
  | 13, _, hA => exact free1_step he hfree hp hA
  | 14, _, hA => exact free2_step he hp hA
  | 15, _, hA => exact slot_step he hcpy hp hA
  | i + 16, h, _ => exact absurd h (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
