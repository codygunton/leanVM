module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainG0
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainA1
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainB

/-!
# The segment worker (x86-64): the `retain` loops' steps (nodes 10 to 24)

`retain_steps`: from each cut of the `retain` loops, the first group's load (`group0_step`), loop
A's (`Worker.RetainA1`, `Worker.RetainA2`) and loop B's (`Worker.RetainB`), the return, a stop, or
a cut of lower measure; the loops' exits reach `Prediction::own`'s call (`postOwn`) through
`rt_own` (`F1_eq`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The `retain` loops' steps**: from each cut of nodes `10` to `24`, `Prediction::own`'s frame
and contract given. -/
theorem retain_steps (hp : Placed code k) (he : c.Entry) (hS : ownFrame ≤ c.S)
    (hown : OwnSpec (A := ProverAsm.Model.Segments.Arg) c.rt (c.S - ownFrame)) (j : Nat)
    (h10 : 10 ≤ j) (h24 : j ≤ 24) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 frameSize c.Out (heap c j) (node j) (fact c j) g st) : Goal k c j g st := by
  match j, hA with
  | 10, hA => exact group0_step hp he hA
  | 11, hA => exact headA_step hp he hA
  | 12, hA => exact groupA_step hp he hA
  | 13, hA => exact bucketA_step hp he hS hown hA
  | 14, hA => exact slotA_step hp he hA
  | 15, hA => exact copyA_step hp he hA
  | 16, hA => exact eraseA_step hp he hA
  | 17, hA => exact delA_step hp he hA
  | 18, hA => exact mirA_step hp he hS hown hA
  | 19, hA => exact headB_step hp he hA
  | 20, hA => exact groupB_step hp he hA
  | 21, hA => exact bucketB_step hp he hS hown hA
  | 22, hA => exact eraseB_step hp he hA
  | 23, hA => exact delB_step hp he hA
  | 24, hA => exact mirB_step hp he hS hown hA
  | j + 25, _ => omega
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => omega

end

#guard_axioms retain_steps

end ProverX64V3Clmul.Execute.SegRun.Worker
