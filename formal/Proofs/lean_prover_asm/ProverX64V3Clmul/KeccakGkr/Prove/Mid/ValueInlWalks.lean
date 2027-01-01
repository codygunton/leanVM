module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCut
public import ProverX64V3Clmul.KeccakGkr.Value.Body

/-!
# `AtInstance::value`'s dispatch where `Witness::prove` runs the claim itself: the states of its walks (x86-64)

With one task or one thread the code runs the whole job in its own frame (`1558`), the claim's closure inlined: the worker's accumulator taken and
zeroed (`1558`–`1841`), for each task (`1847`) its steps (`1863`), the next task (`1843`), and after the last `IN_TASK` cleared (`1526`–`1528`).
Region `0` of each walk is the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.ValueInl

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessProve
open ProverX64V3Clmul.KeccakGkr.Value (x0L)

@[expose] public section

/-- The walks' cuts, with the blocks of the two bounds checks' panics and of no task. -/
def cuts : List Nat := [1529, 1843, 1847, 1863, 2536, 2540, 2624]

/-- The worker's accumulator: the buffer and `128` bytes a worker. -/
def slotT : Sym := .bin .add .W64 (.load 0 1048 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 0 8) (.load 0 1056 8)) (.lit 7))

/-- At the entry: region `1` the thread's number, `2` its accumulator. -/
def sA : SState :=
  initRo [1] [2016, 8, 56] [(.rsp, .ptr 0 16)] [] []
    [(.load 0 208 8, 0, 1048), (.load 0 216 8, 0, 256), (.load 0 272 8, 0, 192), (.load 0 192 8, 0, 592), (.load 0 592 8, 0, 184),
      (.bin .add .W64 (.load 0 88 8) (.label workerIdDtpoff), 1, 0), (slotT, 2, 0)]

/-- At a task's head: region `1` the accumulator. -/
def bT : SState := init [2016, 56] [(.rsp, .ptr 0 16), (.r9, .ptr 0 592), (.rax, .ptr 1 0)] [] [] [(.load 0 40 8, 1, 8)]
def sT : SState := bT.setVReg .mm0 x0L

/-- `eq[t]`'s address, and `sums[t]`'s. -/
def eqT : Sym := mkAdd64 (.reg .rbx) (.reg .r13)
def sumsT : Sym := mkAdd64 (.load 0 368 8) (mkBin .mul .W64 (.reg .r13) (.lit 2))

/-- At a step's head: region `1` `eq[t]`, `2` `sums[t][0]`, `3` the accumulator. -/
def bS : SState :=
  initRo [1, 2] [2016, 24, 24, 56] [(.rsp, .ptr 0 16), (.rcx, .ptr 0 360), (.rax, .ptr 3 0)] [] [] [(eqT, 1, 0), (sumsT, 2, 0)]
def sS : SState := bS.setVReg .mm0 x0L

/-- At a task's end: region `1` `IN_TASK`'s byte. -/
def bE : SState := init [2016, 1] [(.rsp, .ptr 0 16)] [] [] [(.load 0 48 8, 1, 0)]
def sE : SState := bE.setVReg .mm0 x0L

end

end ProverX64V3Clmul.KeccakGkr.Prove.ValueInl
