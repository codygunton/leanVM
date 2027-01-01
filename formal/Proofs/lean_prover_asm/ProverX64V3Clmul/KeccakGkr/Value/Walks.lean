module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverAsm.Runtime.ClaimTls
import ProverAsm.Heavy

/-!
# `AtInstance::value`'s claim closure: the states of its walks

The closure `OpenAtInstanceClosure1` of `AtInstance::value`'s `fold_reduce` runs a claim's tasks. Its frame has `88` bytes with the return address,
from the place of a call's return address up; it is region `0` of each walk. The walks are cut at the call of `__tls_get_addr` (14), at a task's head
(60) and end (56), at a step's head (76) and at the epilogue (125).
-/

namespace ProverX64V3Clmul.KeccakGkr.Value

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1

@[expose] public section

/-- The body's cuts, with the blocks of its two bounds checks' panics. -/
def cuts : List Nat := [56, 60, 76, 125, 135, 139]

def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- XMM0's lanes as they are. -/
def x0L : List Sym := mkLanes 8 (Sym.vreg .mm0)

/-- At the entry: region 1 the environment. The last region of each walk is the worker's accumulator. -/
def s0 : SState := initRo [1] [88, 16, 56] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]

/-- The worker's accumulator: the accumulators' buffer and `128` bytes a worker. -/
def slotT : Sym := add64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)) (.lit 7))

/-- After the call: region 1 the environment, 2 the accumulators' view, 3 the thread's number, 4 `run`, 5 its third word's object, 6 the step closure,
7 the chunk, 8 the worker's accumulator. -/
def s14 : SState :=
  initRo [1, 2, 3, 4, 5, 6, 7] [88, 16, 24, 8, 24, 8, 32, 8, 56] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbx, .ptr 2 0)] [] []
    [(add64 (.reg .rax) (.label workerIdDtpoffLabel), 3, 0), (.load 1 8 8, 4, 0), (.load 4 16 8, 5, 0), (.load 5 0 8, 6, 0), (.load 6 0 8, 7, 0),
      (slotT, 8, 0)]

/-- At a task's head: region 1 the step closure, 2 the accumulator. -/
def b60 : SState := initRo [1] [88, 32, 56] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0), (.rcx, .ptr 2 0)] [] [] [(.load 0 8 8, 2, 8)]
def s60 : SState := b60.setVReg .mm0 x0L

/-- At a task's end and at the epilogue: the frame and the accumulator. -/
def b56 : SState := init [88, 56] [(.rsp, .ptr 0 8)]
def s56 : SState := b56.setVReg .mm0 x0L

/-- `eq[t]`'s address, and `sums[t]`'s. -/
def eqT : Sym := mkAdd64 (.reg .r13) (.reg .r15)
def sumsT : Sym := mkAdd64 (.load 1 8 8) (mkBin .mul .W64 (.reg .r15) (.lit 2))

/-- At a step's head: region 1 the `AtInstance`, 2 `eq[t]`, 3 `sums[t][0]`, 4 the accumulator. -/
def b76 : SState :=
  initRo [1, 2, 3] [88, 24, 24, 24, 56] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.rcx, .ptr 4 0)] [] [] [(eqT, 2, 0), (sumsT, 3, 0)]
def s76 : SState := b76.setVReg .mm0 x0L

end

end ProverX64V3Clmul.KeccakGkr.Value
