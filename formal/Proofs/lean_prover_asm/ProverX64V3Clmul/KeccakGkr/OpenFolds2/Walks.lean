module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverX64V3Clmul.KeccakGkr.OpenFolds.Terms
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s folds: the states of the trampoline's walks

The trampoline `OpenStepSumsClosure02` of `step_sums::<2>`'s first job does what `OpenStepSumsClosure0` does for `K = 1` (`OpenFolds`), and each group
says which of the two windows it reads. Its frame has `216` bytes with the return address, from the place of a call's return address up; it is region `0`
of each walk. The walks are cut where the bytes that the code touches change with the data: the head of the loop on the tasks (17), the first
element (59), the loop on the elements (89, 94, 108, 82), the growth of the vector (116), the call of `BitFold::new` (174), the call of `free` (159),
the store (163) and the epilogue (181). Each walk is in the module that computes with its leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure02
open ProverX64V3Clmul.KeccakGkr.OpenFolds (mulL add64 tri)

@[expose] public section

/-- The jumps of the code. -/
def jt : List (Nat × Nat) := jumpTable code

def s0 : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 208), (.rdi, .ptr 1 0)]

/-- A group's address: the groups' buffer and 24 bytes a task. -/
def entT : Sym := add64 (.load 4 8 8) (mulL (tri (.reg .r15)) 8)

/-- The address of the group's window's slice, 16 bytes a window, as the two instructions that read the slice compute it. -/
def saT : Sym := add64 (.load 3 8 8) (.bin .shl .W64 (.load 5 0 8) (.lit 4))

def saT2 : Sym := add64 (.bin .shl .W64 (.load 5 0 8) (.lit 4)) (.load 3 8 8)

/-- Region 1 the closure, 2 the output's word, 3 `f`, 4 the groups' `Vec`, 5 the group, 6 its first slot, 7 its window's slice, 8 `malloc`'s GOT slot. -/
def s17 : SState := initRo [1, 2, 3, 4, 5, 6, 7, 8] [216, 16, 8, 16, 24, 24, 8, 16, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [("malloc@GOTPCREL", 8)] []
  [(.load 1 0 8, 2, 0), (.load 1 8 8, 3, 0), (.load 3 0 8, 4, 0), (entT, 5, 0), (.load 5 8 8, 6, 0), (saT, 7, 0), (saT2, 7, 0)]

/-- The first element's address. -/
def elT : Sym := add64 (.reg .r12) (mulL (tri (.reg .rbp)) 8)
def s59 : SState := initRo [2] [216, 24, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [] [(elT, 2, 0)]
def s94 : SState := initRo [1, 2] [216, 8, 16] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0), (.r9, .ptr 2 0)]
def s108 : SState := initRo [1] [216, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [alignFactAt 0 104 16]
def s82 : SState := init [216, 24] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 104 16] [(add64 (.reg .rbx) (.reg .rax), 1, -24)]

/-- Region 2 is the element that is being pushed, the first of its chunk. -/
def s116 : SState := initRo [1, 2] [216, 8, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 2 24), (.rdx, .ptr 2 1536)] [("realloc@GOTPCREL", 1)]
def s159 : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 8)] [("free@GOTPCREL", 1)]

/-- The task's place in the output. -/
def outT : Sym := add64 (.load 0 88 8) (mulL (.reg .r15) 56)
def s163 : SState := init [216, 56] [(.rsp, .ptr 0 8)] [] [] [(outT, 1, 0)]

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2
