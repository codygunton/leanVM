module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
import ProverAsm.Heavy

/-!
# `step_sums`' folds: the states of the trampoline's walks

The trampoline `OpenStepSumsClosure0` of `step_sums::<1>`'s first job builds the `BitFold` of each group of slots. Its frame has `216` bytes with the
return address, from the place of a call's return address up; it is region `0` of each walk. The walks are cut where the bytes that the code
touches change with the data: the head of the loop on the tasks (17), the first element (57), the loop on the elements (84, 90, 106, 77), the
growth of the vector (114), the call of `BitFold::new` (171), the call of `free` (155), the store (159) and the epilogue (176).
Each walk is in the module that computes with its leaves.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.OpenStepSumsClosure0

@[expose] public section

/-- The jumps of the code. -/
def jt : List (Nat × Nat) := jumpTable code

/-- The body's state: RSP the frame's base. -/
def frS : SState := init [216] [(.rsp, .ptr 0 8)]

/-- `x n`. -/
def mulL (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def add64 (a b : Sym) : Sym := .bin .add .W64 a b
/-- `3 x` as `lea` and as the sum of `2 x` and `x`. -/
def tri (a : Sym) : Sym := add64 a (mulL a 2)

def s0 : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 208), (.rdi, .ptr 1 0)]

/-- A group's address: the groups' buffer and 24 bytes a task. -/
def entT : Sym := add64 (.load 4 8 8) (mulL (tri (.reg .r15)) 8)

/-- Region 1 the closure, 2 the output's word, 3 `f`, 4 the groups' `Vec`, 5 the group, 6 its first slot, 7 the weights' slice, 8 `malloc`'s GOT slot. -/
def s17 : SState := initRo [1, 2, 3, 4, 5, 6, 7, 8] [216, 16, 8, 16, 24, 24, 8, 16, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)] [("malloc@GOTPCREL", 8)] []
  [(.load 1 0 8, 2, 0), (.load 1 8 8, 3, 0), (.load 3 0 8, 4, 0), (entT, 5, 0), (.load 5 8 8, 6, 0), (.load 3 8 8, 7, 0)]

/-- The first element's address. -/
def elT : Sym := add64 (.reg .r15) (mulL (tri (.reg .rbp)) 8)
def s57 : SState := initRo [2] [216, 24, 24] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [] [(elT, 2, 0)]
def s90 : SState := initRo [1, 2] [216, 8, 16] [(.rsp, .ptr 0 8), (.r8, .ptr 1 0)] [] [] [(.load 0 88 8, 2, 0)]
def s106 : SState := initRo [1] [216, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] [alignFactAt 0 104 16]
def s77 : SState := init [216, 24] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 104 16] [(add64 (.reg .r11) (.reg .rax), 1, -24)]

/-- Region 2 is the element that is being pushed, the first of its chunk. -/
def s114 : SState := initRo [1, 2] [216, 8, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 2 24), (.rdx, .ptr 2 1536), (.r12, .lit 12297829382473034411)] [("realloc@GOTPCREL", 1)]
def s155 : SState := initRo [1] [216, 8] [(.rsp, .ptr 0 8)] [("free@GOTPCREL", 1)]

/-- The task's place in the output. -/
def outT : Sym := add64 (.load 0 80 8) (mulL (.reg .r15) 56)
def s159 : SState := init [216, 56] [(.rsp, .ptr 0 8)] [] [] [(outT, 1, 0)]
def sErr : SState := init [216] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 0, 32)]

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
