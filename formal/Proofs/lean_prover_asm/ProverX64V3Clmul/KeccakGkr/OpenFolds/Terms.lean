module

public import Elf.X64.Sym.Walk

/-!
# `step_sums`' folds: the terms that both copies of the claim's code use

`frS`: the body's state, the frame as region `0`; the addresses and the vector's new space as the code computes them.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The body's state: RSP the frame's base. -/
def frS : SState := init [216] [(.rsp, .ptr 0 8)]

/-- `x n`. -/
def mulL (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def add64 (a b : Sym) : Sym := .bin .add .W64 a b
/-- `3 x` as `lea` and as the sum of `2 x` and `x`. -/
def tri (a : Sym) : Sym := add64 a (mulL a 2)

/-- The space that the code asks for when the vector of space `r` is full: the larger of twice its space and what the rest of the chunk needs. -/
def maxT (r : Reg64) : Sym := .ite (.and (.not (.cmp .ult .W64 (add64 (.reg r) (.lit 64)) (add64 (.reg r) (.reg r))))
  (.not (.cmp .eq .W64 (add64 (.reg r) (.lit 64)) (add64 (.reg r) (.reg r))))) (add64 (.reg r) (.lit 64)) (add64 (.reg r) (.reg r))

/-- Its bytes. -/
def sizeT (r : Reg64) : Sym := add64 (mulL (maxT r) 8) (mulL (mulL (maxT r) 8) 2)

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds
