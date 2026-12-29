module

public import ProverAsm.Bus.X64.Sort.QsL.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure05

/-!
# `quicksort<(usize, F192)>`'s cuts

`quicksort(v, len, ancestor_pivot, limit)` for `transpose_forward_ntt_sparse_ext`'s
`nonzeros.sort_unstable_by_key(|&(p, _)| p)`, as the ingested code
`ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code`: the shape `sUE` of `QsL`'s cuts, 32-byte
elements, the key the word at `0`. The copy at `8` in the frame is one unaligned `vmovups`, so the frame needs no
alignment. The ancestor pivot stays in R13 across the partition.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open QsL (pushW copyW q8Of)

@[expose] public section

/-- The loop's registers: RSP and R12 the frame's base, `v`, `n`, the limit. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.r14, .var 20), (.rbx, .var 21), (.rbp, .var 22)]

/-- With the ancestor pivot. -/
def loopA : List (Reg64 × Sym) := loopR ++ [(.r13, .var 23)]

/-- `32 x`, as the code computes it. -/
def x32 (x : Sym) : Sym := .bin .shl .W64 x (.lit 5)

/-- `v[4 (n / 8)]`'s address. -/
def vBOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .shl .W64 (q8Of n) (.lit 7))

/-- `v[7 (n / 8)]`'s address. -/
def vCOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .mul .W64 (q8Of n) (.lit 224))

/-- `v + 32`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 32)

/-- The element at the left count `k` (ghost 30), as the turn indexes it. -/
def leftA : Sym := .bin .add .W64 vb (x32 (.var 30))

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := .bin .add .W64 (.var 20) (x32 (.var 30))

/-- The registers of a turn: `vb` in `rB`, the count in `rK`, the next element in `rN`, the pivot's key in `rP`. -/
def turnR (rB rK rN rP : Reg64) (di : Nat) : List (Reg64 × Sym) :=
  loopA ++ [(rB, vb), (rK, .var 30), (rN, .var 44), (.rdi, .var di), (rP, .var 33)]

/-- The shape. -/
def sUE : QsL.Shape where
  sz := 32
  ko := 0
  vBOf := vBOf
  vCOf := vCOf
  leftA := leftA
  cntA := cntA
  nSz := x32 (.var 21)
  cntOf := QsL.carryCnt
  bounds := []
  iLp := 45
  iM3 := 82
  iAn := 86
  iPl := 90
  iPe := 168
  iMl := 109
  iMe := 188
  iTl := 130
  iTe := 209
  iFs := 142
  iRq := 163
  iFe := 29
  lpR := loopA
  m3R := loopA ++ [(.rax, .var 28)]
  anR := loopA ++ [(.rax, .var 24)]
  plR := loopA ++ [(.rax, .var 24)]
  mlR := turnR .rax .rsi .rcx .rdx 32 ++ [(.r11, .var 34), (.r8, .var 35)]
  meR := turnR .rcx .rax .rdx .rsi 32 ++ [(.r11, .var 34), (.r8, .var 35)]
  tlR := turnR .rax .rsi .rcx .rdx 37 ++ [(.r9, .var 38), (.r10, .var 39)]
  teR := turnR .rcx .rax .rdx .rsi 37 ++ [(.r9, .var 38), (.r10, .var 39)]
  fsR := loopA ++ [(.rsi, .var 30)]
  rqR := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  feR := loopR ++ [(.rax, .var 30)]
  mlW := pushW ++ copyW 4
  meW := pushW ++ copyW 4
  fsW := pushW

/-- The cuts' directives. -/
def cuts : List Nat := QsL.cuts sUE

end

end ProverAsm.Bus.X64.Sort.QsUE
