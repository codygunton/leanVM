module

public import ProverAsm.Bus.X64.Sort.QsL.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure05

/-!
# `quicksort<(usize, F192)>`'s cuts

`quicksort(v, len, ancestor_pivot, limit)` for `transpose_forward_ntt_sparse_ext`'s
`nonzeros.sort_unstable_by_key(|&(p, _)| p)`, as the ingested code
`ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code`: the shape `sE` of `QsL`'s cuts, 32-byte
elements, the key the word at `0`. The copy at `8` in the frame is unaligned (`vmovups`), so the cuts ask nothing of the frame's alignment; the ancestor pivot stays in R13 across the partition.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

export QsL (rs0 frD pushW copyW pvA limF q8Of)

/-- The loop's registers: RSP and R12 the frame's base, `v`, `n`, the limit. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.r14, .var 20), (.rbx, .var 21), (.rbp, .var 22)]

/-- `v[4 (n / 8)]`'s address. -/
def vBOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .shl .W64 (q8Of n) (.lit 7))

/-- `v[7 (n / 8)]`'s address. -/
def vCOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .mul .W64 (q8Of n) (.lit 224))

/-- `v + 32`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 32)

/-- The element at the left count `k` (ghost 30), as the turn indexes it. -/
def leftA : Sym := .bin .add .W64 vb (.bin .shl .W64 (.var 30) (.lit 5))

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 (.var 30) (.lit 5))

/-- With the ancestor pivot. -/
def loopA : List (Reg64 × Sym) := loopR ++ [(.r13, .var 23)]

/-- The shape. -/
def sE : QsL.Shape where
  sz := 32
  ko := 0
  vBOf := vBOf
  vCOf := vCOf
  leftA := leftA
  cntA := cntA
  nSz := .bin .shl .W64 (.var 21) (.lit 5)
  cntOf := QsL.carryCnt
  c34 := .bin .add .W64 (.bin .shl .W64 (.var 21) (.lit 5)) (.lit (2 ^ 64 - 96))
  feV := .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 30) (.lit 1)) (.lit 5)) (.var 20)
  feN := .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 30) (.lit 1))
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
  mlR := loopA ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 32), (.rdx, .var 33), (.r11, .var 34),
    (.r8, .var 35)]
  meR := loopA ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 32), (.rsi, .var 33), (.r11, .var 34),
    (.r8, .var 35)]
  tlR := loopA ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 37), (.rdx, .var 33), (.r9, .var 38),
    (.r10, .var 39)]
  teR := loopA ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 37), (.rsi, .var 33), (.r9, .var 38),
    (.r10, .var 39)]
  fsR := loopA ++ [(.rsi, .var 30)]
  rqR := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  feR := loopR ++ [(.rax, .var 30)]
  mlW := pushW ++ copyW 4
  meW := pushW ++ copyW 4
  fsW := pushW

def entry : Cut2 := QsL.entry sE
def lp : Cut2 := QsL.lp sE
def m3 : Cut2 := QsL.m3 sE
def anC (b : Bool) : Cut2 := QsL.anC sE b
def an : Cut2 := anC false
def anB : Cut2 := anC true
def pl (r : Nat) (o : Int) : Cut2 := QsL.pl sE r o
def pl0 : Cut2 := pl 1 0
def pl1 : Cut2 := pl 1 32
def plA : Cut2 := pl 2 0
def pe (r : Nat) (o : Int) : Cut2 := QsL.pe sE r o
def pe0 : Cut2 := pe 1 0
def pe1 : Cut2 := pe 1 32
def peA : Cut2 := pe 2 0
def ml (b : Bool) : Cut2 := QsL.ml sE b
def mlS : Cut2 := ml true
def mlA : Cut2 := ml false
def me (b : Bool) : Cut2 := QsL.me sE b
def meS : Cut2 := me true
def meA : Cut2 := me false
def tl (b : Bool) : Cut2 := QsL.tl sE b
def tlS : Cut2 := tl true
def tlA : Cut2 := tl false
def te (b : Bool) : Cut2 := QsL.te sE b
def teS : Cut2 := te true
def teA : Cut2 := te false
def fs (b : Bool) : Cut2 := QsL.fs sE b
def fs0 : Cut2 := fs true
def fsA : Cut2 := fs false
def rq : Cut2 := QsL.rq sE
def fe (b : Bool) : Cut2 := QsL.fe sE b
def fe0 : Cut2 := fe true
def feA : Cut2 := fe false
def cuts : List Nat := QsL.cuts sE

end

end ProverAsm.Bus.X64.Sort.QsUE
