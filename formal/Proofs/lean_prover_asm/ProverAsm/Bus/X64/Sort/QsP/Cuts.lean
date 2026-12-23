module

public import ProverAsm.Bus.X64.Sort.QsL.Cuts
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure1Closure05

/-!
# `quicksort<(usize, Placement)>`'s cuts

`quicksort(v, len, ancestor_pivot, limit)` for `split_stack`'s `order.sort_unstable_by_key(|(_, p)| p.index)`, as the
ingested code `ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.code`: the shape `sP` of `QsL`'s cuts, 24-byte
elements, the key the word at `16`. The copy at `8` in the frame is 16-aligned (`vmovaps`, `bd0`); the ancestor pivot
is saved at `40` across the partition (`ancW`), R13 holding the element at the count.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

export QsL (rs0 frD pushW copyW pvA limF q8Of)

/-- The frame's base is 16-aligned (RSP 8 past a multiple of 16 at the entry, 88 bytes below): the copy's
`vmovaps`. -/
def bd0 : List (Sym × Nat) := [alignFactAt 0 8 16]

/-- With the ancestor pivot saved at `32(%rsp)`. -/
def ancW : List Write := pushW ++ [⟨0, 40, 8, .var 23⟩]

/-- The loop's registers: RSP and R12 the frame's base, `v`, `n`, the limit. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.r14, .var 20), (.rbx, .var 21), (.rbp, .var 22)]

/-- `3 x`, as `lea (x, x, 2)` computes it. -/
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- `v[4 (n / 8)]`'s address. -/
def vBOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .shl .W64 (x3 (q8Of n)) (.lit 5))

/-- `v[7 (n / 8)]`'s address. -/
def vCOf (v n : Sym) : Sym := .bin .add .W64 v (.bin .mul .W64 (q8Of n) (.lit 168))

/-- `v + 24`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 24)

/-- The element at the left count `k` (ghost 30), as the turn indexes it. -/
def leftA : Sym := .bin .add .W64 vb (.bin .mul .W64 (x3 (.var 30)) (.lit 8))

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 (x3 (.var 30)) (.lit 8))

/-- The shape. -/
def sP : QsL.Shape where
  sz := 24
  ko := 16
  vBOf := vBOf
  vCOf := vCOf
  leftA := leftA
  cntA := cntA
  nSz := .bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))
  cntOf
    | false, x => .bin .add .W64 (.var 30) (.ite (.cmp .ult .W64 x (.var 33)) (.lit 1) (.lit 0))
    | true, x => .bin .sub .W64 (.bin .sub .W64 (.var 30) (.lit (2 ^ 64 - 1))) (.ite (.cmp .ult .W64 (.var 33) x) (.lit 1) (.lit 0))
  bounds := bd0
  iLp := 50
  iM3 := 86
  iAn := 90
  iPl := 94
  iPe := 193
  iMl := 124
  iMe := 223
  iTl := 148
  iTe := 247
  iFs := 163
  iRq := 188
  iFe := 29
  lpR := loopR ++ [(.r13, .var 23)]
  m3R := loopR ++ [(.r13, .var 23), (.rax, .var 28)]
  anR := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  plR := loopR ++ [(.r13, .var 23), (.rax, .var 24)]
  mlR := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 32), (.rdx, .var 33), (.r11, .var 34),
    (.r10, .var 35)]
  meR := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 32), (.rsi, .var 33), (.r11, .var 34),
    (.r10, .var 35)]
  tlR := loopR ++ [(.rax, vb), (.rsi, .var 30), (.rcx, .var 44), (.rdi, .var 37), (.rdx, .var 33), (.r8, .var 38),
    (.r9, .var 39)]
  teR := loopR ++ [(.rcx, vb), (.rax, .var 30), (.rdx, .var 44), (.rdi, .var 37), (.rsi, .var 33), (.r8, .var 38),
    (.r9, .var 39)]
  fsR := loopR ++ [(.rsi, .var 30)]
  rqR := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  feR := loopR ++ [(.rax, .var 30)]
  mlW := ancW ++ copyW 3
  meW := pushW ++ copyW 3
  fsW := ancW

def entry : Cut2 := QsL.entry sP
def lp : Cut2 := QsL.lp sP
def m3 : Cut2 := QsL.m3 sP
def anC (b : Bool) : Cut2 := QsL.anC sP b
def an : Cut2 := anC false
def anB : Cut2 := anC true
def pl (r : Nat) (o : Int) : Cut2 := QsL.pl sP r o
def pl0 : Cut2 := pl 1 0
def pl1 : Cut2 := pl 1 24
def plA : Cut2 := pl 2 0
def pe (r : Nat) (o : Int) : Cut2 := QsL.pe sP r o
def pe0 : Cut2 := pe 1 0
def pe1 : Cut2 := pe 1 24
def peA : Cut2 := pe 2 0
def ml (b : Bool) : Cut2 := QsL.ml sP b
def mlS : Cut2 := ml true
def mlA : Cut2 := ml false
def me (b : Bool) : Cut2 := QsL.me sP b
def meS : Cut2 := me true
def meA : Cut2 := me false
def tl (b : Bool) : Cut2 := QsL.tl sP b
def tlS : Cut2 := tl true
def tlA : Cut2 := tl false
def te (b : Bool) : Cut2 := QsL.te sP b
def teS : Cut2 := te true
def teA : Cut2 := te false
def fs (b : Bool) : Cut2 := QsL.fs sP b
def fs0 : Cut2 := fs true
def fsA : Cut2 := fs false
def rq : Cut2 := QsL.rq sP
def fe (b : Bool) : Cut2 := QsL.fe sP b
def fe0 : Cut2 := fe true
def feA : Cut2 := fe false
def cuts : List Nat := QsL.cuts sP

end

end ProverAsm.Bus.X64.Sort.QsP
