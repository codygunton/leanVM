module

public import ProverAsm.Whir.Rec.Weights.DenseWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Weights.DenseWalks
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The dense expansion of the queries: the walks over its buffers' allocations (x86-64)

Directives 4743 to 5199 of the recursive prover: the buffers of the low tensors (zeroed), of the high tensors, of the normalization (zeroed) and of the tensor.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The inverses are made (directive 4743). -/
def atB : Cut2 where
  i := 4743
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 18), (.r12, .var 20)]
  words := [fw 168 (.var 19)]
  ret := 4773

/-- `__rust_alloc` returned the low tensors' buffer (directive 4773): RBX its bytes, R13 its words. -/
def atLo : Cut2 where
  i := 4773
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)]
  words := [⟨1, 0, 8, .label "memset"⟩]
  labels := [("memset@GOTPCREL", 1)]
  ret := 4793

/-- It is zeroed (directive 4793). -/
def atLz : Cut2 where
  i := 4793
  rs := [(17, 7832), (22, 8)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 19), (.rbx, .var 20), (.r13, .var 21)]
  words := [fw 600 (.var 23), fw 552 (.var 24)]
  aliases := [(.bin .add .W64 (.bin .add .W64 (.var 19) (.var 20)) (.lit 18446744073709551608), 1, 0)]

/-- The high tensors' room is next (directive 4797): RBP and R13 the low buffer's words, R14 the buffer. -/
def atHi : Cut2 where
  i := 4797
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 19), (.r13, .var 20), (.r15, .var 21)]
  words := [fw 160 (.var 22), fw 168 (.var 23), fw 16 (.var 24)]
  ret := 4821

/-- `__rust_alloc` returned the high tensors' buffer (directive 4821): R12 its words. -/
def atHa : Cut2 where
  i := 4821
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r12, .var 19)]
  words := []

/-- The normalization's room is next (directive 5070). -/
def atHr : Cut2 where
  i := 5070
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r12, .var 19)]
  words := [fw 160 (.var 20), fw 16 (.var 21)]
  ret := 5089

/-- `__rust_alloc` returned the normalization's buffer (directive 5089). -/
def atSa : Cut2 where
  i := 5089
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := [fw 160 (.var 20)]

/-- It is zeroed next (directive 5135): RBX its bytes. -/
def atSz : Cut2 where
  i := 5135
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := [fw 160 (.var 20), fw 72 (.var 21), ⟨1, 0, 8, .label "memset"⟩]
  labels := [("memset@GOTPCREL", 1)]
  ret := 5143

/-- All but its last word are zeroed (directive 5143), R14 the buffer. -/
def atSy : Cut2 where
  i := 5143
  rs := [(17, 7832), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r14, .var 19)]
  words := [fw 552 (.var 20)]
  aliases := [(.bin .add .W64 (.lit 18446744073709551608) (.bin .add .W64 (.var 18) (.var 19)), 1, 0)]

/-- For one variable there is one word (directive 5146). -/
def atSo : Cut2 where
  i := 5146
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 160 (.var 20), fw 72 (.ptr 1 0), fw 552 (.var 21)]

/-- The tensor's room is next (directive 5153): R15 the number of the low variables. -/
def atTe : Cut2 where
  i := 5153
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 18)]
  words := [fw 16 (.var 19)]
  ret := 5167

/-- `__rust_alloc` returned the tensor's buffer (directive 5167). -/
def atTa : Cut2 where
  i := 5167
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r15, .var 19)]
  words := [fw 168 (.var 20), fw 200 (.var 21), fw 160 (.var 22), fw 120 (.var 23)]

def atX1 : Cut2 where
  i := 7798
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit 8)]
  words := []
  ret := 7802

def atX2 : Cut2 where
  i := 7934
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 7938

def atX3 : Cut2 where
  i := 8324
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 8328

def atX4 : Cut2 where
  i := 8362
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 8366

sym_walk wB := run code jtD cutsD atB.i atB.S
sym_walk wLo := run code jtD cutsD atLo.i atLo.S
sym_walk wLz := run code jtD cutsD atLz.i atLz.S
sym_walk wHi := run code jtD cutsD atHi.i atHi.S
sym_walk wHa := run code jtD cutsD atHa.i atHa.S
sym_walk wHr := run code jtD cutsD atHr.i atHr.S
sym_walk wSa := run code jtD cutsD atSa.i atSa.S
sym_walk wSz := run code jtD cutsD atSz.i atSz.S
sym_walk wSy := run code jtD cutsD atSy.i atSy.S
sym_walk wSo := run code jtD cutsD atSo.i atSo.S
sym_walk wTe := run code jtD cutsD atTe.i atTe.S
sym_walk wTa := run code jtD cutsD atTa.i atTa.S
sym_walk wX1 := run code jtD cutsD atX1.i atX1.S
sym_walk wX2 := run code jtD cutsD atX2.i atX2.S
sym_walk wX3 := run code jtD cutsD atX3.i atX3.S
sym_walk wX4 := run code jtD cutsD atX4.i atX4.S

end

end ProverAsm.Whir.Rec.Weights
