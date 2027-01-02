module

public import ProverAsm.Whir.Rec.Weights.DenseWalks
public import ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Weights.DenseWalks
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The dense expansion of the queries: the walks around its two dispatches (x86-64)

From the tensors of all queries (directive 5434) the code takes the buffer of the packed weights, publishes the job that fills it or calls its trampoline itself, takes the buffer of the outputs, and does the same with the job of the
outputs, to directive 6229, where the buffers are freed.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Commit (topoW topoL)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtV : List (Nat × Nat) := [(5445, 8438), (5447, 5888), (5455, 8440), (5458, 5890), (5459, 8440), (5904, 9223), (5911, 5917), (5916, 5922), (5933, 9226), (5938, 7251), (5941, 6049), (5945, 6049), (6051, 6056), (6067, 9182), (6073, 9184),
  (6101, 9237), (6106, 7254), (6113, 6221), (6117, 6221)]

def cutsV : List Nat := [5890, 5914, 5920, 5946, 6049, 6056, 6059, 6099, 6118, 6221, 6226, 6229, 7251, 7254, 8438, 8440, 9182, 9184, 9223, 9226, 9237]

/-- The tensors are made (directive 5434). -/
def rA0 : Cut2 where
  i := 5434
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 456 (.var 19), fw 440 (.var 20), ⟨1, 0, 8, .label "posix_memalign"⟩]
  labels := [("posix_memalign@GOTPCREL", 1)]
  ret := 5454

/-- `posix_memalign` returned (directive 5454). -/
def rA1 : Cut2 where
  i := 5454
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := [fw 3136 (.var 19)]

/-- It had no memory (directive 8440). -/
def rAR : Cut2 where
  i := 8440
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 64)]
  words := []
  ret := 8444

/-- The closure's words are next (directive 5890): RBP the buffer, R15 the groups of eight queries, R12 the packs. -/
def rA2 : Cut2 where
  i := 5890
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20)]
  words := [fw 40 (.var 21), fw 168 (.var 22)]

/-- The number of the chunks is RAX (directive 5921), the rest RDX. -/
def rA3 : Cut2 where
  i := 5921
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rdx, .var 19)]
  words := [fw 8 (.ptr 2 0), ⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]

/-- **One claim for all** (directive 6049): R14 the chunks. -/
def rA4 : Cut2 where
  i := 6049
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := []
  ret := 6056

/-- `IN_TASK` is cleared (directives 6056 and 6226). -/
def rX (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (31, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 8 (.ptr 1 0)]

/-- The room of the outputs is next (directive 6059). -/
def rB0 : Cut2 where
  i := 6059
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.rbp, .var 19)]
  words := [fw 600 (.var 20)]
  ret := 6072

/-- `__rust_alloc` returned the outputs' buffer (directive 6072): R15 the logarithm of their number. -/
def rB1 : Cut2 where
  i := 6072
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r15, .var 19)]
  words := [fw 552 (.var 20)]

/-- It had no memory (directive 9184). -/
def rBR : Cut2 where
  i := 9184
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 9188

/-- The closure's words of the second job are stored (directive 6099): RBX the logarithm of a chunk's width. -/
def rB2 : Cut2 where
  i := 6099
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18)]
  words := [fw 848 (.var 19), fw 8 (.ptr 2 0), ⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]

/-- **One claim for all** (directive 6221): RBX the chunks. -/
def rB3 : Cut2 where
  i := 6221
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20)]
  words := []
  ret := 6226

sym_walk vA0 := run code jtV cutsV rA0.i rA0.S
sym_walk vA1 := run code jtV cutsV rA1.i rA1.S
sym_walk vAR := run code jtV (8438 :: cutsV) rAR.i rAR.S
sym_walk vA2 := run code jtV cutsV rA2.i rA2.S
sym_walk vA3 := run code jtV cutsV rA3.i rA3.S
sym_walk vA4 := run code jtV cutsV rA4.i rA4.S
sym_walk vXa := run code jtV cutsV (rX 6056).i (rX 6056).S
sym_walk vXb := run code jtV cutsV (rX 6226).i (rX 6226).S
sym_walk vB0 := run code jtV cutsV rB0.i rB0.S
sym_walk vB1 := run code jtV cutsV rB1.i rB1.S
sym_walk vBR := run code jtV cutsV rBR.i rBR.S
sym_walk vB2 := run code jtV cutsV rB2.i rB2.S
sym_walk vB3 := run code jtV cutsV rB3.i rB3.S

end

end ProverAsm.Whir.Rec.Weights
