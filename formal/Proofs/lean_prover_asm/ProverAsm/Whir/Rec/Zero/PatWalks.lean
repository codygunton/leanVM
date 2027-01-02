module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public meta import ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Heavy

/-!
# The walks between the rings' tables and the patterns' weights' job (x86-64)

From directive 1333 to 1397: the output is allocated by `__rust_alloc`, the closure and the chain of pointers are laid out, and the number of the tasks is a division, of 64 bits or of 32 (`atP3`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsP : List Nat := [1353, 1358, 1380, 1386, 1397, 8345, 8347]

/-- From the rings' tables (18 and 19 their number and buffer) to the call of `__rust_alloc`: 20 is the number of the patterns, 21 and 22 the logarithms of a lane's and of a block's length, 23 the bound of a capacity. -/
def atP1 : Cut2 where
  i := 1333
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 24)]
  words := [fw 400 (.var 18), fw 408 (.var 19), fw 1256 (.var 20), fw 208 (.var 21), fw 40 (.var 22), fw 536 (.var 23)]
  bounds := [alignFactAt 0 1512 16]
  ret := 1353

/-- After the call: RAX is the output, or 0; 19 is the number of the weights, 20 that of the patterns, 21 and 22 the words of `A`'s last row. -/
def atP2 : Cut2 where
  i := 1353
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r15, .var 19)]
  words := [fw 256 (.var 20), fw 280 (.var 21), fw 560 (.var 22)]

/-- After the division: RAX is the quotient, RDX the remainder. -/
def atP3 (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rdx, .var 19)]
  words := []

/-- The allocation was refused (directive 8347); R14 is the alignment. -/
def atPE : Cut2 where
  i := 8347
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit 8)]
  words := []
  ret := 8352

sym_walk wP1 := run code jtZ cutsP atP1.i atP1.S
sym_walk wP2 := run code jtZ cutsP atP2.i atP2.S
sym_walk wP3 := run code jtZ cutsP (atP3 1381).i (atP3 1381).S
sym_walk wP3b := run code jtZ cutsP (atP3 1387).i (atP3 1387).S
sym_walk wPE := run code jtZ cutsP atPE.i atPE.S

end

end ProverAsm.Whir.Rec.Zero
