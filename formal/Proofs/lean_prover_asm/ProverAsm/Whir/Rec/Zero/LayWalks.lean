module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public meta import ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Heavy

/-!
# The walks between the patterns' weights and the lifted weight's job (x86-64)

From directive 1533 to 1593: the output is allocated, the closure and the chain of pointers are laid out, and the number of the tasks is a division.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsL : List Nat := [1546, 1577, 1583, 1593, 8353, 8404, 9123]

/-- From the patterns' weights to the call of `malloc`: RBP is their buffer, R15 their number; 19 the block's logarithm. -/
def atL1 : Cut2 where
  i := 1533
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 20), (.r15, .var 21)]
  words := [fw 208 (.var 19), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  ret := 1546

/-- After the call: RAX is the output, or 0; 19 is the block's logarithm, 20 the words in a chunk. -/
def atL2 : Cut2 where
  i := 1546
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r14, .var 19)]
  words := [fw 336 (.var 20)]

/-- After a division: RAX is the quotient, RDX the remainder, RSI the closure's address. -/
def atL3 (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rdx, .var 19), (.rsi, .ptr 0 144)]
  words := []

/-- The allocation was refused (directive 9123). -/
def atLE : Cut2 where
  i := 9123
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 8359

sym_walk wL1 := run code jtZ cutsL atL1.i atL1.S
sym_walk wL2 := run code jtZ cutsL atL2.i atL2.S

sym_walk wL3b := run code jtZ cutsL (atL3 1584).i (atL3 1584).S
sym_walk wLE := run code [(9125, 8355)] cutsL atLE.i atLE.S

end

end ProverAsm.Whir.Rec.Zero
