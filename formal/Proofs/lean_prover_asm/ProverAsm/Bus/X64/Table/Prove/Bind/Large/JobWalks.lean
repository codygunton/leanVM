module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The fold of a large table: the walks that write the job's words (3785 to 4109)

The code divides three times, by `div` of 64 or of 32 bits, and the executor does not follow a `div`: a walk ends at each, and another begins after it (`divT`).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The job's words are written** (3785). Region 1 is the table's record. Ghosts: 21 the form's groups, 22 the blocks of a quarter, 23 twice that, 24 to 26 the challenge, 27 the state's length, 28 its address, 29 the
weights, 30 their number, 31 what R13 has. -/
def jobT : Cut2 where
  i := 3785
  ret := 5634
  rs := [(17, 3848), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .ptr 1 0), (.r12, .var 20), (.r8, .var 29), (.r9, .var 30), (.r13, .var 31)]
  words := [⟨1, 96, 8, .var 21⟩, fw 2240 (.var 22), fw 2208 (.var 23), fw 976 (.var 24), fw 984 (.var 25), fw 992 (.var 26), ⟨1, 168, 8, .var 27⟩, ⟨1, 160, 8, .var 28⟩]
  bounds := frameBounds [(704, 32), (736, 32), (768, 32), (800, 32), (832, 32), (864, 32)]
  ro := [1]

/-- **After a division** (`i`): RAX and RDX have the quotient and the remainder. Region 1 is the table of the machine's threads. -/
def divT (i : Nat) : Cut2 where
  i := i
  rs := [(17, 3848), (28, 20)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20), (.rax, .var 21), (.rdx, .var 22), (.rcx, .var 23), (.rsi, .var 24), (.r10, .var 25), (.rdi, .var 26)]
  words := [⟨1, 16, 4, .lit 0⟩]
  labels := [(topologyLabel, 1)]
  ro := [1]

sym_walk wJob := run code jumpTargets [3850, 4054] jobT.i jobT.S
sym_walk wDiv1 := run code jumpTargets [4065, 4071] 3851 (divT 3851).S
sym_walk wDiv1s := run code jumpTargets [4065, 4071] 4055 (divT 4055).S
sym_walk wDiv2 := run code jumpTargets [4084, 4090] 4066 (divT 4066).S
sym_walk wDiv2s := run code jumpTargets [4084, 4090] 4072 (divT 4072).S
sym_walk wDiv3 := run code jumpTargets [4109] 4085 (divT 4085).S
sym_walk wDiv3s := run code jumpTargets [4109] 4091 (divT 4091).S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
