module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# After the rounds (5066 to 5090): the walks

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Final

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **All rounds are done.** Ghosts: 19 the number of rounds, 20 the tables' address. Region 1 is the GOT slot of `malloc`. -/
def finalT : Cut2 where
  i := 5066
  ret := 5078
  rs := [(17, 3848), (21, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19)]
  words := [fw 1360 (.lit 6), fw 1352 (.var 20), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]

/-- **Back from `malloc`**, the buffer of the claims in RAX (ghost 21). -/
def bufT : Cut2 where
  i := 5078
  ret := 5083
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r15, .var 20), (.rax, .var 21), (.r14, .lit 288)]
  words := []

/-- **The buffer was refused.** -/
def nullT : Cut2 where
  i := 5822
  ret := 5826
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := []

/-- **Back from `__tls_get_addr`**, the thread's block in RAX (ghost 21). Ghosts: 22 the transcript's address, 23 the buffer. -/
def tlsT : Cut2 where
  i := 5083
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r15, .var 20), (.rax, .var 21)]
  words := [fw 440 (.var 22), fw 224 (.var 23)]

sym_walk wFinal := run code jumpTargets [5090, 5523] finalT.i finalT.S
sym_walk wBuf := run code jumpTargets [5090, 5822] bufT.i bufT.S
sym_walk wNull := run code jumpTargets [5090] nullT.i nullT.S
sym_walk wTls := run code jumpTargets [5090] tlsT.i tlsT.S

end

end ProverAsm.Bus.X64.Table.Prove.Final
