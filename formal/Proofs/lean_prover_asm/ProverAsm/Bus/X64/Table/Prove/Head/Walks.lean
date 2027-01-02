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
# The head of a round (1303 to 1331): the walk

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The head of a round.** Ghosts: 19 the number of rounds, 20 the rounds done, 21 the address of the bus's point, 22 its length, 23 the tables' address, 24 the high limb of the claim, 25 that of the challenges' product. -/
def headT : Cut2 where
  i := 1303
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 20), (.rbx, .var 19), (.rcx, .lit 1), (.r15, .var 25), (.rax, .var 24)]
  words := [fw 1352 (.var 23), fw 1360 (.lit 6), fw 1712 (.var 21), fw 672 (.var 22)]
  bounds := frameBounds [(1664, 16)]

sym_walk wHead := run code jumpTargets [1331, 2918] headT.i headT.S

end

end ProverAsm.Bus.X64.Table.Prove.Head
