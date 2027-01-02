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
# The challenge's limbs are spread (3402 to 3499): the walk

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Spread

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The challenge is drawn.** Ghosts: 19 to 21 the limbs of `zeta[m]`, 22 the tables' address, 23 to 25 the limbs 2, 1, 0 of the challenge, 26 the half `2 ^ m`. -/
def drawnT : Cut2 where
  i := 3402
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20), (.rbx, .var 21)]
  words := [fw 1360 (.lit 6), fw 1352 (.var 22), fw 1632 (.var 23), fw 1952 (.var 24), fw 1824 (.var 25), fw 152 (.var 26)]
  bounds := frameBounds [(1760, 16), (1376, 16), (1728, 16)]

sym_walk wDrawn := run code jumpTargets [3499, 4697] drawnT.i drawnT.S

end

end ProverAsm.Bus.X64.Table.Prove.Spread
