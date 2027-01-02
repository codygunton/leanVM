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
# The round's scalars are sent, its challenge drawn and stored (3366 to 3402): the walks

Ghost 17 of a template is the frame's start, 18 is RBP. Ghosts 50 to 52 are the limbs of `zeta[m]`, which the code keeps in registers.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **Back from `add_scalar`**, before another call. Region 1 is the `ProverState`. -/
def nextT (i : Nat) : Cut2 where
  i := i
  ret := i + 3
  rs := [(17, 3848), (19, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 0), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52)]
  words := []

/-- **All are sent**: no challenge waits, so the code draws one by `duplex`. -/
def tagT : Cut2 where
  i := 3372
  ret := 3387
  rs := [(17, 3848), (19, 288)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 0), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52)]
  words := [⟨1, 0, 8, .lit 0⟩]

/-- **The challenge is drawn**, its limbs the ghosts 62 to 64. Region 1 is its place in the point. Ghosts: 60 three times the variable, 61 the point's address. -/
def drawT : Cut2 where
  i := 3387
  rs := [(17, 3848), (27, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52)]
  words := [fw 576 (.var 60), fw 312 (.var 61), fw 448 (.var 62), fw 456 (.var 63), fw 464 (.var 64)]
  bounds := frameBounds [(448, 16), (2272, 16)]
  aliases := [(.bin .add .W64 (.var 61) (.bin .mul .W64 (.var 60) (.lit 8)), 1, 0)]

sym_walk wNext1 := run code jumpTargets [3369] (nextT 3366).i (nextT 3366).S
sym_walk wNext2 := run code jumpTargets [3372] (nextT 3369).i (nextT 3369).S
sym_walk wTag := run code jumpTargets [3376, 3387] tagT.i tagT.S
sym_walk wDraw := run code jumpTargets [3402] drawT.i drawT.S

end

end ProverAsm.Bus.X64.Table.Prove.Mix
