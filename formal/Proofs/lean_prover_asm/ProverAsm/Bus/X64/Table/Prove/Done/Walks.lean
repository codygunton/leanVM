module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.BodyKit.Leave
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.BodyKit.Leave
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The end (5523 to the return): the walks

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Done

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The six claims are built.** Region 1 is the result, 2 the GOT slot of `free`. Ghosts: 21 the claims' buffer, 22 the capacity of the point, 23 its address. -/
def doneT : Cut2 where
  i := 5523
  ret := 5533
  rs := [(17, 3848), (19, 24), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 21), (.rcx, .lit 6)]
  words := [fw 1936 (.ptr 1 0), fw 1264 (.var 22), fw 312 (.var 23), ⟨2, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 2)]
  ro := [2]

/-- **The point is freed.** Region 1 is the GOT slot of `free`. Ghosts: 20 the capacity of the weights, 21 their address. -/
def eqrT : Cut2 where
  i := 5533
  ret := 5539
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 1280 (.var 20), fw 1288 (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ro := [1]

/-- **The weights are freed**: the drop of the tables is next. -/
def dropT : Cut2 where
  i := 5539
  ret := 5543
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := []

sym_walk wDone := run code jumpTargets [5533] doneT.i doneT.S
sym_walk wEqr := run code jumpTargets [5539] eqrT.i eqrT.S
sym_walk wDrop := run code jumpTargets [5543] dropT.i dropT.S
sym_walk wRet := run code jumpTargets [] (leaveT 5543).i (leaveT 5543).S

end

end ProverAsm.Bus.X64.Table.Prove.Done
