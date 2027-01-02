module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The loop that binds the challenge: the walks around a fold (3553 to 3577, 3785 or 3853; 4135 to 3495)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Field.Powers (xr)
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **Is the next round's coordinate zero** (3553)? Region 1 is that coordinate, its limbs the ghosts 22 to 24. 21 is the address of the coordinate behind it, 25 what R13 had. -/
def oneT : Cut2 where
  i := 3553
  rs := [(17, 3848), (26, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20), (.r13, .var 25)]
  words := [fw 536 (.ptr 1 24), ⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩]
  ro := [1]

/-- **The challenge is copied, and the height chooses the fold** (3562). Region 1 is the table's record. Ghosts: 21 the weights, 22 their number, 23 to 25 the challenge, 26 the state's capacity, 27 the round's variable, 28 R13. -/
def copyT : Cut2 where
  i := 3562
  rs := [(17, 3848), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .ptr 1 0), (.r12, .var 20), (.r13, .var 28)]
  words := [fw 1288 (.var 21), fw 1296 (.var 22), fw 448 (.var 23), fw 456 (.var 24), fw 464 (.var 25), ⟨1, 152, 8, .var 26⟩, fw 1944 (.var 27)]
  bounds := frameBounds [(448, 16), (976, 16)]
  ro := [1]

/-- **The message goes to the record** (4560). Region 1 is the record. Ghosts: 21 to 26 the message's words. -/
def storeT : Cut2 where
  i := 4560
  rs := [(17, 3848), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .ptr 1 0), (.r12, .var 20)]
  words := [fw 1152 (.var 21), fw 1160 (.var 22), fw 1168 (.var 23), fw 1176 (.var 24), fw 1184 (.var 25), fw 1192 (.var 26)]

/-- **`message_small` is called** (4135), in the wider area of `BodyKit.Pushed`: region 0 starts 64 bytes lower. Ghosts: 21 `at_one`, 22 the half of the rows, 23 to 26 the arguments in registers. -/
def smallT : Cut2 where
  i := 4135
  ret := 4143
  rs := [(17, 3912)]
  regs := [(.rsp, .ptr 0 72), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20), (.r13, .var 21), (.rdx, .var 23), (.rcx, .var 24), (.r8, .var 25), (.r9, .var 26)]
  words := [fw 2240 (.var 22)]

/-- **Back from it** (4143), with the two arguments still on the stack. -/
def smallBackT : Cut2 where
  i := 4143
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 (-8)), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20)]
  words := []

sym_walk wOne := run code jumpTargets [3562] oneT.i oneT.S
sym_walk wCopy := run code jumpTargets [3577, 3785, 3853, 5609] copyT.i copyT.S
sym_walk wStore := run code jumpTargets [3495] storeT.i storeT.S
sym_walk wSmall := run code jumpTargets [] smallT.i smallT.S
sym_walk wSmallBack := run code jumpTargets [4560] smallBackT.i smallBackT.S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
