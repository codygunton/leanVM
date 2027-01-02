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
# The values of a table's columns (5090 to 5302): the walks

Ghost 17 of a template is the frame's start, 18 is RBP. 21 is the table's index, 22 the tables' address, 23 the number of rounds.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Runtime ProverAsm.Statement

set_option Elab.async false

@[expose] public section

/-- The registers that the body keeps over the table: its index, the tables, the number of rounds. -/
abbrev keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23)]

/-- **The head of the loop.** Region 1 is the table's record, region 2 the GOT slot of `malloc`. Ghosts: 24 the point, 25 the table's height, 26 the number of its columns, 27 their slice. -/
def headT : Cut2 where
  i := 5090
  ret := 5113
  rs := [(17, 3848), (19, 224), (20, 8)]
  regs := keepR
  words := [fw 312 (.var 24), fw 1904 (.lit 384307168202282325), ⟨1, 192, 8, .var 25⟩, ⟨1, 184, 8, .var 26⟩, ⟨1, 176, 8, .var 27⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 21) (.lit 224)), 1, 0), (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 224)) (.var 22), 1, 0)]
  ro := [1, 2]

/-- **Back from `malloc`**, the values' buffer in RAX (ghost 20). Region 1 is `IN_TASK`. Ghosts: 24 the buffer's bytes, 26 the number of columns. -/
def bufT : Cut2 where
  i := 5113
  rs := [(17, 3848), (19, 1)]
  regs := keepR ++ [(.r12, .var 24), (.rax, .var 20)]
  words := [fw 256 (.var 26), fw 32 (.ptr 1 0), ⟨1, 0, 1, .lit 0⟩]
  ro := [1]

/-- **The buffer was refused.** -/
def nullT : Cut2 where
  i := 5827
  ret := 5520
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r12, .var 24)]
  words := []

/-- **Before the store to `IN_TASK`**, region 1. Region 2 is `TOPOLOGY`. Ghosts: 24 the buffer's bytes, 25 the buffer, 26 the number of columns, 27 and 28 the two counts of `TOPOLOGY`. -/
def taskT : Cut2 where
  i := 5135
  rs := [(17, 3848), (19, 1), (20, 20)]
  regs := keepR ++ [(.r12, .var 24), (.r14, .var 25), (.rax, .ptr 1 0)]
  words := [fw 256 (.var 26), ⟨2, 16, 4, .lit 0⟩, ⟨2, 0, 8, .var 27⟩, ⟨2, 8, 8, .var 28⟩]
  labels := [(topologyLabel, 2)]
  ro := [2]

/-- **After the dispatch.** -/
def dispT : Cut2 where
  i := 5258
  rs := [(17, 3848), (19, 1)]
  regs := keepR ++ [(.r12, .var 24), (.rax, .ptr 1 0)]
  words := [fw 256 (.var 26), fw 96 (.var 25)]

/-- **The thread does the work itself.** -/
def serT : Cut2 where
  i := 5264
  rs := [(17, 3848)]
  regs := keepR ++ [(.r12, .var 24)]
  words := [fw 256 (.var 26), fw 1488 (.ptr 0 1544)]

/-- **The head of its loop**, at column `j` (ghost 27). Region 1 is the column's entry of the slice: its words, ghost 28, and their number, ghost 29. Ghosts: 20 and 30 the offsets `16 j` and `24 j`, 25 the buffer,
26 the number of columns, 31 the slice, 32 the point, 33 the height. -/
def loopT : Cut2 where
  i := 5274
  ret := 5288
  rs := [(17, 3848), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.rcx, .ptr 0 1544), (.r14, .var 27), (.r15, .var 20), (.r12, .var 30)]
  words := [fw 1536 (.ptr 0 648), fw 1544 (.ptr 0 712), fw 640 (.var 25), fw 704 (.var 31), fw 712 (.var 26), fw 720 (.var 32), fw 728 (.var 33), ⟨1, 0, 8, .var 28⟩, ⟨1, 8, 8, .var 29⟩]
  aliases := [(.bin .add .W64 (.var 31) (.var 20), 1, 0)]
  ro := [1]

/-- **Back from `mle_eval`**, its three words (ghosts 31, 32, 33) in the frame. Region 1 is the value's place in the buffer. -/
def backT : Cut2 where
  i := 5288
  rs := [(17, 3848), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.rbx, .var 25), (.r14, .var 27), (.r15, .var 20), (.r12, .var 30)]
  words := [fw 256 (.var 26), fw 384 (.ptr 0 1544), fw 1152 (.var 31), fw 1160 (.var 32), fw 1168 (.var 33)]
  aliases := [(.bin .add .W64 (.var 25) (.var 30), 1, 0)]

/-- **The thread's loop is over.** -/
def serEndT : Cut2 where
  i := 5298
  rs := [(17, 3848), (19, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21)]
  words := [fw 32 (.ptr 1 0), fw 96 (.var 25), fw 192 (.var 24)]

sym_walk wHead := run code jumpTargets [5120, 5515, 5655] headT.i headT.S
sym_walk wBuf := run code jumpTargets [5135, 5692, 5827] bufT.i bufT.S
sym_walk wNull := run code jumpTargets [] nullT.i nullT.S
sym_walk wTask := run code jumpTargets [5147, 5264, 5430] taskT.i taskT.S
sym_walk wDisp := run code jumpTargets [5302, 5392] dispT.i dispT.S
sym_walk wSer := run code jumpTargets [5274, 5389] serT.i serT.S
sym_walk wLoop := run code jumpTargets [5810] loopT.i loopT.S
sym_walk wBack := run code jumpTargets [5274, 5298] backT.i backT.S
sym_walk wSerEnd := run code jumpTargets [5302] serEndT.i serEndT.S

end

end ProverAsm.Bus.X64.Table.Prove.Evals
