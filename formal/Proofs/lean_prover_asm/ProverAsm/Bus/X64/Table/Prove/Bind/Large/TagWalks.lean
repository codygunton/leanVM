module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The fold of a large table: the walks that mark the slots empty and set `IN_TASK` (4160 to 4224 or 4338)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers that the fold keeps: the record's address, the tables' end, the count of the tasks, the slots. -/
abbrev keepF : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20), (.r13, .var 21), (.r14, .var 22)]

/-- **The choice of the loops** (4160). Ghosts: 23 RAX, the number of the threads; 24 and 25 its two parts. -/
def tagT : Cut2 where
  i := 4160
  rs := [(17, 3848)]
  regs := keepF ++ [(.rax, .var 23)]
  words := [fw 192 (.var 23), fw 480 (.var 24), fw 384 (.var 25)]

/-- **The loop that marks four slots a turn** (4180). Region 1 starts at the first of them. Ghosts: 23 what is left at the end, 24 the slots that the loop marks, 25 the marked ones. -/
def tag4T : Cut2 where
  i := 4180
  rs := [(17, 3848), (26, 2689)]
  regs := keepF ++ [(.rax, .var 23), (.rdx, .var 24), (.rcx, .var 25), (.rsi, .ptr 1 0)]
  words := []

/-- **The slots that are left** (4191). Ghosts: 23 their number, 24 the marked ones. -/
def tagRestT : Cut2 where
  i := 4191
  rs := [(17, 3848)]
  regs := keepF ++ [(.rax, .var 23), (.rcx, .var 24)]
  words := []

/-- **The loop that marks one slot a turn** (4196). Region 1 is its tag. Ghosts: 23 the bytes of the slots that are left, 24 the address of the first, 25 the bytes behind it. -/
def tag1T : Cut2 where
  i := 4196
  rs := [(17, 3848), (26, 1)]
  regs := keepF ++ [(.rax, .var 23), (.rcx, .var 24), (.rdx, .var 25)]
  words := []
  aliases := [(.bin .add .W64 (.var 24) (.var 25), 1, 0)]

/-- **The closures' environments are stored, and `IN_TASK` is set** (4201). Region 1 is `IN_TASK`, region 2 the table of the machine's threads. Ghosts: 23 the number of the threads, 24 and 25 its two parts. -/
def envT : Cut2 where
  i := 4201
  ret := 5651
  rs := [(17, 3848), (26, 1), (27, 20)]
  regs := keepF
  words := [fw 192 (.var 23), fw 88 (.ptr 1 0), ⟨1, 0, 1, .lit 0⟩, ⟨2, 16, 4, .lit 0⟩, ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩]
  labels := [(topologyLabel, 2)]
  ro := [2]

/-- **The thread does all tasks itself** (4338). -/
def aloneT : Cut2 where
  i := 4338
  ret := 4346
  rs := [(17, 3848)]
  regs := keepF
  words := []

sym_walk wTag := run code jumpTargets [4180, 4191, 4201] tagT.i tagT.S
sym_walk wTag4 := run code jumpTargets [4180, 4191, 4201] tag4T.i tag4T.S
sym_walk wTagRest := run code jumpTargets [4196] tagRestT.i tagRestT.S
sym_walk wTag1 := run code jumpTargets [4196, 4201] tag1T.i tag1T.S
sym_walk wEnv := run code jumpTargets [4224, 4338] envT.i envT.S
sym_walk wAlone := run code jumpTargets [4346] aloneT.i aloneT.S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
