module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# A table's first active round, eight rows a half or more: the walks over the workers' slots, to the choice of the dispatch (1795 to 2230 or 2343)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **The job's words are written** (1795). Region 1 is the table of the machine's threads, region 2 the GOT slot of `posix_memalign`. Ghosts: 21 and 22 the two counts of threads, 23 the table's record. -/
def slotT : Cut2 where
  i := 1795
  ret := 1814
  rs := [(17, 3848), (19, 20), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 1256 (.var 23), ⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .var 22⟩, ⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(topologyLabel, 1), (gotLabel "posix_memalign", 2)]
  ro := [1, 2]

/-- **Back from `posix_memalign`** (1814). Ghosts: 20 its answer, 21 the address that it stored, 22 and 23 the two counts of threads, 24 the bytes, 25 the table's record. -/
def slotBackT : Cut2 where
  i := 1814
  ret := 5585
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.r13, .var 22), (.r15, .var 23), (.rbx, .var 25)]
  words := [fw 640 (.var 21), fw 352 (.var 24)]

/-- **The slots are allocated** (2163). Ghosts: 20 the threads, 21 the slots. -/
def fillT : Cut2 where
  i := 2163
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 20), (.r13, .var 22), (.r15, .var 23)]
  words := [fw 96 (.var 20), fw 520 (.var 21)]

/-- **The loop that empties four slots** (2179). Region 1 is these four. Ghosts: 20 the slots before them, 21 the bound, 22 the threads modulo four, 23 the slots. -/
def fourT : Cut2 where
  i := 2179
  rs := [(17, 3848), (19, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rsi, .ptr 1 0), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22)]
  words := [fw 520 (.var 23)]

/-- **The loop that empties one slot** (2197). Region 1 is the slot. Ghosts: 20 the first of the loop's slots, 21 the offset, 22 the bound. -/
def oneT : Cut2 where
  i := 2197
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22)]
  words := []
  aliases := [(.bin .add .W64 (.var 20) (.var 21), 1, 0)]

/-- **All slots are empty** (2203). Region 1 is `IN_TASK`, region 2 the table of the machine's threads. Ghosts: 21 the threads, 22 the slots, 23 the count of the tasks, 24 and 25 the two counts of threads. -/
def envT : Cut2 where
  i := 2203
  rs := [(17, 3848), (19, 1), (20, 20)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 1248 (.var 21), fw 520 (.var 22), fw 96 (.var 21), fw 88 (.ptr 1 0), fw 32 (.var 23), ⟨1, 0, 1, .lit 0⟩, ⟨2, 16, 4, .lit 0⟩, ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩]
  labels := [(topologyLabel, 2)]
  ro := [2]

sym_walk wSlot := run code jumpTargets [2148, 5578] slotT.i slotT.S
sym_walk wSlotBack := run code jumpTargets [2163] slotBackT.i slotBackT.S
sym_walk wFill := run code jumpTargets [2179, 2197, 2203] fillT.i fillT.S
sym_walk wFour := run code jumpTargets [2179, 2197, 2203] fourT.i fourT.S
sym_walk wOne := run code jumpTargets [2197, 2203] oneT.i oneT.S
sym_walk wEnv := run code jumpTargets [2230, 2343, 2821, 5759] envT.i envT.S

end

end ProverAsm.Bus.X64.Table.Prove.Msg
