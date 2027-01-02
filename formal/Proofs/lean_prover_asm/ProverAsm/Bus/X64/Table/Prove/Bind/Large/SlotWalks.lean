module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The fold of a large table: the walks that allocate the workers' slots (4109 to 4160)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The slots are allocated** (4109). Region 1 is the table of the machine's threads, region 2 the GOT slot of `posix_memalign`. Ghosts: 21 and 22 its two counts, 23 the count of the tasks. -/
def slotT : Cut2 where
  i := 4109
  ret := 4129
  rs := [(17, 3848), (24, 20), (25, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20), (.r13, .var 23)]
  words := [⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .var 22⟩, ⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(topologyLabel, 1), (gotLabel "posix_memalign", 2)]
  ro := [1, 2]

/-- **Back from `posix_memalign`** (4129). Ghosts: 21 its answer, 22 the block, 23 the count of the tasks, 24 the bytes, 25 the threads. -/
def slotBackT : Cut2 where
  i := 4129
  ret := 5065
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.rbx, .var 20), (.rax, .var 21), (.r13, .var 23), (.r12, .var 24)]
  words := [fw 640 (.var 22), fw 192 (.var 25)]

sym_walk wSlot := run code jumpTargets [4145, 5059] slotT.i slotT.S
sym_walk wSlotBack := run code jumpTargets [4160] slotBackT.i slotBackT.S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
