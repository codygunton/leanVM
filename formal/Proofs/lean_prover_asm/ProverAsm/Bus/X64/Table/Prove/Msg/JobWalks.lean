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
# A table's first active round, eight rows a half or more: the walks over the state's buffer and the job's words (1667 to 1795)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit ProverAsm.Runtime
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **Eight rows a half or more** (1667). Region 1 is the GOT slot of `posix_memalign`. Ghosts: 20 the half of the rows, 21 the width, 22 the address of the `Form`, 23 the columns. -/
def stateT : Cut2 where
  i := 1667
  ret := 1691
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rdi, .var 21), (.r13, .var 22), (.rbx, .ptr 0 712)]
  words := [fw 96 (.var 23), ⟨1, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 1)]
  bounds := frameBounds [(1184, 32), (1152, 32)]
  ro := [1]

/-- **Back from `posix_memalign`** (1691). Ghosts: 20 its answer, 21 the address that it stored, 22 the state's vectors, 23 the blocks of a half, 24 the width, 25 the address of the `Form`. -/
def stateBackT : Cut2 where
  i := 1691
  ret := 5570
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rbx, .ptr 0 712), (.r13, .var 25)]
  words := [fw 704 (.var 21), fw 432 (.var 22), fw 1720 (.var 23), fw 1304 (.var 24)]

/-- **The state's buffer is there** (1709). Ghosts: 20 the blocks of a half, 21 the width, 22 the state's vectors, 23 the buffer, 24 the address of the `Form`, 25 the slice of the columns, 26 their number, 27 and 28 the slice of the weights. -/
def jobT : Cut2 where
  i := 1709
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rdi, .var 21), (.rdx, .var 22), (.r8, .var 23), (.r13, .var 24), (.rbx, .ptr 0 712)]
  words := [fw 352 (.var 25), fw 96 (.var 26), fw 1024 (.var 27), fw 896 (.var 28)]

/-- **After a division** (`i`): RAX and RDX have the quotient and the remainder. Region 1 is the table of the machine's threads. Ghosts: 22 the vectors of a half, 23 those of a chunk, 24 the state's buffer, 25 RSI. -/
def divT (i : Nat) : Cut2 where
  i := i
  rs := [(17, 3848), (26, 20)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rdx, .var 21), (.rcx, .var 22), (.rdi, .var 23), (.r8, .var 24), (.rsi, .var 25), (.rbx, .ptr 0 712)]
  words := [⟨1, 16, 4, .lit 0⟩]
  labels := [(topologyLabel, 1)]
  ro := [1]

sym_walk wState := run code jumpTargets [1708, 5564] stateT.i stateT.S
sym_walk wStateBack := run code jumpTargets [1709] stateBackT.i stateBackT.S
sym_walk wJob := run code jumpTargets [1749, 1754, 5742, 5750] jobT.i jobT.S
sym_walk wDiv1 := run code jumpTargets [1765, 1770] 1750 (divT 1750).S
sym_walk wDiv1s := run code jumpTargets [1765, 1770] 1755 (divT 1755).S
sym_walk wDiv2 := run code jumpTargets [1795] 1766 (divT 1766).S
sym_walk wDiv2s := run code jumpTargets [1795] 1771 (divT 1771).S

end
end ProverAsm.Bus.X64.Table.Prove.Msg
