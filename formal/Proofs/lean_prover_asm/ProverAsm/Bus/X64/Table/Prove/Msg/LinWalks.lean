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
# A table's first active round: the walks up to the splat of its linear part (1444 to 1506 or 1521)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **A table without a state** (1444). Region 1 is its record, region 2 the GOT slot of `posix_memalign`. Ghosts: 20 the tables' end, 21 the next table, 31 to 33 the round's coordinate, 34 and 35 the weights and their number,
36 to 40 as in `tabT`; 22 the half of the rows, 23 and 24 the slice of the columns, 25 and 26 the linear part's buffer and length. -/
def freshT : Cut2 where
  i := 1444
  ret := 1483
  rs := [(17, 3848), (19, 224), (27, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 21), (.r12, .var 20), (.rbx, .ptr 1 0), (.r13, .ptr 1 0), (.rdi, .var 34), (.rsi, .var 35), (.rax, .var 32), (.rcx, .var 33), (.r15, .var 36)]
  vregs := [(.mm0, eight (.var 39) (.var 40) 41), (.mm1, eight (.var 37) (.var 38) 47), (.mm2, eight (.var 31) (.var 32) 53)]
  words := [fw 152 (.var 22), ⟨1, 176, 8, .var 23⟩, ⟨1, 184, 8, .var 24⟩, ⟨1, 64, 8, .var 25⟩, ⟨1, 72, 8, .var 26⟩, ⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 2)]
  bounds := frameBounds [(384, 16), (480, 16), (2480, 16)]
  ro := [1, 2]

/-- **Back from `posix_memalign`** (1483). Ghosts: 22 its answer, 23 the address that it stored, 24 the bytes, 26 the length. -/
def linBackT : Cut2 where
  i := 1483
  ret := 5065
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 22)]
  words := [fw 704 (.var 23), fw 320 (.var 26), fw 160 (.var 24)]

/-- **The buffer is there** (1501). Ghosts: 23 the buffer, 26 the length. -/
def linBufT : Cut2 where
  i := 1501
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r9, .var 26)]
  words := []

sym_walk wFresh := run code jumpTargets [1501, 5060] freshT.i freshT.S
sym_walk wLinBack := run code jumpTargets [1501] linBackT.i linBackT.S
sym_walk wLinBuf := run code jumpTargets [1506, 1521] linBufT.i linBufT.S

end

end ProverAsm.Bus.X64.Table.Prove.Msg
