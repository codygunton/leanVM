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
# A table's first active round: the walks over the groups' right sides, to the closure's words (1521 to 1641 or 1667)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **The linear part is there** (1521). Region 1 is the table's record, region 2 the GOT slot of `malloc`. Ghosts: 20 the linear part's buffer, 21 its length, 22 and 23 the groups' buffer and number. -/
def grpsT : Cut2 where
  i := 1521
  ret := 1537
  rs := [(17, 3848), (19, 224), (24, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .ptr 1 0), (.r13, .ptr 1 0), (.rax, .var 20), (.rcx, .var 21), (.r9, .var 21)]
  words := [⟨1, 88, 8, .var 22⟩, ⟨1, 96, 8, .var 23⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]

/-- **Back from `malloc`** (1537). Ghosts: 20 its answer, 22 the groups' buffer. -/
def grpsBackT : Cut2 where
  i := 1537
  ret := 5834
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20)]
  words := [fw 320 (.var 22)]

/-- **The head of the loop over the groups** (1543). Region 1 is the group's record, region 2 the GOT slot of `posix_memalign`. Ghosts: 21 the group, 22 the groups' buffer, 23 and 24 the right side's buffer and length. -/
def rightT : Cut2 where
  i := 1543
  ret := 1568
  rs := [(17, 3848), (19, 32), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 21), (.r8, .var 22), (.rbx, .ptr 0 712)]
  words := [⟨1, 16, 8, .var 23⟩, ⟨1, 24, 8, .var 24⟩, fw 32 (.lit 9223372036854775744), ⟨2, 0, 8, .label "posix_memalign"⟩]
  labels := [(gotLabel "posix_memalign", 2)]
  aliases := [(.bin .add .W64 (.var 22) (.bin .shl .W64 (.var 21) (.lit 5)), 1, 0)]
  ro := [1, 2]

/-- **Back from `posix_memalign`** (1568). Ghosts: 20 its answer, 21 the address that it stored, 22 the length, 23 the groups' buffer, 24 the right side's, 25 the bytes. -/
def rightBackT : Cut2 where
  i := 1568
  ret := 5557
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 20), (.rbx, .var 22)]
  words := [fw 704 (.var 21), fw 320 (.var 23), fw 1440 (.var 24), fw 1088 (.var 25)]

/-- **The buffer of a group's right side is there** (1588). Ghost 20 is its length. -/
def rightBufT : Cut2 where
  i := 1588
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r9, .var 20)]
  words := []

/-- **It is filled** (1609). Region 1 is its `Vec`'s place. Ghosts: 20 the group, 21 the buffer of the `Vec`s, 22 the length, 23 the buffer, 24 the number of groups. -/
def rightDoneT : Cut2 where
  i := 1609
  rs := [(17, 3848), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.rax, .var 23), (.rcx, .var 22), (.r9, .var 22)]
  words := [fw 160 (.var 21), fw 544 (.var 24)]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8)), 1, 0)]

/-- **The closure's words** (1625). Ghosts: 20 the number of groups, 21 the buffer of their `Vec`s, 22 the table's record, 23 the half of the rows. -/
def closureT : Cut2 where
  i := 1625
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rcx, .var 20), (.rax, .var 21), (.r13, .var 22)]
  words := [fw 1008 (.var 23)]

sym_walk wGrps := run code jumpTargets [1625] grpsT.i grpsT.S
sym_walk wGrpsBack := run code jumpTargets [1543] grpsBackT.i grpsBackT.S
sym_walk wRight := run code jumpTargets [1588, 5551] rightT.i rightT.S
sym_walk wRightBack := run code jumpTargets [1588] rightBackT.i rightBackT.S
sym_walk wRightBuf := run code jumpTargets [1594, 1609] rightBufT.i rightBufT.S
sym_walk wRightDone := run code jumpTargets [1543, 1625] rightDoneT.i rightDoneT.S
sym_walk wClosure := run code jumpTargets [1641, 1667] closureT.i closureT.S

end

end ProverAsm.Bus.X64.Table.Prove.Msg
