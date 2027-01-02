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
# The claim of a table from its values (5392 to 5090 or 5523): the walks

Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Claim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The values of a table are sent.** Region 1 is the GOT slot of `malloc`. Ghosts: 20 the table's height, 21 its index, 22 the tables' address, 23 the number of rounds. -/
def sentT : Cut2 where
  i := 5392
  ret := 5400
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23)]
  words := [fw 576 (.var 20), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]

/-- **Back from `malloc`**, the point's buffer in RAX (ghost 20). Region 1 is the GOT slot of `memcpy`. Ghosts: 24 its bytes, 25 the point of the rounds. -/
def copyT : Cut2 where
  i := 5400
  ret := 5407
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23), (.r12, .var 24), (.rax, .var 20)]
  words := [fw 312 (.var 25), ⟨1, 0, 8, .label "memcpy"⟩]
  labels := [(gotLabel "memcpy", 1)]
  ro := [1]

/-- **The point is copied**; its buffer in R14 (ghost 20). -/
def copiedT : Cut2 where
  i := 5407
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23), (.r14, .var 20)]
  words := []

/-- **The point's buffer was refused.** -/
def nullT : Cut2 where
  i := 5835
  ret := 5839
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := []

/-- **The claim's record is written**, from 5410. Region 1 is record `i` of the claims' buffer. Ghosts: 20 the buffer, 21 the index, 22 the tables' address, 23 the number of rounds, 24 the point's buffer,
25 the height, 26 and 27 the capacity and the address of the values, 28 their number. -/
def recT : Cut2 where
  i := 5410
  rs := [(17, 3848), (19, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23), (.r14, .var 24)]
  words := [fw 224 (.var 20), fw 576 (.var 25), fw 160 (.var 26), fw 96 (.var 27), fw 256 (.var 28), fw 352 (.lit 6)]
  aliases := [(.bin .add .W64 (.var 20) (.bin .shl .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 4)), 1, 0)]

sym_walk wSent := run code jumpTargets [5410] sentT.i sentT.S
sym_walk wCopy := run code jumpTargets [5410, 5835] copyT.i copyT.S
sym_walk wCopied := run code jumpTargets [5410] copiedT.i copiedT.S
sym_walk wNull := run code jumpTargets [5410] nullT.i nullT.S
sym_walk wRec := run code jumpTargets [5090, 5523] recT.i recT.S

end

end ProverAsm.Bus.X64.Table.Prove.Claim
