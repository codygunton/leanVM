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
# The linear part of a form (84 to 185): the walks

`lin` is the `Vec` of the nonzero coefficients with their columns, at 704 of the frame. Ghost 17 of a template is the frame's start, 18 is RBP.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The head of the loop over the tables.** Region 1 is the table's input. Ghosts: 20 the table's index, 21 the inputs' address, 22 to 24 the coefficients' address, their number, the height. -/
def headT : Cut2 where
  i := 84
  rs := [(17, 3848), (19, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 20)]
  words := [fw 1760 (.var 21), ⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 23⟩, ⟨1, 88, 8, .var 24⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 5)), 1, 0)]
  ro := [1]

/-- **A coefficient, all before it zero.** Region 1 is the coefficient, region 2 the GOT slot of `malloc`. Ghosts: 21 its column, 22 the bytes from it on, 23 to 25 its limbs. -/
def zeroT : Cut2 where
  i := 106
  ret := 122
  rs := [(17, 3848), (19, 24), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rcx, .ptr 1 0), (.rax, .var 22)]
  words := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]

/-- **The first buffer was refused.** -/
def linNullT : Cut2 where
  i := 122
  ret := 5730
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .lit 0)]
  words := []

/-- **The first term is written.** Region 1 is the buffer. Ghosts: 20 the column, 21 to 23 the limbs, 24 the address of the next coefficient, 25 the next column, 26 the coefficients' end. -/
def linNewT : Cut2 where
  i := 122
  ret := 5730
  rs := [(17, 3848), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .ptr 1 0), (.rbx, .var 20), (.r12, .var 21), (.r13, .var 22), (.r14, .var 23), (.r15, .var 24)]
  words := [fw 480 (.var 25), fw 192 (.var 26)]

/-- **A coefficient, a term pushed before.** Region 1 is the coefficient. Ghosts: 20 its column, 21 to 23 its limbs, 24 the coefficients' end, 25 the capacity, 26 the buffer, 27 the number of terms. -/
def linT : Cut2 where
  i := 138
  ret := 160
  rs := [(17, 3848), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .ptr 1 0), (.rdx, .var 20), (.rax, .var 26), (.r14, .var 27)]
  words := [⟨1, 0, 8, .var 21⟩, ⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 23⟩, fw 192 (.var 24), fw 704 (.var 25), fw 712 (.var 26)]
  ro := [1]

/-- **The buffer has grown.** -/
def linGrownT : Cut2 where
  i := 160
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.r14, .var 27)]
  words := [fw 712 (.var 26)]

/-- **A term is written.** Region 1 is its place. Ghosts: 20 the column, 21 to 23 the limbs, 24 the coefficients' end, 25 the capacity, 26 the buffer, 27 the number of terms before, 28 the next coefficient, 29 the next column. -/
def linPutT : Cut2 where
  i := 161
  rs := [(17, 3848), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.rax, .var 26), (.r14, .var 27)]
  words := [fw 192 (.var 24), fw 704 (.var 25), fw 712 (.var 26), fw 384 (.var 28), fw 480 (.var 29)]
  aliases := [(.bin .add .W64 (.var 26) (.bin .shl .W64 (.var 27) (.lit 5)), 1, 0)]

sym_walk wHead := run code jumpTargets [106, 185] headT.i headT.S
sym_walk wZero := run code jumpTargets [106, 185] zeroT.i zeroT.S
sym_walk wLinNull := run code jumpTargets [] linNullT.i linNullT.S
sym_walk wLinNew := run code jumpTargets [138, 185] linNewT.i linNewT.S
sym_walk wLin := run code jumpTargets [138, 161, 185] linT.i linT.S
sym_walk wLinGrown := run code jumpTargets [161] linGrownT.i linGrownT.S
sym_walk wLinPut := run code jumpTargets [138, 185] linPutT.i linPutT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
