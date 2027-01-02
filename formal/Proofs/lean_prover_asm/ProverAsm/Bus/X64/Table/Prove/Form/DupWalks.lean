module

public import ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The repeats among the sorted columns go, and the record of the form (1058 to 969): the walks

In all templates 20 is the number of columns, 21 their buffer, 30 and 31 the registers R14 and R15. 22 is the number of columns kept, 23 that of those read.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers that the loops keep. -/
def dupR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 31), (.rax, .var 20), (.rdx, .var 21)]

/-- **The columns are sorted.** -/
def dup0T : Cut2 where
  i := 1058
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 31)]
  words := [fw 720 (.var 20), fw 712 (.var 21)]

/-- **Is the next one a repeat?** Region 1 is the last one and it. -/
def dup1T : Cut2 where
  i := 1064
  rs := [(17, 3848), (19, 16)]
  regs := dupR ++ [(.rcx, .var 22)]
  words := [⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, 8)]
  ro := [1]

/-- **The first repeat**: is the number of those after it odd? -/
def dup2T : Cut2 where
  i := 1127
  rs := [(17, 3848)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23)]
  words := []

/-- **One is taken alone.** Region 1 is the last kept one, the repeat, and the one after it. -/
def dup3T : Cut2 where
  i := 1135
  rs := [(17, 3848), (19, 24)]
  regs := dupR ++ [(.rcx, .var 22), (.rdi, .var 27)]
  words := [⟨1, 0, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, 8)]

/-- **Are there more?** -/
def dup4T : Cut2 where
  i := 1145
  rs := [(17, 3848)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23), (.rdi, .var 27)]
  words := []

/-- **The first of two.** Region 1 is the last kept one and the first free place, region 2 the two. -/
def dup5T : Cut2 where
  i := 1156
  rs := [(17, 3848), (19, 16), (26, 16)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23)]
  words := [⟨1, 0, 8, .var 24⟩, ⟨2, 0, 8, .var 25⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, 8), (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 23) (.lit 8)), 2, 0)]
  ro := [1, 2]

/-- **It is kept.** Region 1 is its place. -/
def dup6T : Cut2 where
  i := 1164
  rs := [(17, 3848), (19, 8)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23), (.rdi, .var 25)]
  words := []
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, 0)]

/-- **The second of two**, after one that was kept. Region 1 is the last kept one, region 2 is it. -/
def dup7T : Cut2 where
  i := 1167
  rs := [(17, 3848), (19, 8), (26, 8)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23)]
  words := [⟨1, 0, 8, .var 24⟩, ⟨2, 0, 8, .var 25⟩]
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 1, 8), (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 23) (.lit 8)), 2, -8)]
  ro := [1, 2]

/-- **The second of two**, after a repeat. -/
def dup8T : Cut2 := { dup7T with i := 1160 }

/-- **It is kept.** Region 1 is its place. -/
def dup9T : Cut2 := { dup6T with i := 1170 }

/-- **The next two**, if there are. -/
def dup10T : Cut2 where
  i := 1152
  rs := [(17, 3848)]
  regs := dupR ++ [(.rcx, .var 22), (.rsi, .var 23)]
  words := []

/-- **The `Vec`'s length is set.** -/
def dup11T : Cut2 where
  i := 1149
  rs := [(17, 3848)]
  regs := dupR ++ [(.rcx, .var 22)]
  words := []

sym_walk wDup0 := run code jumpTargets [969, 1064] dup0T.i dup0T.S
sym_walk wDup1 := run code jumpTargets [969, 1064, 1127] dup1T.i dup1T.S
sym_walk wDup2 := run code jumpTargets [1135, 1145, 1149] dup2T.i dup2T.S
sym_walk wDup3 := run code jumpTargets [1145] dup3T.i dup3T.S
sym_walk wDup4 := run code jumpTargets [1149, 1156] dup4T.i dup4T.S
sym_walk wDup5 := run code jumpTargets [1160, 1164] dup5T.i dup5T.S
sym_walk wDup6 := run code jumpTargets [1167] dup6T.i dup6T.S
sym_walk wDup7 := run code jumpTargets [1152, 1170] dup7T.i dup7T.S
sym_walk wDup8 := run code jumpTargets [1152, 1170] dup8T.i dup8T.S
sym_walk wDup9 := run code jumpTargets [1152] dup9T.i dup9T.S
sym_walk wDup10 := run code jumpTargets [1149, 1156] dup10T.i dup10T.S
sym_walk wDup11 := run code jumpTargets [969] dup11T.i dup11T.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
