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
# The sort of the columns (964 to 1058): the walks

An insertion sort below 21 columns, two elements a turn; `ipnsort` from there on. In all templates 20 is the number of columns, 21 their buffer, 30 and 31 the words at 440 and 1728 or the registers that have them.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers that the sort keeps. -/
def srtR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 31)]

/-- **Is there something to sort?** -/
def srt0T : Cut2 where
  i := 964
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 20), (.rax, .var 21)]
  words := [fw 440 (.var 30), fw 1728 (.var 31)]

/-- **Two or more.** Region 1 is the first two words. Ghosts: 22 and 23 them. -/
def srt1T : Cut2 where
  i := 1024
  ret := 1179
  rs := [(17, 3848), (21, 16)]
  regs := srtR ++ [(.rbx, .var 20), (.rax, .ptr 1 0)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩]

/-- **The first two change places**: the smaller one is written at region 1, the first place. -/
def srtSwT : Cut2 where
  i := 1049
  rs := [(17, 3848), (19, 8)]
  regs := srtR ++ [(.rbx, .var 20), (.rax, .ptr 1 0), (.rcx, .var 23), (.rdx, .var 24)]
  words := []

/-- **After `ipnsort`.** -/
def srtBackT : Cut2 where
  i := 1179
  rs := [(17, 3848)]
  regs := srtR
  words := []

/-- **One or two are sorted.** Ghost 22 is the next one's address. -/
def srt2T : Cut2 where
  i := 1055
  rs := [(17, 3848)]
  regs := srtR ++ [(.rbx, .var 20), (.rax, .var 21), (.rcx, .var 22), (.rdx, .var 24)]
  words := []

/-- The registers of the two insertions: 24 the end, 25 the place after the next one. -/
def insR : List (Reg64 × Sym) := srtR ++ [(.rax, .var 21), (.rsi, .var 24), (.rdi, .var 25)]

/-- **The first of two is inserted.** Region 1 is the last sorted one and it. -/
def insAT : Cut2 where
  i := 1087
  rs := [(17, 3848), (19, 16)]
  regs := insR ++ [(.rdx, .ptr 1 0), (.rcx, .ptr 1 8)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩]
  ro := [1]

/-- **A greater one moves up** to the hole, region 1. Ghosts: 22 it, 23 the one that is inserted, 26 the greater one's address, 27 the register RCX. -/
def insBT : Cut2 where
  i := 1094
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.r11, .ptr 1 0), (.r9, .var 22), (.r8, .var 23), (.rdx, .var 26)]
  words := []

/-- **The next one is compared.** Region 1 is it. -/
def insCT : Cut2 where
  i := 1098
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.r8, .var 23), (.rdx, .ptr 1 8)]
  words := [⟨1, 0, 8, .var 22⟩]
  ro := [1]

/-- **The place is the first.** -/
def insDT : Cut2 where
  i := 1106
  rs := [(17, 3848)]
  regs := insR ++ [(.rcx, .var 27), (.r8, .var 23)]
  words := []

/-- **It is inserted** at region 1. -/
def insET : Cut2 where
  i := 1108
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.r8, .var 23), (.r10, .ptr 1 0)]
  words := []

/-- **The second of two.** Region 1 is the greatest sorted one and it. -/
def insFT : Cut2 where
  i := 1110
  rs := [(17, 3848), (19, 16)]
  regs := insR ++ [(.rcx, .ptr 1 0)]
  words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩]
  ro := [1]

/-- **A greater one moves up** to the hole, region 1. -/
def insGT : Cut2 where
  i := 1117
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.r10, .ptr 1 0), (.r8, .var 22), (.rdx, .var 23)]
  words := []

/-- **The next one is compared.** Region 1 is it. -/
def insHT : Cut2 where
  i := 1122
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.rdx, .var 23), (.r9, .ptr 1 8), (.r10, .ptr 1 16)]
  words := [⟨1, 0, 8, .var 22⟩]
  ro := [1]

/-- **The place is the first.** -/
def insIT : Cut2 where
  i := 1077
  rs := [(17, 3848)]
  regs := insR ++ [(.rcx, .var 27), (.rdx, .var 23)]
  words := []

/-- **It is inserted** at region 1. -/
def insJT : Cut2 where
  i := 1079
  rs := [(17, 3848), (19, 8)]
  regs := insR ++ [(.rcx, .var 27), (.rdx, .var 23), (.r9, .ptr 1 0)]
  words := []

/-- **The next two**, if there are. -/
def insKT : Cut2 where
  i := 1081
  rs := [(17, 3848)]
  regs := insR ++ [(.rcx, .var 27)]
  words := []

sym_walk wSrt0 := run code jumpTargets [969, 1024] srt0T.i srt0T.S
sym_walk wSrt1 := run code jumpTargets [1049, 1055] srt1T.i srt1T.S
sym_walk wSrtSw := run code jumpTargets [1055] srtSwT.i srtSwT.S
sym_walk wSrtBack := run code jumpTargets [1058] srtBackT.i srtBackT.S
sym_walk wSrt2 := run code jumpTargets [1058, 1087] srt2T.i srt2T.S
sym_walk wInsA := run code jumpTargets [1094, 1110] insAT.i insAT.S
sym_walk wInsB := run code jumpTargets [1098, 1106] insBT.i insBT.S
sym_walk wInsC := run code jumpTargets [1094, 1108] insCT.i insCT.S
sym_walk wInsD := run code jumpTargets [1108] insDT.i insDT.S
sym_walk wInsE := run code jumpTargets [1110] insET.i insET.S
sym_walk wInsF := run code jumpTargets [1081, 1117] insFT.i insFT.S
sym_walk wInsG := run code jumpTargets [1077, 1122] insGT.i insGT.S
sym_walk wInsH := run code jumpTargets [1079, 1117] insHT.i insHT.S
sym_walk wInsI := run code jumpTargets [1079] insIT.i insIT.S
sym_walk wInsJ := run code jumpTargets [1081] insJT.i insJT.S
sym_walk wInsK := run code jumpTargets [1058, 1087] insKT.i insKT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
