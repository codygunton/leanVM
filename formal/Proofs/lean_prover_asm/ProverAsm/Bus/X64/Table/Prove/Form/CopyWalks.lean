module

public import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The columns that a form uses (277 to 964): the walks

The code makes a `Vec` of the linear terms' columns, then pushes each group's left factor and the columns of its right one. The copies take word 0 of each record of 32 bytes, 16, 4 or 1 at a time. In the template of a copy, region 1 is the records that are read, region 2 the words that are
written; ghosts from 40 on are the records' first two words.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The first two words of the `K` records of region 1. -/
def srcW (K : Nat) : List Write := (List.range (2 * K)).map fun w ↦ ⟨1, 32 * (w / 2) + 8 * (w % 2), 8, .var (40 + w)⟩

/-- **No edge is left.** Ghost 20 is the number of linear terms. -/
def noEdgeT : Cut2 where
  i := 277
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20)]
  words := []

/-- **The linear part's columns**: `malloc`. Region 1 is its GOT slot. Ghosts: 20 the number of terms, 21 the groups' buffer, 22 their number. -/
def usedT : Cut2 where
  i := 282
  ret := 287
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]

/-- **The `Vec` has a buffer, or not.** Ghosts: 20 the number of terms, 21 the groups' buffer, 22 their number, 23 the buffer, 24 the linear part's. -/
def usedGotT : Cut2 where
  i := 287
  ret := 5620
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22), (.rax, .var 23)]
  words := [fw 544 (.var 24)]

/-- **16 columns are copied.** Ghosts: 20 the words' place, 21 the buffer, 22 the number of columns copied, 23 that after the loop, 24 what is left then, 25 that of all, 26 the groups' buffer, 27 their number. -/
def copA16T : Cut2 where
  i := 654
  rs := [(17, 3848), (19, 512), (20, 128)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rdi, .var 22), (.rcx, .var 23), (.rdx, .var 24), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rsi, .ptr 1 384)]
  words := srcW 16
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0)]
  ro := [1]

/-- **The loop of 4 begins.** Ghosts: 21 the buffer, 22 the number of columns copied, 25 that of all, 26 and 27 the groups, 28 the linear part's buffer. -/
def copA4sT : Cut2 where
  i := 689
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rcx, .var 22), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]
  words := [fw 544 (.var 28)]

/-- **4 columns are copied.** Ghosts as at 16. -/
def copA4T : Cut2 where
  i := 701
  rs := [(17, 3848), (19, 128), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rdx, .var 22), (.rcx, .var 23), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rsi, .ptr 1 0)]
  words := srcW 4
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0)]
  ro := [1]

/-- **The loop of 1 begins.** Ghosts as at the start of the loop of 4. -/
def copA1sT : Cut2 where
  i := 713
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rcx, .var 22), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]
  words := [fw 544 (.var 28)]

/-- **A column is copied.** Ghosts: 22 the number of columns copied, 23 that at the loop's start, 24 the bytes copied since, 29 those of the loop, 28 the first record's address. -/
def copA1T : Cut2 where
  i := 726
  rs := [(17, 3848), (19, 32), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rdx, .var 22), (.rcx, .var 23), (.r8, .var 24), (.rsi, .var 29), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rdi, .var 28)]
  words := srcW 1
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0), (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 24) (.lit 4)), 1, 0)]
  ro := [1]

/-- **The last loop begins, if fours are left.** Ghosts: 22 the number of columns copied, 23 that before the loop of 1, 28 the linear part's buffer. -/
def copAzsT : Cut2 where
  i := 733
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rdx, .var 22), (.rcx, .var 23), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]
  words := [fw 544 (.var 28)]

/-- **4 columns are copied, one after the other.** -/
def copAzT : Cut2 where
  i := 743
  rs := [(17, 3848), (19, 128), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.rdx, .var 22), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27), (.rcx, .ptr 1 96)]
  words := srcW 4
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0)]
  ro := [1]

/-- **The form has no linear term.** -/
def noLinT : Cut2 where
  i := 635
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]
  words := []

/-- **The linear part's columns are there.** -/
def usedLinT : Cut2 where
  i := 756
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r14, .var 25), (.r13, .var 26), (.r12, .var 27)]
  words := []

sym_walk wNoEdge := run code jumpTargets [282, 635] noEdgeT.i noEdgeT.S
sym_walk wUsed := run code jumpTargets [] usedT.i usedT.S
sym_walk wUsedGot := run code jumpTargets [654, 689, 713] usedGotT.i usedGotT.S
sym_walk wCopA16 := run code jumpTargets [654, 689, 713] copA16T.i copA16T.S
sym_walk wCopA4s := run code jumpTargets [701] copA4sT.i copA4sT.S
sym_walk wCopA4 := run code jumpTargets [701, 713] copA4T.i copA4T.S
sym_walk wCopA1s := run code jumpTargets [726, 733] copA1sT.i copA1sT.S
sym_walk wCopA1 := run code jumpTargets [726, 733] copA1T.i copA1T.S
sym_walk wCopAzs := run code jumpTargets [743, 756] copAzsT.i copAzsT.S
sym_walk wCopAz := run code jumpTargets [743, 756] copAzT.i copAzT.S
sym_walk wNoLin := run code jumpTargets [756] noLinT.i noLinT.S
sym_walk wUsedLin := run code jumpTargets [772, 964] usedLinT.i usedLinT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
