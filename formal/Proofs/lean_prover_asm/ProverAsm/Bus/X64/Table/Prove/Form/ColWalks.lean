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
# The columns of the groups (767 to 956): the walks

A turn (772) pushes a group's left factor, then copies the columns of its right one, 16, 4 or 1 at a time, and the last ones 4 at a time by scalar moves. Ghosts from 40 on are the first two words of the records that a copy reads.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The next group.** Ghosts: 20 the number of columns, 21 the group's record, 22 the records' end, 23 the columns' buffer. -/
def nextT : Cut2 where
  i := 767
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 20), (.r13, .var 21), (.r12, .var 22), (.rax, .var 23)]
  words := []

/-- **A group.** Region 1 is its record. Ghosts: 20 the number of columns, 21 the capacity, 22 the records' end, 23 the buffer, 24 the left factor. -/
def colT : Cut2 where
  i := 772
  ret := 779
  rs := [(17, 3848), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 20), (.r13, .ptr 1 0), (.r12, .var 22), (.rax, .var 23)]
  words := [⟨1, 0, 8, .var 24⟩, fw 704 (.var 21)]
  ro := [1]

/-- **The buffer has grown.** Ghosts: 20 the number of columns, 21 the record, 22 the end, 23 the buffer, 24 the left factor. -/
def colGrownT : Cut2 where
  i := 779
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 20), (.r13, .var 21), (.r12, .var 22), (.r14, .var 24)]
  words := [fw 712 (.var 23)]

/-- **The left factor has a place.** Region 1 is the record, region 2 the place. Ghosts: 21 the number of columns, 22 the end, 23 the buffer, 24 the left factor, 25 the capacity, 26 and 27 the right factor's buffer and length. -/
def colPutT : Cut2 where
  i := 780
  ret := 956
  rs := [(17, 3848), (19, 32), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 21), (.r13, .ptr 1 0), (.r12, .var 22), (.rax, .var 23), (.r14, .var 24)]
  words := [⟨1, 16, 8, .var 26⟩, ⟨1, 24, 8, .var 27⟩, fw 704 (.var 25), fw 712 (.var 23)]
  aliases := [(.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 21) (.lit 8)), 2, 0)]
  ro := [1]

/-- **There is room for the right factor.** Ghosts as at a copy. -/
def colRoomT : Cut2 where
  i := 956
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25)]
  words := [fw 712 (.var 21), fw 720 (.var 29)]

/-- **Five columns or more**: do the blocks overlap? Ghosts: 21 the buffer, 25 the number of columns to copy, 26 the record, 27 the records' end, 28 the right factor's buffer, 29 the number of columns before these. -/
def copBT : Cut2 where
  i := 795
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rbx, .var 29)]
  words := []

/-- **Fewer.** -/
def copBfT : Cut2 where
  i := 807
  rs := [(17, 3848)]
  regs := copBT.regs
  words := []

/-- **16 columns are copied.** Ghosts besides: 22 the number copied, 23 that after the loop, 24 what is left then, 30 the number of columns after the loop, 31 the place of the first, 32 is 96 bytes after it. -/
def copB16T : Cut2 where
  i := 829
  rs := [(17, 3848), (19, 512), (20, 128)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rbx, .var 29), (.r10, .var 22), (.rdx, .var 23), (.rdi, .var 24), (.rcx, .var 30), (.rsi, .var 31), (.r8, .var 32), (.r9, .ptr 1 384)]
  words := srcW 16
  aliases := [(.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 96)]
  ro := [1]

/-- **The loop of 4 begins.** -/
def copB4sT : Cut2 where
  i := 864
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rbx, .var 29), (.rdx, .var 22), (.rsi, .var 31)]
  words := []

/-- **4 columns are copied.** -/
def copB4T : Cut2 where
  i := 877
  rs := [(17, 3848), (19, 128), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rbx, .var 30), (.rcx, .var 22), (.rdx, .var 23), (.rsi, .var 31), (.rdi, .ptr 1 0)]
  words := srcW 4
  aliases := [(.bin .add .W64 (.var 31) (.bin .mul .W64 (.var 22) (.lit 8)), 2, 0)]
  ro := [1]

/-- **The loop of 1 begins.** Ghost 30 is the number of columns. -/
def copB1sT : Cut2 where
  i := 890
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rdx, .var 22), (.rcx, .var 30)]
  words := []

/-- **A column is copied.** Ghosts: 23 the number copied before the loop, 30 that of the columns then, 24 and 32 the numbers of turns, done and of all, negated. -/
def copB1T : Cut2 where
  i := 901
  rs := [(17, 3848), (19, 32), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rdx, .var 23), (.rcx, .var 30), (.r9, .var 24), (.rsi, .var 32), (.r8, .ptr 1 0), (.rdi, .ptr 2 0)]
  words := srcW 1
  ro := [1]

/-- **The last loop begins.** -/
def copBzsT : Cut2 where
  i := 923
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r15, .var 25), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rdi, .var 22), (.rcx, .var 30)]
  words := []

/-- **4 columns are copied, one after the other.** Ghosts: 24 and 32 the numbers copied in the loop, so far and in all, negated; 30 the number of columns before it; 31 and 28 the first place and record; 33 the offset of the fourth column. -/
def copBzT : Cut2 where
  i := 932
  rs := [(17, 3848), (19, 128), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.rcx, .var 30), (.r8, .var 24), (.rsi, .var 32), (.rdx, .var 31), (.rdi, .var 33)]
  words := srcW 4
  aliases := [(.bin .add .W64 (.var 31) (.var 33), 2, 24), (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 33) (.lit 4)), 1, 96)]
  ro := [1]

sym_walk wNext := run code jumpTargets [772, 964] nextT.i nextT.S
sym_walk wCol := run code jumpTargets [780] colT.i colT.S
sym_walk wColGrown := run code jumpTargets [780] colGrownT.i colGrownT.S
sym_walk wColPut := run code jumpTargets [767, 795, 807] colPutT.i colPutT.S
sym_walk wColRoom := run code jumpTargets [795, 807] colRoomT.i colRoomT.S
sym_walk wCopB := run code jumpTargets [807, 829, 864] copBT.i copBT.S
sym_walk wCopBf := run code jumpTargets [890] copBfT.i copBfT.S
sym_walk wCopB16 := run code jumpTargets [829, 864, 890] copB16T.i copB16T.S
sym_walk wCopB4s := run code jumpTargets [877] copB4sT.i copB4sT.S
sym_walk wCopB4 := run code jumpTargets [877, 890] copB4T.i copB4T.S
sym_walk wCopB1s := run code jumpTargets [767, 901, 923] copB1sT.i copB1sT.S
sym_walk wCopB1 := run code jumpTargets [767, 901, 923] copB1T.i copB1T.S
sym_walk wCopBzs := run code jumpTargets [932] copBzsT.i copBzsT.S
sym_walk wCopBz := run code jumpTargets [767, 932] copBzT.i copBzT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
