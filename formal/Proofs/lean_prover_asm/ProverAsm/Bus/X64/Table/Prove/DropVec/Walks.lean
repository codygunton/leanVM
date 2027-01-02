module

public import ProverX64V3Clmul.Shim.Drop.Run
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckTableVec
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckTableVec

/-!
# The drop of the `Vec` of tables: the walks

Region 0 of a template is the frame: 88 bytes, RSP at 8, the three locals from there (the tables' address, that of the `Vec`, the number of tables), then the six pushed registers and the return address.
Ghost 17 is its start. RBP has `free`'s address.
-/

namespace ProverAsm.Bus.X64.Table.Prove.DropVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Bus.TableSumcheckTableVec (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The drop's frame**: six pushed registers above 24 bytes of locals. -/
abbrev dF : Fr := ⟨72, 24, [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]⟩

/-- **The entry.** Region 1 is the `Vec`, region 2 the GOT slot of `free`. Ghost 21 is the tables' address. -/
def entryT : Cut2 where
  i := 0
  rs := [(17, 88), (19, 24), (20, 8)]
  regs := [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]
  words := [⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .lit 6⟩, ⟨2, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 2)]


/-- **The head of the loop over the tables.** Region 1 is table `i`'s record. Ghosts: 20 the tables' address, 21 `i`, 22 and 23 the capacity and the address of the linear part. -/
def linT : Cut2 where
  i := 23
  rs := [(17, 88), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21)]
  words := [⟨0, 8, 8, .var 20⟩, ⟨1, 56, 8, .var 22⟩, ⟨1, 64, 8, .var 23⟩]
  aliases := [(.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 224)), 1, 0)]

/-- **The linear part is freed.** Ghosts: 22 and 23 the groups' address and their number. -/
def groupsT : Cut2 where
  i := 31
  rs := [(17, 88), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .ptr 1 0)]
  words := [⟨1, 88, 8, .var 22⟩, ⟨1, 96, 8, .var 23⟩]

/-- **The head of the loop over the groups.** Region 1 is a group's record. Ghosts: 20 the table's address, 22 the groups', 23 the number of groups left, 24 and 25 the capacity and the address of its right side. -/
def rightT : Cut2 where
  i := 43
  rs := [(17, 88), (19, 32)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .var 20), (.r15, .var 22), (.r12, .var 23), (.rbx, .ptr 1 16)]
  words := [⟨1, 8, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩]

/-- **On to the next group.** Ghost 24 is the place in the groups' buffer. -/
def moveT (i : Nat) : Cut2 where
  i := i
  rs := [(17, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .var 20), (.r15, .var 22), (.r12, .var 23), (.rbx, .var 24)]
  words := []

/-- **The groups' right sides are freed.** Ghosts: 22 the groups' address, 23 their capacity. -/
def bufT : Cut2 where
  i := 50
  rs := [(17, 88), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .ptr 1 0), (.r15, .var 22)]
  words := [⟨1, 80, 8, .var 23⟩]

/-- **The groups are freed.** Ghosts: 22 and 23 the capacity and the address of the columns read. -/
def usedT : Cut2 where
  i := 55
  rs := [(17, 88), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .ptr 1 0)]
  words := [⟨1, 104, 8, .var 22⟩, ⟨1, 112, 8, .var 23⟩]

/-- **The form is freed.** Ghosts: 22 and 23 the capacity and the address of the state. -/
def stateT : Cut2 where
  i := 60
  rs := [(17, 88), (19, 224)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21), (.r14, .ptr 1 0)]
  words := [⟨1, 152, 8, .var 22⟩, ⟨1, 160, 8, .var 23⟩]

/-- **The table is freed.** -/
def nextT (i : Nat) : Cut2 where
  i := i
  rs := [(17, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .label "free"), (.r13, .var 21)]
  words := [⟨0, 24, 8, .lit 6⟩]

/-- **All tables are freed.** Region 1 is the `Vec`. -/
def lastT : Cut2 where
  i := 66
  rs := [(17, 88), (19, 24)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 16, 8, .ptr 1 0⟩, ⟨1, 0, 8, .lit 6⟩]

sym_walk wEntry := run code jumpTargets [23] entryT.i entryT.S
sym_walk wLin := run code jumpTargets [30, 31] linT.i linT.S
sym_walk wGroups := run code jumpTargets [43, 50] groupsT.i groupsT.S
sym_walk wRight := run code jumpTargets [39, 47] rightT.i rightT.S
sym_walk wMove := run code jumpTargets [43, 50] (moveT 39).i (moveT 39).S
sym_walk wBack := run code jumpTargets [39] (moveT 48).i (moveT 48).S
sym_walk wBuf := run code jumpTargets [54, 55] bufT.i bufT.S
sym_walk wUsed := run code jumpTargets [59, 60] usedT.i usedT.S
sym_walk wState := run code jumpTargets [19, 64] stateT.i stateT.S
sym_walk wJoin := run code jumpTargets [19] (nextT 65).i (nextT 65).S
sym_walk wNext := run code jumpTargets [23, 66] (nextT 19).i (nextT 19).S
sym_walk wLast := run code jumpTargets [70] lastT.i lastT.S

end

end ProverAsm.Bus.X64.Table.Prove.DropVec
