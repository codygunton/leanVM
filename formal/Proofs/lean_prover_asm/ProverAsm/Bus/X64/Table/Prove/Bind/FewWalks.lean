module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public import ProverAsm.Bus.X64.Table.Prove.Bind.Terms
public import ProverAsm.Bus.X64.Table.Jobs.Tabs
public import ProverX64V3Clmul.Whir.Slots.Seg
public meta import ProverX64V3Clmul.Whir.Slots.Seg
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Field.F192Lanes

/-!
# The loop that binds the challenge: the walks of a fold of few rows (3577 or 3853, to 4135)

With sixteen rows a state has two vectors a column, and the lower one is folded with the upper (3607). With fewer, it has one, whose own lanes are folded (3879): `h` lanes with the `h` above them.

Ghosts that all templates share: 19 the table's record, 20 the tables' end, 21 the state's buffer, 22 a number of vectors, 23 the weights, 24 their number, 25 R13.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Field.Lanes (tab0 tab1)

set_option Elab.async false

@[expose] public section

/-- The registers that a fold keeps. -/
abbrev foldR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r12, .var 20), (.r8, .var 23), (.r9, .var 24), (.r13, .var 25)]

/-- The words that the head of either loop reads: the state's buffer and length, and the challenge. -/
abbrev foldW : List Write := [⟨1, 160, 8, .var 21⟩, ⟨1, 168, 8, .var 22⟩, fw 976 (.var 26), fw 984 (.var 27), fw 992 (.var 28)]

/-- **Two vectors a column.** Region 1 is the table's record. -/
def pairHeadT : Cut2 where
  i := 3577
  rs := [(17, 3848), (19, 224)]
  regs := foldR ++ [(.r15, .ptr 1 0)]
  words := foldW
  bounds := frameBounds [(192, 32), (256, 32), (1024, 32), (1088, 32), (1408, 32), (1440, 32)]
  ro := [1]

/-- **The head of its loop.** Region 1 is the lower vector, region 2 the upper one, region 3 the constant of the reduction. 29 and 30 are the addresses of the vectors' last limbs in the first turn, 31 the offset,
32 its end. -/
def pairT : Cut2 where
  i := 3607
  rs := [(17, 3848), (26, 192), (27, 192), (28, 32)]
  regs := foldR ++ [(.r15, .var 19), (.rdx, .var 21), (.rcx, .var 22), (.rsi, .var 29), (.rdi, .var 30), (.r11, .var 31), (.r10, .var 32)]
  words := [⟨3, 0, 8, .lit tab0⟩, ⟨3, 8, 8, .lit tab1⟩, ⟨3, 16, 8, .lit tab0⟩, ⟨3, 24, 8, .lit tab1⟩]
  labels := [(".LCPI336_6", 3)]
  aliases := [(.bin .add .W64 (.var 29) (.var 31), 1, 160), (.bin .add .W64 (.var 30) (.var 31), 2, 160)]
  bounds := frameBounds ([32, 96, 160, 192, 224, 256, 320, 352, 384, 480, 576, 1024, 1088, 1120, 1312, 1408, 1440].map (·, 32)) ++ [alignFact 1 32, alignFact 2 32, alignFact 3 32]
  ro := [2, 3]

/-- **After the loop**, before the new length is stored in the record, region 1. -/
def pairEndT : Cut2 where
  i := 3782
  rs := [(17, 3848), (19, 224)]
  regs := foldR ++ [(.r15, .ptr 1 0), (.rdx, .var 21), (.rcx, .var 22)]
  words := []

/-- **One vector a column.** Region 1 is the table's record. -/
def oneHeadT : Cut2 where
  i := 3853
  rs := [(17, 3848), (19, 224)]
  regs := foldR ++ [(.r15, .ptr 1 0)]
  words := foldW
  bounds := frameBounds [(976, 16)]
  ro := [1]

/-- **The head of its loop**, for `h` lanes a half. Region 1 is the vector, region 2 the constant of the reduction. 29 to 31 are the challenge's limbs, 32 to 34 their sums, 35 the end of the vectors. -/
def laneT (h : Nat) : Cut2 where
  i := 3879
  rs := [(17, 3848), (26, 192), (28, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r10, .ptr 1 0)]
  words := [⟨2, 0, 8, .lit tab0⟩, ⟨2, 8, 8, .lit tab1⟩, fw 152 (.lit h), fw 544 (.lit (8 - h)), fw 896 (.lit (24 * h)), fw 1120 (.var 35)]
  labels := [(".LCPI336_5", 2)]
  bounds := [alignFact 1 32, alignFact 2 16]
  vregs := [(.mm0, [.var 29, .var 30]), (.mm1, [.var 31, .var 32]), (.mm2, [.var 33, .var 34])]
  ro := [2]

/-- **After the loop**, the registers in the frame. -/
def laneEndT : Cut2 where
  i := 4043
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 320 (.var 19), fw 1312 (.var 20), fw 1408 (.var 21), fw 2144 (.var 22), fw 1440 (.var 23), fw 1024 (.var 24), ⟨0, 1096, 4, .var 25⟩]

sym_walk wPairHead := run code jumpTargets [3607, 3782] pairHeadT.i pairHeadT.S
set_option maxRecDepth 20000 in
sym_walk wPair := run code jumpTargets [3607, 3782] pairT.i pairT.S
sym_walk wPairEnd := run code jumpTargets [4135] pairEndT.i pairEndT.S
sym_walk wOneHead := run code jumpTargets [3879, 4133] oneHeadT.i oneHeadT.S
sym_walk wLane2 := run code jumpTargets [3879, 4043, 5641] (laneT 2).i (laneT 2).S
sym_walk wLane4 := run code jumpTargets [3879, 4043, 5641] (laneT 4).i (laneT 4).S
sym_walk wLaneEnd := run code jumpTargets [4135] laneEndT.i laneEndT.S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
