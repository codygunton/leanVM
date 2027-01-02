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
# The record of a table (969 to 84 or 1180): the walks

The code puts the groups' `Vec` and that of the columns into other places of the frame, frees the edges' buffer, and writes the table's 224 bytes. Ghosts 30 and 31 are the registers R14 and R15.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The `Vec`s move.** Region 1 is the GOT slot of `free`. Ghosts: 20 to 22 the groups' `Vec`, 23 to 25 that of the columns, 26 and 27 the capacity and the buffer of the edges. -/
def moveT : Cut2 where
  i := 969
  ret := 983
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 31)]
  words := [⟨1, 0, 8, .label "free"⟩, fw 1152 (.var 20), fw 1160 (.var 21), fw 1168 (.var 22), fw 704 (.var 23), fw 712 (.var 24), fw 720 (.var 25), fw 1536 (.var 26), fw 1544 (.var 27)]
  labels := [(gotLabel "free", 1)]
  bounds := frameBounds [(1488, 16), (640, 16)]
  ro := [1]

/-- **The edges are freed.** -/
def freedT : Cut2 where
  i := 983
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 31)]
  words := []

/-- **The record.** Region 1 is its place, region 2 the table's input, region 3 the constant one. Ghosts: 22 the tables' address, 23 the table's number; 24 to 26 the linear part, 27 to 29 the groups, 32 to 34 the columns, 35 to 41 the words of the input. -/
def recT : Cut2 where
  i := 50
  rs := [(17, 3848), (19, 224), (20, 96), (21, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 30), (.r15, .var 22)]
  words := [fw 320 (.ptr 2 0), fw 1088 (.var 23), fw 1408 (.var 24), fw 544 (.var 25), fw 96 (.var 26), fw 1504 (.var 27), fw 1488 (.var 28), fw 1496 (.var 29), fw 640 (.var 32), fw 648 (.var 33), fw 656 (.var 34), fw 680 (.var 35),
    ⟨2, 72, 8, .var 36⟩, ⟨2, 80, 8, .var 37⟩, ⟨2, 48, 8, .var 38⟩, ⟨2, 56, 8, .var 39⟩, ⟨2, 64, 8, .var 40⟩, ⟨3, 0, 8, .lit 1⟩, ⟨3, 8, 8, .lit 0⟩]
  aliases := [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 23) (.lit 224)), 1, 0)]
  labels := [(".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 3)]
  bounds := frameBounds [(1488, 16), (640, 16)]
  ro := [2, 3]

/-- The words of the record. -/
def recordW : List (Nat × Sym) :=
  [(0, .lit 0), (56, .var 24), (64, .var 25), (72, .var 26), (80, .var 28), (88, .var 29), (96, .var 27), (104, .var 32), (112, .var 33), (120, .var 34), (128, .var 38), (136, .var 39), (144, .var 40), (152, .lit 18446744073709551615), (176, .var 36), (184, .var 37), (192, .var 35),
    (200, .lit 1), (208, .lit 0), (216, .lit 0)]

sym_walk wMove := run code jumpTargets [50] moveT.i moveT.S
sym_walk wFreed := run code jumpTargets [50] freedT.i freedT.S
sym_walk wRec := run code jumpTargets [84, 1180] recT.i recT.S

end

end ProverAsm.Bus.X64.Table.Prove.Form
