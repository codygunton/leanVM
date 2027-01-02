module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The loop over the tables' messages (1331 to 2931): the walks of a turn's head, and of the weighted sum
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **The head of the loop** (1331). Ghosts: 19 the table's address, 20 the tables' end; the others as in `tabT`. -/
def headT : Cut2 where
  i := 1331
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 19), (.r12, .var 20), (.r11, .var 21), (.rsi, .var 22), (.r15, .var 36)]
  vregs := [(.mm0, [.var 39, .var 40]), (.mm1, [.var 37, .var 38])]
  words := []

/-- **There is a table** (1334). Region 1 is its record, region 2 the round's coordinate of the bus's point. Ghosts: 20 the tables' end, 22 the variable, 23 the table's height, 24 the tag of its message,
25 to 30 the message, 31 to 33 the coordinate, 34 and 35 the weights and their number, 36 the high limb of the challenges' product, 37 and 38 the endpoint's low limbs, 39 and 40 the high limbs. -/
def tabT : Cut2 where
  i := 1334
  rs := [(17, 3848), (19, 224), (21, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 0), (.r12, .var 20), (.r11, .ptr 2 0), (.rsi, .var 22), (.r15, .var 36)]
  vregs := [(.mm0, [.var 39, .var 40]), (.mm1, [.var 37, .var 38])]
  words := [fw 1288 (.var 34), fw 1296 (.var 35), ⟨1, 192, 8, .var 23⟩, ⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩, ⟨1, 16, 8, .var 26⟩, ⟨1, 24, 8, .var 27⟩, ⟨1, 32, 8, .var 28⟩, ⟨1, 40, 8, .var 29⟩, ⟨1, 48, 8, .var 30⟩,
    ⟨2, 0, 8, .var 31⟩, ⟨2, 8, 8, .var 32⟩, ⟨2, 16, 8, .var 33⟩]
  bounds := frameBounds [(384, 16), (480, 16)]
  ro := [2]

/-- **The message is there** (1354): its endpoint in XMM0 and RAX (ghosts 25 to 27), its quadratic coefficient in XMM13 and R15 (28 to 30). Region 1 is the table's record, region 2 the reduction's table. Ghosts:
20 the tables' end, 22 the variable, 23 the coordinate's address, 31 to 33 the weight, 36 to 40 as before, 41 and 42 the quadratic coefficient's low limbs. -/
def takenT : Cut2 where
  i := 1354
  rs := [(17, 3848), (19, 224), (21, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .ptr 1 224), (.r12, .var 20), (.rbx, .ptr 1 0), (.rax, .var 27), (.r15, .var 30)]
  vregs := [(.mm0, [.var 25, .var 26]), (.mm13, [.var 28, .var 29])]
  words := [fw 680 (.var 22), fw 536 (.var 23), fw 224 (.var 36), fw 384 (.var 37), fw 392 (.var 38), fw 480 (.var 39), fw 488 (.var 40), fw 1664 (.var 41), fw 1672 (.var 42), ⟨1, 200, 8, .var 31⟩, ⟨1, 208, 8, .var 32⟩,
    ⟨1, 216, 8, .var 33⟩, ⟨2, 0, 8, .lit gSpillLo⟩, ⟨2, 8, 8, .lit gSpillHi⟩]
  labels := [(".LCPI336_5", 2)]
  bounds := frameBounds [(384, 16), (480, 16), (1664, 16)] ++ [(.bin .and .W64 (.ptr 2 0) (.lit 15), 1)]
  ro := [1, 2]

sym_walk wHead := run code jumpTargets [1334, 2931] headT.i headT.S
sym_walk wTab := run code jumpTargets [1331, 1354, 1444] tabT.i tabT.S
sym_walk wTaken := run code jumpTargets [1331] takenT.i takenT.S

/-- The low lanes of a vector register. -/
abbrev lanes (S : SState) (q : RegMm) (x y : Sym) : Bool := match vlookup q S.vregs with
  | some [a, b] => decide (a = x) && decide (b = y)
  | _ => false
/-- **The limbs of the new sums** in the last leaf: the quadratic coefficient in the frame, the endpoint in the registers. -/
theorem taken_sums :
    hasWord takenT wTaken.S0 0 1672 (a0 (.var 31) (.var 32) (.var 33) (.var 28) (.var 29) (.var 30) (xr (.var 28) (.var 29)) (xr (.var 29) (.var 30)) (.var 41)) = true ∧
    hasWord takenT wTaken.S0 0 1680 (a1 (.var 31) (.var 32) (.var 33) (.var 28) (.var 29) (.var 30) (xr (.var 28) (.var 29)) (xr (.var 29) (.var 30)) (.var 42)) = true ∧
    lanes wTaken.S0 .mm1 (a0L (.var 31) (.var 32) (.var 33) (.var 25) (.var 26) (.var 27) (xr (.var 25) (.var 26)) (xr (.var 26) (.var 27)) (.var 37)) (a1L (.var 31) (.var 32) (.var 33) (.var 25) (.var 26) (.var 27) (xr (.var 25) (.var 26)) (xr (.var 26) (.var 27)) (.var 38)) = true ∧
    lanes wTaken.S0 .mm0 (a2 (.var 31) (.var 32) (.var 33) (.var 25) (.var 26) (xr (.var 25) (.var 27)) (.var 39)) (a2 (.var 31) (.var 32) (.var 33) (.var 28) (.var 29) (xr (.var 28) (.var 30)) (.var 40)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Msg
