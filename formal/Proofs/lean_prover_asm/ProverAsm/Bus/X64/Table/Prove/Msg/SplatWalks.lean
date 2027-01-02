module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The coefficients of a linear form in eight lanes: the walk of a term

`splat` copies a term of 32 bytes (the column, the coefficient) to 256 bytes (the column at `0`, the coefficient's limbs in eight lanes at `64`). It is in the code twice: for the linear part (1506), and for a group's right
side (1594).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **A term of the loop at `i`**, whose source is at the register `src`. Region 1 is the term, region 2 its place. Ghosts: 21 the offset in RDX, 22 the terms left, 23 the buffer, 24 the source, 25 the column, 26 to 28 the
coefficient. -/
def splatT (i : Nat) (src : Reg64) : Cut2 where
  i := i
  rs := [(17, 3848), (19, 32), (20, 256)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rsi, .var 22), (.rax, .var 23), (src, .var 24)]
  words := [⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩, ⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, .var 28⟩]
  aliases := [(.bin .add .W64 (.var 24) (.var 21), 1, 16), (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 21) (.lit 8)), 2, 128)]
  bounds := [(.bin .and .W64 (.ptr 2 0) (.lit 31), 1)]
  ro := [1]

sym_walk wSplatL := run code jumpTargets [1506, 1521] (splatT 1506 .r15).i (splatT 1506 .r15).S
sym_walk wSplatR := run code jumpTargets [1594, 1609] (splatT 1594 .r10).i (splatT 1594 .r10).S

end

end ProverAsm.Bus.X64.Table.Prove.Msg
