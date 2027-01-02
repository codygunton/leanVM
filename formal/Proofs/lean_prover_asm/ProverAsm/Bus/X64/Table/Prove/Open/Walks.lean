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
# Before the rounds (1180 to 1303 or 5066): the walks

Ghost 17 of a template is the frame's start, 18 is RBP.

The point's buffer is filled with zeros by two loops. The walk of `fillT n` runs them to their end: `n` is a number, and there are fewer than 56 rounds.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Runtime ProverAsm.Statement

set_option Elab.async false

@[expose] public section

/-- **The tables are built.** Ghosts: 19 the number of rounds, 20 the address of the bus's point, 21 its length, 22 the tables' address, 23 the transcript's. -/
def formsT : Cut2 where
  i := 1180
  ret := 1195
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 23)]
  words := [fw 1064 (.lit 6), fw 1072 (.var 22), fw 632 (.var 19), fw 672 (.var 21), fw 1712 (.var 20)]
  bounds := frameBounds [(1344, 16)]

/-- **Back from `eq_table`**, with at least one round. Region 1 is the GOT slot of `malloc`. -/
def sizeT : Cut2 where
  i := 1195
  ret := 1212
  rs := [(17, 3848), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 23), (.rbx, .var 19)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ro := [1]

/-- **Back from `eq_table`**, with no round. -/
def noneT : Cut2 where
  i := 1195
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 23), (.rbx, .lit 0)]
  words := [fw 632 (.lit 0)]

/-- **Back from `malloc`**, the point's buffer in RAX (ghost 20). -/
def chiT : Cut2 where
  i := 1212
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 23), (.rax, .var 20)]
  words := [fw 632 (.var 19)]

/-- **The buffer was refused.** -/
def nullT : Cut2 where
  i := 5815
  ret := 1204
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := []

/-- **The buffer is filled**, region 1, of `n` elements. -/
def fillT (n : Nat) : Cut2 where
  i := 1217
  ret := 1281
  rs := [(17, 3848), (19, 24 * n)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.rcx, .lit n)]
  words := [fw 312 (.ptr 1 0)]

/-- **Back from `__tls_get_addr`**, the thread's block in RAX (ghost 21). Region 1 is the constant one, of four bytes. Ghosts: 19 the number of rounds, 20 the transcript's address. -/
def tlsT : Cut2 where
  i := 1281
  rs := [(17, 3848), (22, 4)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .var 20), (.rbx, .var 19), (.rax, .var 21)]
  words := [⟨1, 0, 4, .lit 1⟩]
  labels := [(".LCPI336_7", 1)]
  bounds := frameBounds [(1888, 16), (192, 16), (1872, 16)]
  ro := [1]

sym_walk wForms := run code jumpTargets [5595] formsT.i formsT.S
sym_walk wSize := run code jumpTargets [1202, 1263] sizeT.i sizeT.S
sym_walk wNone := run code jumpTargets [5066] noneT.i noneT.S
sym_walk wChi := run code jumpTargets [1217, 5815] chiT.i chiT.S
sym_walk wNull := run code jumpTargets [] nullT.i nullT.S
sym_walk wTls := run code jumpTargets [1303] tlsT.i tlsT.S

/-- The leaf of the walk that fills the buffer of `n` elements: at the call of `__tls_get_addr`, each word of the buffer written with zero. -/
def FillOk (n : Nat) (lf : Leaf) : Bool :=
  decide (lf.conds = []) && decide (lf.stop = .call "__tls_get_addr@PLT" 1281) && decide (lf.S.reg .rsp = some (.ptr 0 (0 : Nat))) && decide (lf.S.reg .rbp = some (.var 18)) && decide (lf.S.reg .r14 = some (.var 20)) &&
    decide (lf.S.reg .rbx = some (.lit n)) && decide (lf.S.reg .rdi = some (.label inTaskTlsIndexLabel)) && writesWithin lf.S [(0, 0, 8), (1, 0, 24 * n)] && (List.range (3 * n)).all fun j ↦ hasWord (fillT n) lf.S 1 (8 * j) (.lit 0)

/-- The walk that fills the buffer is as `FillOk` says. -/
def FillWalk (n : Nat) : Bool := match run code jumpTargets [5066] 1217 (fillT n).S with
  | some [lf] => FillOk n lf
  | _ => false

end

end ProverAsm.Bus.X64.Table.Prove.Open
