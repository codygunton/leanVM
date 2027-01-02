module

public import ProverAsm.Bus.X64.Products.Kit.Walk
public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Walk
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The groups are left: the walks

From directive 6251, below 1024 rows, the code calls `leave_groups` for each of the three trees and starts the loop of the scalar kernels (6371).
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

set_option Elab.async false

namespace Leave

@[expose] public section

/-- **A cut of this stretch** at directive `i`, with the words `ws` and the registers `xs`. RBP is ghost 18 and R13 ghost 19. -/
def cut (i ret : Nat) (ws : List Write) (xs : List (Reg64 × Sym) := []) : Cut2 where
  i := i
  rs := [(17, 3080)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19)] ++ xs
  words := ws
  ret := ret

/-- The number of the rows of the first tree, at 1904. -/
def rowsW : List Write := [fw 1904 (.var 20)]

/-- The jump of this stretch. -/
def jt : List (Nat × Nat) := [(6252, 6356)]

def cuts : List Nat := [6253, 6356, 6371]

sym_walk wTest := run code jt cuts (cut 6251 0 rowsW).i (cut 6251 0 rowsW).S
sym_walk wCall0 := run code jt [] (cut 6356 6359 []).i (cut 6356 6359 []).S
sym_walk wCall1 := run code jt [] (cut 6359 6361 []).i (cut 6359 6361 []).S
sym_walk wCall2 := run code jt [] (cut 6361 6363 []).i (cut 6361 6363 []).S
sym_walk wEnd := run code jt cuts (cut 6363 0 []).i (cut 6363 0 []).S

end

end Leave

end ProverAsm.Bus.X64.Products.Round
