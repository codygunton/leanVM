module

public import ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The sparse arm's two jobs: the walks around their dispatches (x86-64)

The first pass (from 4949) and the last passes (from 6750) each set `IN_TASK`, look at the number of the threads, and go to the pool's way or call the closure for all tasks; then `IN_TASK` is clear again.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Commit (topoW topoL)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtS : List (Nat × Nat) := [(4951, 9133), (4956, 7178), (4959, 5095), (4963, 5095), (5097, 5102), (5108, 9139), (5114, 8367), (5115, 5488), (5122, 5491), (5123, 8369), (6752, 9384), (6757, 7449), (6762, 6804), (6767, 6907), (6911, 6914)]

def cutsS : List Nat := [4964, 5095, 5102, 5105, 6763, 6805, 6767, 6910, 9142, 9133, 7178, 9139, 8367, 8369, 9384, 7449, 6914]

/-- **A job starts** (directives 4949 and 6750). -/
def atS (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := [fw 8 (.ptr 2 0), ⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]

/-- **One claim for all tasks** (directives 5095 and 6763): the closure is called with its data at `3136(%rsp)`. -/
def atC (i ret : Nat) : Cut2 where
  i := i
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := []
  ret := ret

/-- The job is done (directives 5102 and 6907). -/
def atE (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (31, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 8 (.ptr 1 0)]

sym_walk uS1 := run code jtS cutsS (atS 4949).i (atS 4949).S
sym_walk uC1 := run code jtS cutsS (atC 5095 5102).i (atC 5095 5102).S
sym_walk uE1 := run code jtS cutsS (atE 5102).i (atE 5102).S
sym_walk uS2 := run code jtS cutsS (atS 6750).i (atS 6750).S
sym_walk uC2 := run code jtS cutsS (atC 6763 6767).i (atC 6763 6767).S
sym_walk uE2 := run code jtS cutsS (atE 6907).i (atE 6907).S
sym_walk uE3 := run code jtS cutsS (atE 6767).i (atE 6767).S

end

end ProverAsm.Whir.Rec.Sparse
