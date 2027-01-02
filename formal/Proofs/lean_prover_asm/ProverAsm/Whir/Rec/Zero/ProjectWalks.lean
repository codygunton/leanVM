module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Whir.Rec.Commit.Walks2
public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Whir.Rec.Commit.EncodePlan
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts
public meta import ProverAsm.Whir.Rec.Commit.EncodePlan

/-!
# The projection's job up to its dispatch: the walks (x86-64)

`atT`: to the call of `__tls_get_addr`. `atU`: from its return to the dispatch (272) or to the code's own loop (382).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the walk. -/
def jtP : List (Nat × Nat) := [(253, 7755), (259, 7762), (267, 382), (271, 382)]

/-- **After the closure is laid out** (directive 250). -/
def atT : Cut2 where
  i := 250
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 252

/-- **After `__tls_get_addr`** (directive 252): region 1 is `TOPOLOGY`, region 2 `IN_TASK`, ghost 20 the thread's block, 18 the number of the tasks. -/
def atU : Cut2 where
  i := 252
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r13, .var 18)]
  words := [⟨2, 0, 1, .lit 0⟩] ++ topoW
  labels := [(topoL, 1)]
  aliases := [(mkAdd64 (.var 20) (.label inTaskDtpoffLabel), 2, 0)]

sym_walk wT := run code [] [] atT.i atT.S
sym_walk wU := run code jtP [272, 382, 7755, 7762] atU.i atU.S

end

end ProverAsm.Whir.Rec.Zero
