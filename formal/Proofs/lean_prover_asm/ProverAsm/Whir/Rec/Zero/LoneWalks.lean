module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts

/-!
# The projection's tasks on the body's own thread: the walks (x86-64)

With one task or one thread the code runs the tasks itself (382 to 405). `atLz`: to the loop's head (390). `atLa`: to the call of the projection's closure. `atLb`: from its return the row's `Vec` goes to its place, then the next task or the
end. `atLy`: the end of the job (406), on both ways: the length of `P`, and `IN_TASK` is cleared.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- **Directive 382**: ghost 18 is the number of the tasks. -/
def atLz : Cut2 where
  i := 382
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18)]
  words := [fw 1504 (.ptr 0 1688)]

/-- **The loop's head** (390): ghost 19 is the task, 20 its offset in the output, 21 the output. -/
def atLa : Cut2 where
  i := 390
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.rbx, .var 19), (.r12, .var 20), (.r14, .ptr 0 1688), (.r15, .ptr 0 2184)]
  words := [fw 1680 (.ptr 0 408), fw 1688 (.ptr 0 1176), fw 400 (.var 21)]
  ret := 398

/-- **After the closure's return** (398): region 1 is the task's place in the output. -/
def atLb : Cut2 where
  i := 398
  rs := [(17, 7840), (22, 24)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 18), (.rbx, .var 19), (.r12, .var 20), (.r14, .ptr 0 1688), (.r15, .ptr 0 2184), (.rbp, .var 21)]
  words := [fw 2176 (.var 23), fw 2184 (.var 24), fw 2192 (.var 25)]
  aliases := [(mkAdd64 (.var 21) (.var 20), 1, 0)]

/-- **The job's end** (406): region 1 is `IN_TASK`. -/
def atLy : Cut2 where
  i := 406
  rs := [(17, 7840), (20, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 21)]
  words := [fw 464 (.var 18), fw 376 (.var 19), fw 8 (.ptr 1 0)]

sym_walk wLz := run code [(384, 406)] [390, 406] atLz.i atLz.S
sym_walk wLa := run code [] [] atLa.i atLa.S
sym_walk wLb := run code [(405, 390)] [390, 406] atLb.i atLb.S
sym_walk wLy := run code [] [411] atLy.i atLy.S

end

end ProverAsm.Whir.Rec.Zero
