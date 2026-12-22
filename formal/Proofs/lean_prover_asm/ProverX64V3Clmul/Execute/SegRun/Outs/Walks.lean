module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Outs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The outputs' drop (x86-64): the walks from the cuts (`Outs.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteRunVec

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entry.S

sym_walk wLoop := run code (jumpTable code) cuts loop.i loop.S

sym_walk wAfter := run code (jumpTable code) cuts after.i after.S

/-! ## The walks' leaves -/

@[expose] public section

/-- A tail call's leaf (`jmpq *free@GOTPCREL`): RSP back at the entry's, the callee-saved registers
the caller's, the writes in `lim`, in the frame below the return address. -/
def tailOk (fsz : Nat) (A : Cut) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  S.reg .rsp == some (.ptr 0 fsz) && (A.rs[0]?.map (·.1)) == some 17 &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)) &&
    writesWithin S lim && lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ fsz)

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- The loop's next output: the outputs left one fewer, output `i + 1`. -/
def σNext : List (Nat × Sym) :=
  [(31, .var 31), (32, .bin .sub .W64 (.var 32) (.lit 1)), (33, .bin .add .W64 (.lit 584) (.var 33))]

/-- The loop's first output, from the `Vec`. -/
def σFirst : List (Nat × Sym) := [(31, .load 1 8 8), (32, .load 1 16 8), (33, .load 1 8 8)]

end

public section

theorem ok_ent :
    exitOk frameSize entry.toCut wEnt.S0 (.var 16) lim0 = true ∧
    tailOk frameSize entry.toCut wEnt.S1 lim0 = true ∧ wEnt.S1.reg .rdi = some (.load 1 8 8) ∧
    edgeOk2 σFirst entry loop 3 wEnt.S2 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered σFirst [] entry loop) = true := by
  heavy_decide

theorem ok_loop :
    exitOk frameSize loop.toCut wLoop.S0 (.var 16) lim0 = true ∧
    tailOk frameSize loop.toCut wLoop.S1 lim0 = true ∧ wLoop.S1.reg .rdi = some (.var 31) ∧
    edgeOk2 σNext loop loop 3 wLoop.S2 lim0 = true ∧
    (loop.dirty ++ lim0).all (covered σNext [] loop loop) = true ∧
    callOk2 [] [] [] loop after 3 wLoop.S3 [(0, 0, 8), (0, 0, frameSize)] [] [] = true ∧
    (loop.dirty ++ [(0, 0, 8), (0, 0, frameSize)]).all (covered [] [] loop after) = true ∧
    wLoop.S3.reg .rsp = some (.ptr 0 0) ∧ wLoop.S3.reg .rdi = some (.var 33) := by
  heavy_decide

theorem ok_after :
    exitOk frameSize after.toCut wAfter.S0 (.var 16) lim0 = true ∧
    tailOk frameSize after.toCut wAfter.S1 lim0 = true ∧ wAfter.S1.reg .rdi = some (.var 31) ∧
    edgeOk2 σNext after loop 3 wAfter.S2 lim0 = true ∧
    (after.dirty ++ lim0).all (covered σNext [] after loop) = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Outs
