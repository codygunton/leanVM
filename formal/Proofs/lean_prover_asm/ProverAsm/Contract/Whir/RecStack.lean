module

public import ProverAsm.Contract.Whir.RecEntry
import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.BasisFlush
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure1
import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure3
import Bridge.ProverX64V3Clmul.Code.Whir.Closure3Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure02
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure02
import Bridge.ProverX64V3Clmul.Code.Whir.WhirGlueClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.RoundMsgLsbClosure2Closure1
import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb
import Bridge.ProverX64V3Clmul.Code.Whir.WhirAdjacentDots
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb
import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldAndMsgLsb
import Bridge.ProverX64V3Clmul.Code.Whir.FoldAndMsgLsbClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.WhirAccumulateMsgChunksClosure1

/-!
# The stack of the recursive prover's pool jobs

`stackUse` reads from a function's code an upper bound of the stack it takes below its caller: each push, each subtraction from RSP and each alignment of it, and the return address. The
kernel reads it for the twelve jobs that the recursive prover, `round_msg_lsb`, `fold_lsb` and `fold_and_msg_lsb` publish. A job that runs on the publishing thread is below its publisher's
frame and `drain`'s. With both, and the library's `S0`, each job is within `transformStack S0` (`rec_jobs_fit`), so `recStack` is enough for it.

Not here: the sort that job 59 calls, whose recursion its own contract bounds, and the callees of the recursive prover on its own thread.
-/

namespace ProverAsm.Contract.Whir

open Kraken.X64 ProverX64V3Clmul.Whir
open ProverAsm.Runtime (drainFrame)

/-- What one directive takes from the stack: a push `8`, a subtraction from RSP its constant, an alignment of RSP at most its alignment. -/
def stackTaken : Directive → Nat
  | .instr (.regular .W64 .W64 (.push _)) => 8
  | .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))) => k.toNatClampNeg
  | .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k)))) => (-k).toNatClampNeg
  | .instr (.regular .W64 .W64 (.and (.reg (.low .rsp .W64)) (.imm (.int64 k)))) => (-k).toNatClampNeg
  | _ => 0

/-- **The stack of a function without its callees'**, the return address with it. -/
def stackUse (F : List Directive) : Nat := F.foldl (fun n d ↦ n + stackTaken d) 8

/-- The body's frame is `recFrame`. -/
theorem rec_frame : stackUse WhirRecursiveProverWithPreparedBasis.code = recFrame + 8 := by decide +kernel

/-- The jobs, each with its publisher where that is no part of the recursive prover's body, and with the functions that it calls. In order: sites 54 to 57, 59 to 66. -/
def recJobChains : List (List (List Directive)) :=
  [[BasisTermsClosure0.code, BasisFlush.code], [BasisTermsClosure03.code], [BasisTermsClosure02.code], [Closure1Closure0Closure0.code],
    [TransposeForwardNttSparseExtClosure1.code], [Closure0Closure0Closure02.code], [Closure1Closure0Closure02.code], [WhirGlueClosure0.code],
    [TransposeForwardNttSparseExtClosure3.code, Closure3Closure0.code], [WhirRoundMsgLsb.code, RoundMsgLsbClosure2Closure1.code, WhirAdjacentDots.code],
    [WhirFoldLsb.code, Closure0Closure0Closure0.code],
    [WhirFoldAndMsgLsb.code, WhirAccumulateMsgChunksClosure1.code, FoldAndMsgLsbClosure0.code, WhirAdjacentDots.code]]

/-- The numbers: each chain with a dispatch's `192` bytes is within `37936`, the constant of `transformStack`. -/
theorem recJobs_stack : ∀ c ∈ recJobChains, (c.map stackUse).sum + 192 ≤ 37936 := by decide +kernel

/-- **Each job, on the publishing thread, is within `transform`'s stack**: its chain, `drain`'s frame, a trampoline's `64` and the library. -/
theorem rec_jobs_fit (S0 : Nat) : ∀ c ∈ recJobChains, (c.map stackUse).sum + drainFrame + 64 + S0 ≤ ProverAsm.Commit.X64.Keep.transformStack S0 := by
  intro c hc
  have h1 := recJobs_stack c hc
  have h2 := (ProverAsm.Commit.X64.Keep.stack_eqs S0).2.2.1
  have h3 : drainFrame = 128 := rfl
  omega

#guard_axioms rec_frame
#guard_axioms rec_jobs_fit

end ProverAsm.Contract.Whir
