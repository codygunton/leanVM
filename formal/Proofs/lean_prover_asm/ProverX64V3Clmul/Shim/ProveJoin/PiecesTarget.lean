import ProverX64V3Clmul.Shim.ProveJoin.ToPacketTarget
import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverAsm.Runtime.X64.BuildStage
import ProverAsm.Witness.X64.Tramp.Run.Stops
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# One call of Prove for C5.08 (x86-64)

`PacketCall`: a call of `leanvm_prover_prove` with its input, the execution and the witness of the specification, and the places of the code. `PacketCall.Legal`: what it asks of the placed code, the linked file, the library and the state at the entry.
`ProverEnd.packetCall_runs` and `ProverEnd.packetCall_runs_warm` are calls that meet it. The text is in `EachTarget.lean`.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Trace PoolOwn TopoOwn)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **One call of `leanvm_prover_prove`** with the input `x`, whose execution is `ex` and whose reference witness is `W`.

- `b`: the entry's state, the runtime, the stack; `tb`, `off`: the thread's block of thread-local storage and the place of `SCRATCH` in it; `M`, `t`: what an earlier call keeps;
- `Sw`, `S`, `Sc`: the stacks of a worker, of `execute_once`'s callees and of the walk;
- `cd`, `ka`, `kR`, `ko`, `kr`, `ke`: the places of `prove_execution`, `__rust_alloc`, the claim of `witness::run`'s dispatch, `execute_once`, `segments::run` and the memory walk; `kn` to `kh`: those of `CommitPlaces`; `kl`: that of `layout_of`. -/
structure PacketCall where
  b : ProverX64V3Clmul.Shim.Ctx
  x : ProverAsm.Statement.Input
  ex : Execution x.prog
  Rp : ReplayFacts x.prog x.input ex
  W : LeanVM.Prover.Witness
  R : BitVec 64 → Prop
  tb : BitVec 64
  off : Nat
  M : BitVec 64 → Prop
  t : Option ProverX64V3Clmul.Hints.GPowHdr
  Sw : Nat
  S : Nat
  Sc : Nat
  cd : Nat
  ka : Nat
  kR : Nat
  ko : Nat
  kr : Nat
  ke : Nat
  kn : Nat
  ks : Nat
  kf : Nat
  kg : Nat
  kc : Nat
  kv : Nat
  kh : Nat
  kl : Nat

section
variable [Host]

/-- **A legal call**: the placed code, the linked file, the library with its stacks, the state at the entry with a valid input at a rate that is taken, and the reference witness. `fits`: no
instruction's hints look at more than `2 ^ 30 - 8` cells; `ValidInput` does not give it. `profile`: `DBG_PROF` is not set. -/
structure PacketCall.Legal (c : PacketCall) : Prop where
  listed : ListPlaced
  more : MorePlaced
  shim : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.b.k
  body : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code c.cd
  alloc : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code c.ka
  blocks : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code c.kR
  once : Placed ExecuteExecuteOnce.code c.ko
  run : Placed SegmentsRun.code c.kr
  walk : Placed ExecuteMem.code c.ke
  commit : CommitPlaces c.kn c.ks c.kf c.kg c.kc c.kv c.kh
  layout : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code c.kl
  link : ProveLink
  secs : ∃ (szs : Sizes) (secs : List (FlatSec Instr ConstExpr)) (sp sq sv : FlatSec Instr ConstExpr), LayoutSecs szs secs sp sq sv
  execLink : ExecLink
  execOnly : ExecOnlyAt c.b.σ₀ c.tb (ProverX64V3Clmul.Shim.frameSize + c.b.S) 1 c.R c.b.buf c.b.cap c.b.m0
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  library : ProveLibraryDf c.b.rt c.b.S c.Sw (c.S + segRunFrame + frameSize) c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off
  profile : GetenvDbgProfSpec c.b.rt c.b.rt.budget
  walkStack : c.b.rt.budget + 6128 ≤ c.Sc
  workerStack : c.Sc + SegRun.workerFrame ≤ c.Sw
  onceStack : c.Sc + SegRun.workerFrame + drainFrame + 232 ≤ c.S + WalkMem.walkFrame
  call : LegalCall c.b c.x c.R c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off c.M c.t
  keptOff : ∀ q, c.M q → ¬ InRegions ProverX64V3Clmul.Execute.ExecOnce.execOnly.readOnly q
  valid : ProverAsm.Statement.ValidInput c.x
  rate : 1 ≤ c.x.rho ∧ c.x.rho ≤ 4
  fits : ProverAsm.Model.Segments.eventsFit c.x.adv = true
  halts : Exec.execute c.x.prog c.x.input c.x.adv = .ok c.ex
  replay : ReplayParts c.x.prog c.x.input c.x.adv c.ex c.Rp.steps
  witness : witness? c.x.prog c.x.input c.ex = some c.W
  mask : ProverAsm.Runtime.Hrk.PathMaskAt c.b.m0.dmem

end

end Deployment.C5.Target
