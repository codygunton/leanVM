import ProverX64V3Clmul.Shim.ProveJoin.ToPacketTarget
import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverAsm.Runtime.X64.BuildStage
import ProverAsm.Witness.X64.Tramp.Run.Stops
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# C5.08 from its open pieces (x86-64)

`packetEach_of`: if the open pieces hold, each execution of `leanvm_prover_prove` from a legal entry comes to the packet at 3748 through all cuts from 2656 on, or to an end with a name (`PacketEach`). The open
pieces are the premises of this one theorem, and nothing else of the code is assumed:

- `FrontNamed`: an execution with a stop before the build, which `RunStop` lists, comes to an end with a name or to the end of the build;
- `BuildNamed`: the same for an execution with a stop of the build;
- `RefusedCause`: the same for an execution in which Prove returned with status 4 before `cpu::prove`'s call, so this status has a failed request for memory as its cause;
- `PoolKept`: the pool at the end of the build is the one of the entry, or for a call that found none it has the count of threads of `TOPOLOGY`, and each thread has its block.

`RunStop` and a stop of the build are states that can also be met after the end of the build, so the pieces may not ask for a stop before it. Two ends of `BuildEach` are none here: Prove's return with status 18 is refuted
(`StackTooLarge.no_witness`), and so is status 16, as the rate is taken.

The ends of `start`, `execute_with`, `layout_of` and `mle_eval_par` name the callee whose run is at a failed allocation (`failed`). They do not name the call of the C library that failed.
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
- `cd`, `ka`, `kR`, `ko`, `kr`, `ke`: the places of `prove_execution`, `__rust_alloc`, the claim of `witness::run`'s dispatch, `execute_once`, `segments::run` and the memory walk; `kn` to `kh`: those of `CommitPlaces`. -/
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

/-- **A callee whose run is at a failed allocation.** -/
def failed (l : Label) : SubSite := SubSite.place l AllocAbort

/-- **The stages before the build**: `start`, `execute_with` and `layout_of`, and the two setups with a failed allocation as the stop of `TOPOLOGY`'s. -/
def frontStages : List Stage :=
  [⟨[], [failed ProverX64V3Clmul.Shim.startLabel, failed executeWithLabel, failed ProverAsm.Contract.Bus.Callees.layoutOfLabel], []⟩,
    ⟨[], [⟨topologyInitLabel, fun _ => TopologyInitEnd AllocAbort⟩, ⟨poolInitLabel, PoolInitEnd⟩], []⟩]

/-- **All stages of a call of Prove to 3748.** -/
def PacketCall.stages (c : PacketCall) : List Stage := frontStages ++ buildStage (ProverAsm.Witness.X64.Tramp.Run.runCalls c.kR) c.cd c.ka :: commitStages c.cd c.kn c.ks c.kf c.kg c.kc c.kv c.kh

/-- **A named stop** of the call, for the run from `s0`. -/
def PacketCall.Stop (c : PacketCall) (s0 st : MachineState) : Prop := ∃ G ∈ c.stages, StageStop G s0 st

/-- **Prove returned with status 4**: a request for memory failed. -/
structure PacketCall.Refused (c : PacketCall) (st : MachineState) : Prop where
  back : RetOf (fun _ d => ProverAsm.Statement.status d = 4) c.b.m0 st
  cause : ∃ call ret, Reaches ⟨c.b.m0, Host.addrOf c.b.k⟩ call ∧ Reaches call ret ∧ Reaches ret st ∧ RetOf (fun _ _ => True) call.data ret ∧
    ((((call.pc = Kraken.label! ("malloc" : Label) ∧ 0 < (reg call.data .rdi).toNat) ∨
        (call.pc = Kraken.label! ("calloc" : Label) ∧ 0 < (reg call.data .rdi).toNat * (reg call.data .rsi).toNat) ∨
        (call.pc = Kraken.label! ("realloc" : Label) ∧ 0 < (reg call.data .rsi).toNat)) ∧ reg ret.data .rax = 0#64) ∨
      (call.pc = Kraken.label! ("posix_memalign" : Label) ∧ 0 < (reg call.data .rdx).toNat ∧ (reg ret.data .rax).setWidth 32 ≠ 0))

/-- **The pool at the end of the build**, with `T` threads at `pool` and the runtime at `σ`, against the entry: a count that `TOPOLOGY` has stays; a pool that is there stays, with its threads; and a call that
finds none makes the threads that it has more. `few`: the pool has a record for each thread, so there are fewer than `2^56`. -/
structure PacketCall.PoolSame (c : PacketCall) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (built : MachineState) : Prop where
  few : FewThreads T
  count : ∀ T0, TopologyAt T0 c.b.m0.dmem → T = T0
  threads : ¬ PoolUninit c.b.m0.dmem → SameThreads c.b.σ₀ σ
  one : T = 1 ∨ 2 ≤ T ∧ PoolAt pool wp T built.data.dmem ∧ (PoolUninit c.b.m0.dmem → ∀ i, 0 < i → i < T → c.b.σ₀.tls i = 0 ∧ σ.tls i ≠ 0) ∧
    (¬ PoolUninit c.b.m0.dmem → PoolAt pool wp T c.b.m0.dmem)

/-- The facts at the end of the build for the call, with the state's own parameters. -/
def PacketCall.Built (c : PacketCall) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (msg : List K) (st : MachineState) : Prop :=
  ∃ p len w, AtBuildEnd c.cd c.b.rt (execStack c.b + 8) σ T pool wp c.tb c.off sc msg c.x c.W p len w st

/-- **`start` got no random bytes** in the execution `r`: the system refused them, or they are asked again for ever, or a request has no answer. -/
def PacketCall.NoRandom (c : PacketCall) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop :=
  ProverX64V3Clmul.Shim.StartK.StartRefusedAt c.b V e r i ∨ ProverX64V3Clmul.Shim.StartK.StartEndlessAt c.b e r i ∨ ProverX64V3Clmul.Shim.StartK.StartBlockedAt c.b r i

/-- **An end with a name of the execution `r` at the place `i`**: a named stop, or a return with status 4 after a failed request for memory, or no random bytes. -/
def PacketCall.Ended (c : PacketCall) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) (i : Nat) : Prop :=
  c.Stop (r 0) (r i) ∨ c.Refused (r i) ∨ c.NoRandom V e r i

/-- **The end of the build, or an end with a name**, at some place of `r`. -/
def PacketCall.Comes (c : PacketCall) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop :=
  ∃ i, (∃ σ T pool wp sc msg, c.Built σ T pool wp sc msg (r i)) ∨ c.Ended V e r i

/-- **`r` is an execution of the call from its entry**, and the five functions for random bytes do in it what their contracts say, if they return. -/
structure PacketCall.Run (c : PacketCall) (V : ProverAsm.Runtime.Hrk.Seen) (e : BitVec 64) (r : Nat → MachineState) : Prop where
  trace : Trace r
  start : r 0 = ⟨c.b.m0, Host.addrOf c.b.k⟩
  random : ProverAsm.Runtime.Hrk.HrkCallsOn r c.b.rt c.b.rt.budget e V

/-- **C5.08 on each execution.** `r` comes to the end of the build, and each way on from there goes through all cuts to the packet at 3748 (`CommitRun`), or to a named stop; or `r` has an end with a name. -/
def PacketEach : Prop :=
  ∀ c : PacketCall, c.Legal → ∀ V e r, c.Run V e r →
    ∃ i, (∃ σ T pool wp sc msg, c.Built σ T pool wp sc msg (r i) ∧ c.PoolSame σ T pool wp (r i) ∧
        CommitRun (c.Stop (r 0)) c.cd c.kc c.b.rt (execStack c.b + 8) T pool wp (c.tb + addrOf workerIdDtpoffLabel) sc msg (fiatShamirIv (bytecodeWords c.x.prog))
          (publicInputDigest c.x.input) (r i)) ∨ c.Ended V e r i

/-! ## The open pieces -/

/-- **An execution with a stop before the build comes to the end of the build or to an end with a name.** -/
def FrontNamed : Prop :=
  ∀ c : PacketCall, c.Legal → ∀ V e r, c.Run V e r → ∀ i,
    RunStop .alloc (TopoOwn r c.b.rt c.tb) (PoolOwn r c.b.rt c.tb c.off) AllocCause (ProverX64V3Clmul.DispKit.Runs Host.exe ⟨c.b.m0, Host.addrOf c.b.k⟩) c.b c.tb c.off c.cd (r i) → c.Comes V e r

/-- **An execution with a stop of the build comes to the end of the build or to an end with a name.** -/
def BuildNamed : Prop :=
  ∀ c : PacketCall, c.Legal → ∀ V e r, c.Run V e r → ∀ j i, j ≤ i → (r j).pc = Host.addrOf (c.cd + 118) →
    BuildStopOf (PoolOwn r c.b.rt c.tb c.off) c.b.rt c.cd c.tb c.off (r j).data (r i) → c.Comes V e r

/-- **An execution in which Prove returned with status 4 before `cpu::prove`'s call comes to the end of the build or to an end with a name.** -/
def RefusedCause : Prop :=
  ∀ c : PacketCall, c.Legal → ∀ V e r, c.Run V e r → ∀ i, EarlyBack (Block := Unit) noRun c.b c.tb c.off c.M c.x (r i) → ProverAsm.Statement.status (r i).data = 4 → c.Comes V e r

/-- **An execution that comes to the end of the build comes there with the pool of the entry**, or with the one that the call made. -/
def PoolKept : Prop :=
  ∀ c : PacketCall, c.Legal → ∀ V e r, c.Run V e r → ∀ i σ T pool wp sc msg, c.Built σ T pool wp sc msg (r i) →
    ∃ i σ T pool wp sc msg, c.Built σ T pool wp sc msg (r i) ∧ c.PoolSame σ T pool wp (r i)

/-- **C5.08 from its open pieces.** -/
theorem packetEach_of (hfront : FrontNamed) (hbuild : BuildNamed) (hrefused : RefusedCause) (hpool : PoolKept) : PacketEach := by
  intro c L V e r hr
  suffices h : c.Comes V e r by
    obtain ⟨i, ⟨σ, T, pool, wp, sc, msg, hb⟩ | h⟩ := h
    · obtain ⟨i, σ, T, pool, wp, sc, msg, hb, hp⟩ := hpool c L V e r hr i _ _ _ _ _ _ hb
      obtain ⟨p, len, w, hb'⟩ := id hb
      exact ⟨i, .inl ⟨σ, T, pool, wp, sc, msg, hb, hp, hb'.run (N := c.Stop (r 0)) (fun G hG st hs => ⟨G, by simp only [PacketCall.stages, List.mem_append, List.mem_cons]; exact .inr (.inr hG), hs⟩)
        L.listed L.more L.body L.commit L.library rfl L.rate.2 hp.few (ProverAsm.Runtime.Runs.reaches (hr.trace.runs (Nat.zero_le i)))⟩⟩
    · exact ⟨i, .inr h⟩
  obtain ⟨szs, secs, sp, sq, sv, hsecs⟩ := L.secs
  rcases prove_to_buildEnd_each (C₀ := noRun (Block := Unit)) (md := .alloc) L.fits L.listed L.more L.shim L.body L.once L.run L.walk L.link hsecs L.execLink L.execOnly L.tables L.library
    L.profile L.walkStack L.workerStack L.onceStack ⟨L.call.hyp.align, L.call.hyp.df⟩ L.call L.keptOff L.valid L.rate L.halts c.Rp L.replay L.witness hr.trace hr.start hr.random L.mask with
    ⟨i, σ, T, pool, wp, sc, msg, p, len, w, hb⟩ | h
  · exact ⟨i, .inl ⟨σ, T, pool, wp, sc, msg, p, len, w, hb⟩⟩
  cases h with
  | build le start stop => exact hbuild c L V e r hr _ _ le start stop
  | @early i back =>
    have hbuf : ¬ (c.b.cap ≠ 0 ∧ c.b.buf.toNat = 0) := fun ⟨h1, h2⟩ => (L.call.hyp.output.2.2.2.2 h1).1 (BitVec.eq_of_toNat_eq h2)
    have hρ := L.rate
    exact hrefused c L V e r hr i back ((noRun_status L.valid (by omega) hbuf back.ret.2.2.2.2.1).resolve_right fun h => h.1 hρ)
  | late made run back => exact nomatch (back.large.no_witness L.valid made run L.halts c.Rp L.replay).symm.trans L.witness
  | listed stop => exact hfront c L V e r hr _ stop
  | @random i h => exact ⟨i, .inr (.inr (.inr h))⟩

end

#guard_axioms packetEach_of

end Deployment.C5.Target
