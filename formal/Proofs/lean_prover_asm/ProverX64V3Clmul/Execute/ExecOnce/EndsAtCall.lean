module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtCallNamed
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEnds
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
import ProverAsm.Heavy

/-!
# The end statements for one given execution of a call, with no free set of ends (x86-64)

`program_ends`, `publication_ends` and `pool_at_prove` take the sets `Et`, `Ep` of the setups' ends as parameters. They hold also for the set of all states, and say little then. **These are the statements to read**: the ends are those of a setup that the execution `r` itself calls (`TopoOwn`, `PoolOwn`), also inside the build.

- **`program_ends_run`**: a Rust caller's call of `cpu::prove`; **`program_ends_set_run`**: the same with `TOPOLOGY` set at the entry, where a run that halts has no listed stop inside its setup;
- **`pool_at_program_run`**, **`pool_at_prove_run`**: P.05 in one record with these ends, for a Rust caller and for Prove. `publication_ends_run` is P.08 for Prove.

**What they do not say.**
- Which stop entry it is inside a setup: any that the trusted contract allows.
- The number of pages exactly: it is the model's, or one more if the cells fill their last page (`PagesOf`). That is not decided.
- What follows 2656 in the good case, so nothing of the return with a proof.
- In `publishedStop`: where after 23 the execution was. By the proof it is in the call of `layout_of`, or this state at 23 is not the one that the proof went through.

**`hrep`**, the replay of an execution, is a theorem outside this package (`replayParts_of_execute`, `prover_end`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Callees Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff PoolOwn SetupEndOn SetupsEnd TopoOwn Trace)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)
open Wave0.Runtime

public section

section
variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **One given execution of a Rust caller's call of `cpu::prove`**, for any valid input, with the setups' ends in calls that it makes. -/
theorem program_ends_run
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallEnds r Block PagesOf (TopoOwn r rt tb) (PoolOwn r rt tb off) (TopoOwn r rt tb) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolSetupStartAt (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  (program_ends hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 fun _ ↦ setupsEnd_run (b := (progCtx kp rt T σ m)) hr hbase B).ends.start_mono fun _ _ _ _ _ _ ↦ PoolStartAt.setup (b := (progCtx kp rt T σ m)) (runCode hl hm hke) B hr hbase fun _ ↦ setupsEnd_run (b := (progCtx kp rt T σ m)) hr hbase B

/-- **The same where `TOPOLOGY` is set at the entry** (`hT`, which no caller is shown to meet): for a run that halts no listed stop is inside its setup. -/
theorem program_ends_set_run
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- `TOPOLOGY` is set at the entry. No caller is shown to meet this.
    (hT : TopologySet m.dmem)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    CallEnds r Block PagesOf (fun _ ↦ False) (PoolOwn r rt tb off) (TopoOwn r rt tb) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolSetupStartAt (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 true :=
  (program_ends_set hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hT hrep hr hbase h0 fun _ ↦ setupsEnd_run (b := (progCtx kp rt T σ m)) hr hbase B).ends.start_mono fun _ _ _ _ _ _ ↦ PoolStartAt.setup (b := (progCtx kp rt T σ m)) (runCode hl hm hke) B hr hbase fun _ ↦ setupsEnd_run (b := (progCtx kp rt T σ m)) hr hbase B

/-- **P.05 for one given execution of a Rust caller's call of `cpu::prove`**, with the setups' ends in calls that it makes. -/
theorem pool_at_program_run
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf rt T Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec rt rt.budget)
    (h1 : rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The state at the call, and the program is the input's.
    (I : ProgramCall ProverAsm.Model.End.Repr.shimShape rt T σ x program bl tb off H m) (hM : ProverX64V3Clmul.Shim.StartProgram x program)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- `r` is one execution from `cpu::prove`'s entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩) :
    PoolAtCall rt Sw tb (tb + addrOf workerIdDtpoffLabel) off
      (CallEnds r Block PagesOf (TopoOwn r rt tb) (PoolOwn r rt tb off) (TopoOwn r rt tb) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolSetupStartAt (PoolOwn r rt tb off) r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0) :=
  poolAtCall_of hl B (program_ends_run hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0)

end

section
variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {y : WalkState GPow} {es : List Emit}

/-- **P.05 for one given execution of Prove**, for a valid input and any rate below `2 ^ 32`, with the setups' ends in calls that it makes; or a request for random bytes that is refused, asked again for ever, or does not return.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem pool_at_prove_run {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PoolAtCall b.rt Sw tb cell off
      (PublicationEnds r Block PagesOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolSetupStartAt (PoolOwn r b.rt tb off) r b ke tb off x) x ∨
        ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k) :=
  by
  obtain rfl := I.cellEq
  exact (poolAtCall_of hl B (publication_ends_run hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 hrule I hMx hv hrate hr hbase h0 hL hmask hT0 hrep)).setup_prove hl hm hke B hr hbase (setupsEnd_run hr hbase B)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.program_ends_set_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_program_run
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_prove_run
