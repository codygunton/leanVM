module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtCall
public import ProverX64V3Clmul.Execute.ExecOnce.PoolSetupAtBuild
import ProverX64V3Clmul.Execute.ExecOnce.SetupsKnown
import ProverAsm.Heavy

/-!
# P.05 for one given execution, with the ends of the pool's setup by name (x86-64)

`PoolAtCall` with the stop of the setup inside the build in the same set `Ep` as the stops of the setups before 118.

- `CallEnds.start_mono`, `PublicationEnds.start_mono`: what is known at 118 may be replaced by what follows from it;
- **`PoolAtCall.setup_program`, `PoolAtCall.setup_prove`**: from `pool_at_program` and `pool_at_prove`, with their premise on the setups;
- **`pool_at_prove_known`**: Prove, with the ends of the setup by name everywhere (`SetupEndOn`). Two of its premises have no supplier for a process: few threads at each entry of the setup (`hfew`), and the contract of a new thread's start (`SpawnExternal`). `TOPOLOGY`'s setup ends at any end of its contract (`TopologyInitEnd`); it does not run in the build.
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

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {y : WalkState GPow} {es : List Emit} {Y Y' : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop}

theorem PoolAtCall.mono {rt : Runtime} {P Q : Prop} (h : PoolAtCall rt Sw tb cell off P) (f : P → Q) : PoolAtCall rt Sw tb cell off Q :=
  ⟨h.setup, h.wait, h.holeWait, h.claimLib, h.coldProgress, h.segments, h.inlineEntry, h.inlineExit, h.buildEntry, h.coldSetup, h.freshPlacement, h.preservePlacement, h.appendReturn, f h.ends⟩

theorem CallEnds.start_mono {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Ef : MachineState → Prop} {Ly : MachineData → Nat → Nat → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {c : Nat} {tp : Bool} (hY : ∀ z σB pi hold a M, Y z σB pi hold a M → Y' z σB pi hold a M)
    (h : CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X Y x σ program bl m c tp) : CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X Y' x σ program bl m c tp := by
  cases h with
  | reached at_ clean cleanF => exact .reached (at_.mono (fun _ _ ↦ id) hY) clean cleanF
  | layoutStop at23 at69 order stop first before => exact .layoutStop at23 at69 order stop first before
  | publishedStop at23 order stop first before => exact .publishedStop at23 order stop first before
  | stopped order serial stop first before unpublished => exact .stopped order serial stop first before unpublished
  | faultStop order fails run stop first before => exact .faultStop order fails run stop first before

theorem PublicationEnds.start_mono {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Ly : MachineData → Nat → Nat → Prop} (hY : ∀ z σB pi hold a M, Y z σB pi hold a M → Y' z σB pi hold a M)
    (h : PublicationEnds r Block N Et Ep Ly kp ke b tb off R M t Y x) : PublicationEnds r Block N Et Ep Ly kp ke b tb off R M t Y' x := by
  cases h with
  | early order started back status => exact .early order started back status
  | startup stop first before => exact .startup stop first before
  | rate at_ bad after => exact .rate at_ bad after
  | rateStop at_ bad order stop first before => exact .rateStop at_ bad order stop first before
  | called at_ taken ends => exact .called at_ taken (ends.start_mono hY)

/-- **`pool_at_program`'s record with the setup's stop in the build in `Ep`.** -/
theorem PoolAtCall.setup_program {So : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Ef : MachineState → Prop} {Ly : MachineData → Nat → Nat → Prop} {H0 : BitVec 64 → Prop} {X : Nat → Nat → Prop} {c : Nat} (hl : ListPlaced) (hm : MorePlaced)
    (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    (h : PoolAtCall b.rt Sw tb cell off (CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X (PoolStartAt r b ke tb off x) x σ program bl m c)) :
    PoolAtCall b.rt Sw tb cell off (CallEnds r Block N Et Ep Ef Ly kp ke b tb off H0 X (PoolSetupStartAt Ep r b ke tb off x) x σ program bl m c) :=
  h.mono (CallEnds.start_mono fun _ _ _ _ _ _ ↦ PoolStartAt.setup (runCode hl hm hke) B hr hbase fun _ ↦ hN)

/-- **`pool_at_prove`'s record with the setup's stop in the build in `Ep`.** `Q`: `start`'s refusals. -/
theorem PoolAtCall.setup_prove {So : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} {Ly : MachineData → Nat → Nat → Prop} {Q : Prop} (hl : ListPlaced) (hm : MorePlaced)
    (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hN : SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    (h : PoolAtCall b.rt Sw tb cell off (PublicationEnds r Block N Et Ep Ly kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ Q)) :
    PoolAtCall b.rt Sw tb cell off (PublicationEnds r Block N Et Ep Ly kp ke b tb off R M t (PoolSetupStartAt Ep r b ke tb off x) x ∨ Q) :=
  h.mono (Or.imp_left (PublicationEnds.start_mono fun _ _ _ _ _ _ ↦ PoolStartAt.setup (runCode hl hm hke) B hr hbase fun _ ↦ hN))

/-- **P.05 for one given execution of Prove, with the ends of `POOL`'s setup by name**, before 118 and inside the build. `hfew` and `H` have no supplier for a process. -/
theorem pool_at_prove_known {V : Hrk.Seen} {eno : BitVec 64} {Sp S0 k0 k1 kl St lib : Nat} {At : Attrs} {Ks : PthreadKeys} {W : MachineState → Prop}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb cell off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- `POOL`'s setup: few threads at each entry of it on `r`, its placed code, its stack in the library's, and the contracts of what it calls. `W`: the ends of a new thread's start.
    (hfew : ∀ p T, (r p).pc = Kraken.label! poolInitLabel → TopologyAt T (r p).data.dmem → T < threadCap) (hpb : initStack Sp ≤ b.rt.budget) (hp0 : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hloop : LoopPlaced kl) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal b.rt Sp S0 off At Ks St lib W)
    (hS : S0 + 400 ≤ Sp) (hS' : 416 ≤ Sp) (hmal : MallocSpec b.rt S0) (hre : ReallocSpec b.rt S0) (hpos : PosixMemalignSpec b.rt Sp) (hmc : MemcpySpec b.rt S0) (hcxa : CxaThreadAtexitSpec b.rt S0)
    (htls : TlsGetAddrSpec b.rt Sp tb) (hplt : PltJmp "__tls_get_addr")
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PoolAtCall b.rt Sw tb cell off (PublicationEnds r Block PagesOf (TopoOwn r b.rt tb) (SetupEndOn kl W b.rt tb off r) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolSetupStartAt (SetupEndOn kl W b.rt tb off r) r b ke tb off x) x ∨
      ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k) := by
  obtain rfl := I.cellEq
  exact (poolAtCall_of hl B (publication_ends_known hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hr hbase h0 hL hmask hT0 hfew hpb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt hrep)).setup_prove hl hm hke B hr hbase
    (setupsEnd_known hr hbase B hfew hpb hp0 hp1 hloop hP H hS hS' hmal hre hpos hmc hcxa htls hplt)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PoolAtCall.setup_program
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.PoolAtCall.setup_prove
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_prove_known
