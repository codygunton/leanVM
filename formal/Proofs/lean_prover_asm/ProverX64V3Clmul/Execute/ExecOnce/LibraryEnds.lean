module

public import ProverX64V3Clmul.Execute.ExecOnce.ExecutionPath
public import ProverX64V3Clmul.Execute.ExecOnce.FixedAtProve
public import ProverX64V3Clmul.Execute.ExecOnce.LinksAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.ProveWitness
public import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
public import ProverX64V3Clmul.Runtime.LibraryContracts
import ProverAsm.Heavy

/-!
# P.05 to P.08 from the contracts of the C library (x86-64)

Each theorem here is one from Prove's entry with `LibraryContracts` in the place of `RuntimeContracts`: the setups of `TOPOLOGY` and `POOL`, which the older
form takes as contracts, are proved. `ProveStacks` has the bounds on the stacks that `ProveLibraryDf` had. All other premises are unchanged. The conclusions are the same.

| target | theorem | the older form |
|---|---|---|
| P.05 | `p05_fixed_library`, `p05_fixed_at_prove_library` | `p05_fixed`, `p05_fixed_at_prove` |
| P.06 | `seed_at_prove_library`, `events_at_prove_library` | `seed_at_prove`, `events_at_prove` |
| P.07 | `prove_links_library` | `prove_links` |
| P.08 | `publication_ends_library`, `prove_execution_path_library` | `publication_ends_run`, `prove_execution_path` |
| the build's cuts | `prove_witness_library` | `prove_witness_kept` |

Any other theorem with `ProveLibraryDf` takes `C.prove hl hS` for it.

**Not said**: `LibraryContracts` lists the premises on pinned code that stay (`drain`, a new thread's start). It is not shown for a real C library. Nor is it said what follows an end of `POOL`'s setup. By reading, and not proved: after
a refused thread the code prints a message and calls `std::process::abort` (`pool` in `crates/prover/parallel/src/lib.rs`).
-/

namespace Frozen.P05

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TausFit BuildPreHeld)
open ProverAsm.Contract.Prove.EntryImage hiding LinkOk ImageLink PoolPlaces PoolWarm ReadyState LeftReady SetUp
open Wave0.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverX64V3Clmul.DispKit (LibraryContracts LibraryShape)

public section

variable [Host] {Sw off : Nat} {tb : BitVec 64}

/-- **P.05's text**, with `rt.budget` bytes of stack, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more. -/
theorem p05_fixed_library {rt : Runtime} {L : LibraryShape rt} (hl : ListPlaced) (C : LibraryContracts rt L Sw tb off) (ho : ScratchDtpoff off) :
    P05Setup rt rt.budget tb off ∧ P05Wait rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off ∧ P05HoleWait rt rt.budget Sw (tb + addrOf workerIdDtpoffLabel) off ∧
      Wave0.Runtime.P05ClaimLib rt tb (tb + addrOf workerIdDtpoffLabel) off ∧ P05DispatchFixed rt rt.budget tb (tb + addrOf workerIdDtpoffLabel) off ∧
      (∀ Sbuild, P05BuildEntryFrozen rt Sbuild tb off) ∧ (∀ Si, rt.budget ≤ Si → ProverX64V3Clmul.Shim.PoolEntry.BuildColdSetupTight rt Si tb off) ∧
      P05FreshPlacementFrozen rt rt.budget tb off ∧ P05PreservePlacement rt (tb + addrOf workerIdDtpoffLabel) ∧
      P05JoinedReturnFixed rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off :=
  p05_fixed C.worker rfl ho (C.runtime hl)

end

end Frozen.P05

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (eventsFit)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt Seen)
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul
open ProverX64V3Clmul.DispKit (Later NamedSetupStop Runs SetupConditions Trace later_of_eventually)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (StartPreK startWrites StartRefusedAt StartEndlessAt StartBlockedAt)
open ProverX64V3Clmul.DispKit (LibraryContracts LibraryShape ProveStacks)

public section

variable [H : Host] {off Sw kl : Nat} {b : ProverX64V3Clmul.Shim.Ctx} {Lc : LibraryShape b.rt} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb eno : BitVec 64} {V : Seen} {S Sc cd k ks ke : Nat} {ex : Execution x.prog} {r : Nat → MachineState}

/-- **P.06, the seed of the run**, from the C library's contracts. `hC`: only for a process with no pool, and only for the names of the setups' ends. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem seed_at_prove_library (Block : Type)
    -- The linked file and its image.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: an approved limit.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- One execution from the entry, and its calls that ask for random bytes.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- Only for a process with no pool.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩) :
    (RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off ∧ GetenvDbgProfSpec b.rt b.rt.budget ∧ SeedLinked pinnedFns ∧ ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off ∧ SeedStacks b.S b.rt.budget Sw) ∧
      (∃ i, StartMeets b.rt b.S b.rt.budget tb x V eno r i) ∧
      ∃ n, (∃ p c seg w, OnceMeets b.rt b.rt.budget tb (tb + addrOf workerIdDtpoffLabel) off kl x p c seg w (r n)) ∨ BeforeOnce Block b tb off M x V eno r n :=
  Frozen.P06.seed_at_prove Block hl hm hp hcd hpl hks hke L hlk hxo hmask hT0 (C.prove hl hS) hge h1 h2 h3 hrule I hMx hv hρ hex hr hbase h0 hL hC

/-- **P.06, the events of the run**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem events_at_prove_library (Block : Type)
    -- An approved limit: each segment has room for its events.
    (hf : eventsFit x.adv = true)
    -- The linked file and its image.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) (hpl : Placed ExecuteExecuteOnce.code k)
    (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hge`: an approved limit.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hA : ProverX64V3Clmul.DispKit.LibraryAnswers b.rt b.rt.budget tb) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- One execution from the entry, and its calls that ask for random bytes.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hL : HrkCallsOn r b.rt b.rt.budget eno V)
    -- Only for a process with no pool.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)
    -- The linkage table's entry of `__tls_get_addr` does not pass the launch of a dispatch, and the setup of `POOL`, with no pool, not the join.
    (hplt : @PltJmp (ProverX64V3Clmul.DispKit.cutHost H (ks + 2006)) "__tls_get_addr") (hcode : PoolUninit b.m0.dmem → ProverX64V3Clmul.DispKit.PoolCodeAt (ks + 2131) b.rt tb off kl) :
    ∃ n, EventsAtRun (NamedStop b tb off kl) b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off kl r n ∨ BeforeOnce Block b tb off M x V eno r n ∨
      ∃ p j, n ≤ j ∧ (NamedStop b tb off kl (r j) ∨ ∃ c, WalkMeets b.rt b.rt.budget c (firstState x p) .never (r j)) :=
  Frozen.P06.events_at_prove Block hf hl hm hp hcd hpl hks hke L hlk hxo hmask hT0 (C.prove hl hS) hA hge h1 h2 h3 hrule I hMx hv hρ hex hr hbase h0 hL hC hplt hcode

end

end Frozen.P06

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (OrOff SetupsEnd Trace)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (LinksBy)
open ProverX64V3Clmul.DispKit (LegRead)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open scoped List
open ProverAsm.Model.End.Repr (CallShape)
open ProverAsm.Statement.Commit.X64 hiding InRegions
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (OnPath namedLeg)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim (cpuProveLabel)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open ProverX64V3Clmul.Execute.SegRun.Top (LinkedOn PassesOn.linked)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (Face44)
open ProverAsm.Statement (ValidInput faultStatus)
open ProverAsm.Model.Execute (WalkState ExecError)
open ProverAsm.Model.Orch (Callees Execution)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.DispKit (NoneYet OrOff PoolOwn SetupEndOn SetupsEnd TopoOwn Trace)
open ProverAsm.Model.End (HeapBlock ReplayFacts)
open ProverX64V3Clmul.DispKit (NoneYet OrOff SetupsEnd Trace TopoOwn PoolOwn)
open ProverAsm.Model.Execute (WalkState)
open ProverX64V3Clmul.DispKit (Runs RunsBy SetupStopIn)
open ProverAsm.Contract.Prove (WitnessKept)
open ProverX64V3Clmul.DispKit (LibraryContracts LibraryShape ProveStacks)

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {Lc : LibraryShape b.rt} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc kp ke k ks kw cd : Nat}
  {t : Option GPowHdr} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {ex : Execution x.prog}

/-- **P.05 at the prover's own calls**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem p05_fixed_at_prove_library {V : Hrk.Seen} {eno : BitVec 64}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', Frozen.P05.P05Fixed b.rt S' Sw tb (tb + addrOf workerIdDtpoffLabel) off) ∧
      (PublicationEnds r Block PagesOf (TopologyInitEnd AtStop) (PoolStops b tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t
          (fun z σ pi hold a M' ↦ PoolBuildAt r b ke tb off x z σ pi hold a M' ∧ ClausesAt r b.rt Sw (execStack b + 8) ke tb off z σ a) x ∨
        ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k) :=
  p05_fixed_at_prove hf hl hm hp hke hkp L E hlk hxo (C.prove hl hS) hge h1 h2 h3 I hMx hv hrate hr hbase h0 hL hmask hT0 hrep

/-- **P.07, the bound on the links at each pass**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_links_library
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x)
    (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, OnPath ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      ((∃ q ∈ l, AllocAbort q ∨ ReturnK C₀ b tb x q ∨ WayStop b tb off q) ∨
        ∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx) (h : MachineState) (D : List MachineState) (n : Nat),
          ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧ D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h] <+ ⟨b.m0, Host.addrOf b.k⟩ :: l ∧ Face44 c c.x0 h ∧
          LinkedOn namedLeg false (WayStop b tb off) off (fun _ ↦ True) (⟨b.m0, Host.addrOf b.k⟩ :: l) n c c.x0 (D ++ [⟨c.m0, Host.addrOf c.k⟩] ++ [h]))) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_links hl hm hp hcd hpl hks hke L E hlk hxo (C.prove hl hS) hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

/-- **P.08, the published run and each return with an error**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem publication_ends_library {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PublicationEnds r Block PagesOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k :=
  publication_ends_run hf hl hm hp hke hkp L E hlk hxo (C.prove hl hS) hge h1 h2 h3 hrule I hMx hv hrate hr hbase h0 hL hmask hT0 hrep

/-- **P.05 to P.08 on one path of one execution**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_execution_path_library {V : Hrk.Seen} {eno : BitVec 64}
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hk : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hkw : Placed ExecuteMem.code kw)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hrate : x.rho < 2 ^ 32)
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    ProvePath r Block (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) kp ke k ks kw b tb off S R M t (PoolSetupStartAt (PoolOwn r b.rt tb off) r b ke tb off x) x ∨
      (∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m → ¬ x.RateOk) ∧ ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k :=
  prove_execution_path hf hl hm hp hke hkp hk hks hkw L E hlk hxo (C.prove hl hS) hge h1 h2 h3 hrule I hMx hv hrate hr hbase h0 hL hmask hT0 hrep

/-- **The build's cuts with the whole `Witness`**, from the C library's contracts. If the setup of `POOL` does not return, the run is at one of these seven ends of the call that it made: a failed allocation; the C library made no thread; std's assertion on one of the functions for thread attributes failed; std has no thread id left; a new thread could not start (its thread-local key, or no memory for a destructor's record); the C library had no memory for a destructor's record of the calling thread; `TOPOLOGY` has so many threads that their array has `2 ^ 63` bytes or more.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_witness_library
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set.
    (C : LibraryContracts b.rt Lc Sw tb off) (hS : ProveStacks b.rt b.S Sw (S + segRunFrame + frameSize)) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (_hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- The contract of `start`.
    (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    -- The statement's executor halts, with the facts on its replay.
    (hex : Exec.execute x.prog x.input x.adv = .ok ex) (Rp : ReplayFacts x.prog x.input ex) (hparts : ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (WitnessEnd C₀ b tb (tb + addrOf workerIdDtpoffLabel) off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_witness_kept hl hm hp hcd L E hlk hxo (C.prove hl hS) hge h1 h2 h3 I hMx hv hρ hstart hex Rp hparts

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms Frozen.P05.p05_fixed_library
#guard_axioms Frozen.P06.seed_at_prove_library
#guard_axioms Frozen.P06.events_at_prove_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.p05_fixed_at_prove_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_links_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publication_ends_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_execution_path_library
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.prove_witness_library
