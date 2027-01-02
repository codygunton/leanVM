module

public import ProverX64V3Clmul.Execute.ExecOnce.PublicationEnds
public import ProverX64V3Clmul.Execute.ExecOnce.ProgramEnds
import ProverAsm.Heavy

/-!
# P.05 in one statement, for one given execution of a call (x86-64)

**`PoolAtCall`**: one record with each clause of P.05 as a field. The first thirteen are on each call of the pool's functions, at each stack from the library's budget to a worker's (`PoolParts`, named one by one). `ends` is on the given execution `r`: each way that the call goes, by name; and where it comes to the build's start
at 118, the pool there, the six fills with their returns, and the pool at 2656 (`PoolStartAt`).

- **`pool_at_program`**: `r` is one execution of a Rust caller's call of `cpu::prove`;
- **`pool_at_prove`**: `r` is one execution of Prove, the C entry, for each rate below `2 ^ 32`.

The premises are joined once: the placed code, the linked file, the library, the state at the call, the input, and the replay of an execution.

**The clauses for one thread** (`inlineEntry`, `inlineExit`) say what a dispatch does with fewer than two threads. By reading, no launch of Prove has fewer than two threads, so no state of `r` is such a dispatch; no theorem here says so.

**Not said**: which places of `r` before 23 are calls of the pool (`segments::run`'s dispatches, cold or with a pool). That is P.06's text. Which stop entry a run of the library's setups can come to, but by `Et` and `Ep`.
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

@[expose] public section

/-- **P.05 for one call.** `rt`, `Sw`: the library and a worker's stack. `Ends`: what is said of the given execution.

- `setup`, `wait`, `holeWait`, `claimLib`: the setups, the wait for a job, also on memory with a hole, and the library for a claim that the caller runs itself;
- `coldProgress`: a dispatch with no pool, from 2006 to the lock at 2028 or a stop of the setup; `segments`: a dispatch with a pool, and `finish` to `RowSet::append`; `inlineEntry`, `inlineExit`: with fewer than two threads, 2019 and 2023 (parts of `segments`, named here);
- `buildEntry`, `coldSetup`: the handover at 118, and the pool's setup in the build;
- `freshPlacement`, `preservePlacement`: the placement after a setup, and after a dispatch;
- `appendReturn`: the joined return of `RowSet::append`;
- `ends`: the ends of the execution, with the joined returns of the fills and of the build. -/
structure PoolAtCall [Host] (rt : Runtime) (Sw : Nat) (tb cell : BitVec 64) (off : Nat) (Ends : Prop) : Prop where
  setup : ∀ S, rt.budget ≤ S → S ≤ Sw → TopologyInitSpec rt S tb ∧ PoolInitSpec rt S tb off ∧ OnceCallSpec rt S
  wait : ∀ S, rt.budget ≤ S → S ≤ Sw → P05Wait rt S Sw cell off
  holeWait : ∀ S, rt.budget ≤ S → S ≤ Sw → P05HoleWait rt S Sw cell off
  claimLib : LoneLib rt tb ∧ ∀ d₀ : DataMem, LoneLib (ProverX64V3Clmul.Runtime.holeRt rt d₀) tb
  coldProgress : ∀ S, rt.budget ≤ S → S ≤ Sw → P05ColdProgress rt S tb off
  segments : P05SegmentFinishProgress rt tb cell off
  inlineEntry : P05InlineSegmentEntry rt tb cell off
  inlineExit : P05InlineSegmentExit rt tb cell off
  buildEntry : ∀ Sbuild, P05BuildEntry rt Sbuild tb off
  coldSetup : ∀ Si, rt.budget ≤ Si → P05BuildColdSetup rt Si tb off
  freshPlacement : ∀ S, rt.budget ≤ S → S ≤ Sw → P05FreshPlacement rt S tb off
  preservePlacement : P05PreservePlacement rt cell
  appendReturn : ∀ S, rt.budget ≤ S → S ≤ Sw → P05AppendReturn rt S Sw tb cell off
  ends : Ends

end

public section

variable [Host]

/-- **The clauses on each call, from the library and the placed code**, with any `Ends`. -/
theorem poolAtCall_of {rt : Runtime} {T Sw So : Nat} {tb cell : BitVec 64} {off : Nat} {Ends : Prop} (hl : ListPlaced) (B : ProveLibraryDf rt T Sw So tb cell off) (h : Ends) : PoolAtCall rt Sw tb cell off Ends := by
  have P : ∀ S, rt.budget ≤ S → S ≤ Sw → PoolParts rt S Sw tb cell off := fun _ h1 h2 ↦ poolParts_of_library hl B h1 h2
  have P0 := P rt.budget (Nat.le_refl _) (by have := B.worker; omega)
  exact {
    setup := fun S h1 h2 ↦ (P S h1 h2).setup
    wait := fun S h1 h2 ↦ (P S h1 h2).wait
    holeWait := fun S h1 h2 ↦ (P S h1 h2).holeWait
    claimLib := P0.claimLib
    coldProgress := fun S h1 h2 ↦ (P S h1 h2).dispatch.1
    segments := P0.dispatch.2
    inlineEntry := P0.dispatch.2.2.1
    inlineExit := P0.dispatch.2.2.2.1
    buildEntry := P0.buildEntry
    coldSetup := P0.coldSetup
    freshPlacement := fun S h1 h2 ↦ (P S h1 h2).freshPlacement
    preservePlacement := P0.preservePlacement
    appendReturn := fun S h1 h2 ↦ (P S h1 h2).appendReturn
    ends := h }

section
variable {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke T : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}
  {Et Ep Ef : MachineState → Prop} {rt : Runtime} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}

/-- **P.05 for one given execution of a Rust caller's call of `cpu::prove`.** `T`: the stack below the call. -/
theorem pool_at_program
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
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨m, Host.addrOf kp⟩)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the entry.
    (hN : PoolUninit m.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) rt tb off) :
    PoolAtCall rt Sw tb (tb + addrOf workerIdDtpoffLabel) off
      (CallEnds r Block PagesOf Et Ep Et (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolStartAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0) :=
  poolAtCall_of hl B (program_ends hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 hN).ends

end

section
variable {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw S Sc kp ke : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
  {y : WalkState GPow} {es : List Emit}

/-- **P.05 for one given execution of Prove**, for a valid input and any rate below `2 ^ 32`; or a place in `Refused` (`start`'s random bytes), which has no clause of P.05. -/
theorem pool_at_prove {Refused : Nat → Prop}
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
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
    -- `r` is one execution from Prove's entry. `hstart`: `start`'s contract on `r`. It allows a refusal.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hstart : StartOnTrace r Refused shimRepr b tb x R)
    -- The ends of the two setups that are allowed: `Et` for `TOPOLOGY`'s, `Ep` for `POOL`'s, or a state that is at no place of `r`. Asked where the pool is not set up at the entry.
    (hN : PoolUninit b.m0.dmem → SetupsEnd (OrOff Et r) (OrOff Ep r) b.rt tb off)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    PoolAtCall b.rt Sw tb cell off (PublicationEnds r Block PagesOf Et Ep (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolStartAt r b ke tb off x) x ∨ ∃ k, Refused k) :=
  poolAtCall_of hl B (publication_ends hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 ⟨I.hyp.align, I.hyp.df⟩ I hMx hv hrate hr hbase h0 hstart hN hrep)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.poolAtCall_of
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_program
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.pool_at_prove
