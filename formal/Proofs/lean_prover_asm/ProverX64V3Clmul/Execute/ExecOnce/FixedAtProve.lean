module

public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PoolActual
public import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Heavy

/-!
# P.05 applies at the prover's own calls (x86-64)

**`p05_fixed_at_prove`**: for one given execution `r` of Prove from its C entry, with a valid input: `Frozen.P05.P05Fixed` holds, and where `r` comes to the build's start at 118, its place `z`,

- **the clause on the build applies there** (`BuildMet`): the code, the contracts, the stacks and the state meet each of its premises; or, with no pool at 118 and two threads or more, **the clause for a build with no pool applies** (`NoPoolMet`);
- **the clause on the fills applies at each call of a fill with a pool** (`FillsMet`), for each of the six tables and each run from there.

The premises are those of `p05_prove`. They have the functions of the pinned prover (`ListPlaced`, `MorePlaced`) and the library with the prover's stacks (`ProveLibraryDf`).

In the clause with no pool the setup of `POOL`, if it does not return, is at one of these seven ends (`PoolStops`): a failed allocation; no thread made; a failed assertion of std on a thread's attributes; no thread id left; a new thread that could not make or set its thread-local key, or had no memory for a destructor's record; no memory in the C library for a destructor's record of the calling thread; or too many threads for the array of the workers. With `SetupConditions` for the runs from `r 0` it stops only at an end with a name (`NoPoolMet.run`; `ClausesAt` has the run from `r 0`).

**Not said**: that `r` reaches the build's start. It can end before, as `p05_prove` says.
-/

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

@[expose] public section

/-- **The two clauses of `P05Fixed` at the place `z` of `r`, the build's start at 118**, with the runtime state `σ` and the arguments `a`. -/
def ClausesAt [Host] (r : Nat → MachineState) (rt : Runtime) (Sw S ke : Nat) (tb : BitVec 64) (off z : Nat) (σ : RtState) (a : BuildArgs) : Prop :=
  (r z).pc = Host.addrOf (ke + 118) ∧ ProverX64V3Clmul.DispKit.Runs Host.exe (r 0) (r z) ∧
    (Frozen.P05.BuildMet rt Sw S ke tb (tb + addrOf workerIdDtpoffLabel) off σ (onFoot a (r z).data) (r z).data ∨ Frozen.P05.NoPoolMet rt S (rt.budget + 8) ke tb off σ a (r z).data) ∧
    Frozen.P05.FillsMet rt Sw S (rt.budget + 8) ke tb off a (r z).data

end

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **P.05 for one given execution of Prove, and that its two clauses on the build apply there.** The premises are those of `p05_prove`. -/
theorem p05_fixed_at_prove {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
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
    -- `r` is one execution from Prove's entry.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩)
    -- The calls on `r` that ask for random bytes, and the 16 bytes of the constant `.LCPI1124_0` at the entry. `hT0`: `TABLES` is not at address 0.
    (hL : HrkCallsOn r b.rt b.rt.budget eno V) (hmask : PathMaskAt b.m0.dmem) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The replay of an execution.
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps) :
    (∀ S', Frozen.P05.P05Fixed b.rt S' Sw tb cell off) ∧
      (PublicationEnds r Block PagesOf (TopologyInitEnd AtStop) (PoolStops b tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t
          (fun z σ pi hold a M' ↦ PoolBuildAt r b ke tb off x z σ pi hold a M' ∧ ClausesAt r b.rt Sw (execStack b + 8) ke tb off z σ a) x ∨
        ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k) := by
  obtain rfl := I.cellEq
  have hb := B.build
  have hS : execStack b = b.S - 3968 := rfl
  refine ⟨fun _ ↦ Frozen.P05.p05_fixed, (p05_prove (Block := Block) hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 I hMx hv hrate hr hbase h0 hL hmask hT0 hrep).2.imp_left fun h ↦ h.start_mono fun z σ pi hold a M' h ↦ ⟨h, ?_⟩⟩
  obtain ⟨_, _, m, -, H, -⟩ := h.1
  have hz := H.build.start.state
  have hrun := ProverX64V3Clmul.DispKit.Trace.runs hr (Nat.zero_le z)
  rw [hz] at hrun
  rw [ClausesAt, hz]
  exact ⟨rfl, hrun, Frozen.P05.buildMet_of_start hl hke B.contracts B.df B.worker (by omega) H.build.start (runCode hl hm hke), Frozen.P05.fillsMet_of_start hl B.contracts B.df B.worker (by omega) H.build.fills⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.p05_fixed_at_prove
