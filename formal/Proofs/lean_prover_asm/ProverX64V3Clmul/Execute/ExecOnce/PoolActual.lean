module

public import ProverX64V3Clmul.Execute.ExecOnce.WholePath
public import ProverX64V3Clmul.Execute.ExecOnce.StopFrom
public import ProverX64V3Clmul.Execute.ExecOnce.PoolAtCallNamed
public import ProverX64V3Clmul.Shim.PoolEntry.Rest
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# P.05 for the calls that the prover makes (x86-64)

- **`p05_program`** (a Rust caller's call of `cpu::prove`) and **`p05_prove`** (Prove's C entry): `P05Rest`, and the two clauses at the build's start that the given execution `r` reaches (`PoolBuildAt`).

**Each stop is a stop entry (`AtStop`) or a named end of `POOL`'s setup**: the ends of the setups are those of the trusted contracts here, so no state of a setup's own entry stands for its stop (`PoolBuildEnds.stopEntry`, `listedStop_entry`, `layoutStop_entry`).

**`PoolBuildAt`** at 118: from this state each run goes to 2656 or to a stop, and each of the six fills is called and returns (`PoolStartAt`); and what `r` itself does, in its order, up to 2656 or to its first stop (`PoolSetupStartAt`). With no pool at 118 and two threads or more, the build gives a pool that is ready and placed at 2656, not one `DispatchRt` from the start.

**`r` may not come to 118**: Prove returns with an error, or `r` is at a stop before it. And in `p05_prove` `start` may get no random bytes. That is before `cpu::prove`. A failed request ends at a stop entry (`startRefused_entry`). A request that is asked again for ever, or that does not return, is no stop: `r` stays in `start`.

**Not said**: which setup made the pool that is there at 118; which places of `r` before 23 are dispatches of `segments::run`; that a call sets `POOL` up for the next one; with no pool at 118, how the memory at 2656 differs from that at 118.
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

/-- **The two clauses at the build's start of `r`, its place `z` at 118**: for each run from there (`PoolStartAt`), and for `r` itself up to its first stop, a stop entry or a named end of `POOL`'s setup (`PoolSetupStartAt`). -/
def PoolBuildAt [Host] (r : Nat → MachineState) (b : ProverX64V3Clmul.Shim.Ctx) (ke : Nat) (tb : BitVec 64) (off : Nat) (x : ProverAsm.Statement.Input) (z : Nat)
    (σ : RtState) (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (M : BitVec 64 → Prop) : Prop :=
  PoolStartAt r b ke tb off x z σ pi hold a M ∧ PoolSetupStartAt (PoolStops b tb off) r b ke tb off x z σ pi hold a M

end

public section

variable [Host] {r : Nat → MachineState} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw S Sc kp ke : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **The ends that the trusted contracts give the setups**: `TOPOLOGY`'s and `POOL`'s at one of their named ends (`TopologyInitEnd`, `PoolInitEnd`). -/
theorem setupsEnd_entry {rt : Runtime} {s0 : MachineState} : SetupsEnd (OrOff (TopologyInitEnd AtStop) r) (OrOff (ProverX64V3Clmul.DispKit.PoolStopFrom tb off s0) r) rt tb off where
  topo _ _ _ h σ m hm := (h σ m hm).mono fun _ h ↦ h.imp_right .inl
  pool _ _ h σ T m hm := (h.from σ T m hm).mono fun _ h ↦ h.imp_right .inl

/-- **A listed stop is a stop entry or a named end of `POOL`'s setup**, where the setups' ends are. -/
theorem listedStop_entry {b : ProverX64V3Clmul.Shim.Ctx} {st : MachineState} (h : ListedStop (TopologyInitEnd AtStop) (PoolStops b tb off) b tb off st) : StopFrom b tb off st :=
  h.elim (fun h ↦ .inl (.stop (SegRun.Top.Prep.allocAbort_ok.1 st h))) ProverX64V3Clmul.DispKit.SetupStopOf.ends

/-- **A stop in `layout_of` is a stop entry** too. -/
theorem layoutStop_entry {rt : Runtime} {m : MachineData} {d z : Nat} (h : LayoutStop r rt S ke m d z) : AtStop (r z) :=
  let ⟨_, _, _, h, _⟩ := h
  SegRun.Top.Prep.allocAbort_ok.1 _ h.2.1

/-- **A failed request for random bytes ends at a stop entry**: `panic_fmt`, or `unwrap_failed`. -/
theorem startRefused_entry {b : ProverX64V3Clmul.Shim.Ctx} {V : Hrk.Seen} {eno : BitVec 64} {k : Nat} (h : StartRefusedAt b V eno r k) : AtStop (r k) := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
  cases h with
  | fatal _ _ _ pc => exact ⟨Hrk.panicFmtLabel, by simp [stopEntries, Hrk.panicFmtLabel], pc⟩
  | device _ _ _ pc => exact ⟨Hrk.unwrapFailedLabel, by simp [stopEntries, Hrk.unwrapFailedLabel], pc⟩

/-- **The build on `r` ends at 2656 with its fills and its pool, or at a stop entry or a named end of `POOL`'s setup.** -/
theorem PoolBuildEnds.stopEntry {b : ProverX64V3Clmul.Shim.Ctx} {rt : Runtime} {Si k z : Nat} {σ : RtState} {a : BuildArgs} {m : MachineData} (h : PoolBuildEnds (PoolStops b tb off) r rt S Si k σ tb off a m z) :
    (∃ n, PoolWholeBy r rt S Si k σ tb off a m z n) ∨ ∃ n, z ≤ n ∧ StopFrom b tb off (r n) := by
  cases h with
  | built whole _ => exact .inl ⟨_, whole⟩
  | stopped order stop _ _ => exact .inr ⟨_, order, buildStop_stopFrom stop⟩

/-- **P.05 for one given execution of a Rust caller's call of `cpu::prove`.** `T`: the stack below the call. The premises are for the second part only. -/
theorem p05_program {rt : Runtime} {T : Nat} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {H : BitVec 64 → Prop} {m : MachineData}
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
    (∀ S', Wave0.Runtime.P05Rest rt S' Sw tb (tb + addrOf workerIdDtpoffLabel) off) ∧
      CallEnds r Block PagesOf (TopologyInitEnd AtStop) (PoolStops (progCtx kp rt T σ m) tb off) (TopologyInitEnd AtStop) (LayoutStop r rt (T - 3968) ke) kp ke (progCtx kp rt T σ m) tb off H (fun _ _ ↦ True) (PoolBuildAt r (progCtx kp rt T σ m) ke tb off x) x σ program bl m 0 :=
  ⟨fun _ ↦ Wave0.Runtime.p05Rest, (program_ends (Block := Block) hf hl hm hke hkp L E B hge h1 h2 h3 hv hρ I hM hrep hr hbase h0 fun _ ↦ setupsEnd_entry).ends.start_mono fun _ _ _ _ _ _ h ↦
    ⟨h, h.setup (b := progCtx kp rt T σ m) (runCode hl hm hke) B hr hbase fun _ ↦ setupsEnd_entry⟩⟩

/-- **P.05 for one given execution of Prove, from its C entry**, for a valid input and any rate below `2 ^ 32`; or `start` got no random bytes for its hash table: a request failed and std panics (`StartRefusedAt`), or it is asked again for ever (`StartEndlessAt`), or it does not return (`StartBlockedAt`). The premises are for the second part only. -/
theorem p05_prove {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option GPowHdr} {V : Hrk.Seen} {eno : BitVec 64}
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
    (∀ S', Wave0.Runtime.P05Rest b.rt S' Sw tb cell off) ∧
      (PublicationEnds r Block PagesOf (TopologyInitEnd AtStop) (PoolStops b tb off) (LayoutStop r b.rt (execStack b) ke) kp ke b tb off R M t (PoolBuildAt r b ke tb off x) x ∨
        ∃ k, StartRefusedAt b V eno r k ∨ StartEndlessAt b eno r k ∨ StartBlockedAt b r k) := by
  obtain rfl := I.cellEq
  exact ⟨fun _ ↦ Wave0.Runtime.p05Rest, (publication_ends (Block := Block) hf hl hm hp hke hkp L E hlk hxo B hge h1 h2 h3 ⟨I.hyp.align, I.hyp.df⟩ I hMx hv hrate hr hbase h0 (startOnTrace_calls hl B hT0 hr hbase hL I.image hmask) (fun _ ↦ setupsEnd_entry) hrep).imp_left fun h ↦ h.start_mono fun _ _ _ _ _ _ h ↦
    ⟨h, h.setup (runCode hl hm hke) B hr hbase fun _ ↦ setupsEnd_entry⟩⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.p05_program
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.p05_prove
