import ProverAsm.Contract.Prove.StopsNamed
import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Heavy

/-!
# C7.08:stopsAfter1856: the build's stops, each with its cause

- `buildStops` (part 1): with a pool that is ready at directive 118 of `prove_execution`, the run comes to 2656 or to a named stop
  of the build's stage (`buildStage`).
- `coldPowersStops` (part 2): with no pool at 118, the run comes to the powers' table at 339 or to a named stop of `g_powers`'
  cold route (`coldPowersStage`).

`StageStop` names a stop by the call that failed: the function, the call's return address and the answer.

**What the two parts do not say.**
- From 339 to 2656 with still no pool (fewer than two threads, or at most 4096 powers): `WarmStartAt.stage` gives this route, with a
  failed allocation as its end and no call named. Part 2 stops at 339.
- After 2656: the stages of the proof are the rows of C5, C8, C9 and C10.
- First arrival: a run may come to an end's directive before, in another state.
Part 1's premises on the state at 118 are checked on real runs, in part, by the row `C7.08:stopsAfter1856`. Part 2's are checked by no run: each
recorded run comes to 118 with its pool ready.
Part 1's premises hold together: `Runtime.Witness.Joint.WarmStops` (`stops_premises`) has the code, the library and a state at 118, with a pool of two
threads and a run of no step. It does not show that a run of the prover comes to that state. Part 2 has no example of a state.
-/

namespace Deployment.C7.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Model.Witness.Columns
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

/-- **C7.08:stopsAfter1856, part 1.** From the build's start (118) with a pool that is set up (`WarmStart`), the run comes to 2656
with the layout's columns, the trace and the transcript's seed in place (`EndAt`, `TraceEnd`), or to a named stop of the build's stage:

- a `malloc` of the build (186, 533 to 852) or its `__rust_alloc` (915) answered `0`, and the run is at `handle_error`;
- a stop of a callee, each a failed allocation inside it: the reserve's `malloc` or `realloc`, `block_lanes_into`'s `malloc` or
  `calloc`, a table's `padding`'s `calloc`;
- a claim of `witness::run`'s dispatch, one of whose two `calloc`s failed (`runCalls`).

No other allocation failure and no panic is allowed. Two callees of the stage have the ends `False`, which says that they never stop.
The sort: `SortE.of_placed` proves it. The serial closure of the memory's columns: the run calls it at 2335 when it does not
dispatch that fill. It makes no allocation, and `memoryImage_call` proves that it returns. So `False` is its exact end, not a gap. -/
def buildStops : Prop :=
  ∀ [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat}
    {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
    {pool wp : BitVec 64} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat} {T : Nat} {sc : Scratches},
    WarmStart rt S σ tb off prog img steps a T pool wp sc m → a.LanesHeld → a.run.span < 2 ^ 60 →
    ColdLibsDf rt S Sr Sd S2 Sm Si tb off → BuildCode cd kt kj kR kL kn kc km →
    Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka → S4.FillsCode → Callees1856 kr kf kb kl kn →
    ∀ {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)},
    SeedIn S σ T pool wp tb sc iv pi w m → (1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) →
    ProverAsm.Contract.Prove.EntryImage.Keeps σ T pool wp sc a hold m →
    (∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)) →
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) cd ka) ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' lines W,
        EndAt rt S σ σ' T pool wp tb off { sc with lines := lines } a W Q iv pi w hold
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) { sc with lines := lines } a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩

/-- **`buildStops`**, from `stopsAfter1856_placed`. The stack of each callee is the least that its contract takes; `ColdLibsDf` has
room for it (`pad`, `fillS`, `fillD`, `fillL`). -/
theorem buildStops_holds : buildStops := by
  intro _ rt S Sr Sd S2 Sm Si σ tb off prog κ img steps a pool wp m cd kt kj ka kr kf kb kl kn kR kL kc km T sc F hL hspan C hcode
    hpA hfc hcs iv pi w hold hs hrate hh hlt
  have h1 := C.pad
  have h2 := C.fillS
  have h3 := C.fillD
  have h4 := C.fillL
  have h5 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  exact stopsAfter1856_placed (Sc := max Sr ProverAsm.Statement.Keccak.linearStack + 1400) (Ss := 13696) (Sp := Sr + 512)
    (Sl := max Sr ProverAsm.Statement.Keccak.linearStack) F hL hspan C hcode hpA hfc hcs hs hrate hh hlt (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **C7.08:stopsAfter1856, part 2.** From the build's start (118) with no pool and `TOPOLOGY` set to `n` threads (`ColdBuildPre`;
`TOPOLOGY` is set there on each path, `Handoff.Entry.dispatch`), the run comes to 339 as C7.02's `FirstPowers` says: the powers' table at R13 and live, RSP and the
arguments as at 118, and the process still with no pool, or the pool that this run set up. Or it comes to a named stop of
`coldPowersStage`: the `malloc` of the powers' buffer (186) answered `0`, or a named end of `POOL`'s setup that this run calls, at
`Si` bytes of stack.

`coldPowersStage` gives `TOPOLOGY`'s setup the ends `False`: this stretch does not enter it on its own, as `TOPOLOGY` is set at 118. -/
def coldPowersStops : Prop :=
  ∀ [Host] {rt : Runtime} {S Sw Si : Nat} {tb cell : BitVec 64} {off k : Nat},
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k → BuildCalls rt Sw tb cell off → BuildStack rt S →
    rt.budget + 8 ≤ Si → Si + 8 ≤ S →
    ∀ {σ : RtState} {line : BitVec 64 × Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
      {a : BuildArgs} {n : Nat} {m : MachineData}, StopFacts a → ColdBuildPre rt S σ tb off line prog img steps a n m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m ∧
        KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m st.data.dmem ∧
        ∃ σ', ((ColdAt proveImage rt σ' tb off line st.data ∧ KeepsLive σ σ') ∨
            ∃ p wp sc', RtAt rt σ' st.data.dmem ∧ PoolReady σ' n p wp cell sc' st.data.dmem ∧
              ∀ b ∈ σ.live, b ≠ lineBlock line → b ∈ σ'.live) ∧
          (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live)) ∨
      StageStop (coldPowersStage k) ⟨m, Host.addrOf (k + 118)⟩ st) ⟨m, Host.addrOf (k + 118)⟩

/-- **`coldPowersStops`**, from `first_powers_cold_named`. -/
theorem coldPowersStops_holds : coldPowersStops := by
  intro _ rt S Sw Si tb cell off k hp B BS h1 h2 σ line prog κ img steps a n m hf C
  obtain rfl : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, -⟩ :=
    (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).build
  have hw := B.worker
  have hs := BS.drain
  have e2 : drainFrame = 128 := rfl
  exact first_powers_cold_named hf (B.df.pool.up (by omega)) hp hcb.gPowers C (by omega) h2
    (B.drain (rt.budget + 48) (by omega) (by omega)) (by omega) hs (by omega) (Sr := rt.budget) (by omega) B.lone.malloc B.lone.tls
    B.lone.plt

/-- **C7.08:stopsAfter1856.** The row of the work plan names one text for the two parts. -/
def StopsAfter1856 : Prop := buildStops ∧ coldPowersStops

theorem StopsAfter1856_holds : StopsAfter1856 := ⟨buildStops_holds, coldPowersStops_holds⟩

#guard_axioms buildStops_holds
#guard_axioms coldPowersStops_holds
#guard_axioms StopsAfter1856_holds

end Deployment.C7.Target
