module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Contract.Prove.Handoff.ExecutionOnPath
public import ProverAsm.Contract.Prove.FillsInCuts118
import all ProverAsm.Contract.Prove.Handoff.Retained
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import all ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Contract.Prove.Handoff.RetainedBack
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Contract.Prove.LateBuild
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy

/-!
# `prove_execution` on one path, with the fills between the build's cuts (x86-64)

`BuildOn` has the build's cuts and the six fills on one path, with no order between a fill and a cut. **`BuildInCuts`** has them in one chain: 118, the window (1856), the lanes' join (2009), the call
and the return of each of the six fills, the end of the build (2656) with what the process keeps, the end of the trace's drop (2658).

- **`build_inPool`** (`BuildInPool`): the chain from 118, with the pool at the chain's own state at 2656. With a pool at 118, or with one thread, that state comes from that pool by one `DispatchRt`
  with the build's freed blocks (`ProgressCut`); with no pool and two threads or more, the chain has a pool that is set up;
- **`build_inPool_made_in`** (`BuildInSetupOf`): with no pool and two threads or more, the setup's call and return are in the chain, and the pool at 2656 is the one that it made;
- **`build_inCuts`**: the chain without that; `ExecutionIn`: `ExecutionOn`, with `BuildInCuts` at the same state at 118; **`execution_inCuts`**: `execution_onPath` with it.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode FrontCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind LegRead namedLeg firstLeg first_or leg_first)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone)
open ProverX64V3Clmul.Runtime (holeRt)
open scoped List

@[expose] public section

/-- **At the end `e` of the build (2656)**, the last of `C`, for the cut `w` at 1856: what the process keeps (`RetainedCut`), and after it the end `f` of the trace's drop (2658), or a failed
allocation. -/
def KeptOnOf [Host] (F : LegRead) (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat))
    (a : BuildArgs) (m : MachineData) (w e : MachineState) (L C : List MachineState) : Prop :=
  RetainedCut rt S k σ M tb tlsOff x pi hold a m w.data e ∧ ∃ f, F L AllocationStop C f ∧ (AllocationStop f ∨ DropDone rt S k σ M tb tlsOff x pi hold a m w.data e f)

/-- **`KeptOnOf` where each state is only named on the path.** -/
def KeptOn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input) (pi : BitVec 64) (hold : List (BitVec 64 × Nat))
    (a : BuildArgs) (m : MachineData) (w e : MachineState) (L C : List MachineState) : Prop :=
  KeptOnOf namedLeg rt S k σ M tb tlsOff x pi hold a m w e L C

/-- **The build from its start `m` at 118, the last of `D`, on the path `L`, in one chain** (`CutsFills`): the window (1856), the lanes' join (2009), the call and the return of each of the six fills,
the end of the build (2656) and that of the trace's drop (2658). With a pool at 118, or with one thread: each fill with a pool. With no pool and two threads or more: each with no pool or with
one that is set up. The fills' contracts are at the runtime that also owns the hole's unmapped bytes. The first stop ends the chain. -/
def BuildInCutsOf [Host] (F : LegRead) (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  let rt' := holeRt rt m.dmem
  let Win := fun d : MachineData ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m d
  let Ks := fun d d' : MachineData ↦ ProverAsm.Statement.Commit.KsAt d'.dmem (stateBase d) (keccakInputsOf a.blocks (shape a).n).toList
  CutsFillsOf F (BuildStopOf Ep rt k tb tlsOff m) k Win Ks (WarmCall FailStop rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a)
    (WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) FailStop (KeptOnOf F rt S k σ M tb tlsOff x pi hold a m) L D ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧
    let Stp := ColdEndStopOf Ep rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
    CutsFillsOf F (BuildStopOf Ep rt k tb tlsOff m) k Win Ks
      (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
      (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
      Stp (KeptOnOf F rt S k σ M tb tlsOff x pi hold a m) L D)

/-- **`BuildInCutsOf` where each state is only named on the path, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev BuildInCuts [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  BuildInCutsOf namedLeg (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S Si k σ M tb tlsOff x pi hold a m L D

/-- **`BuildInCuts` with the pool's part of the run at its state at 2656.** With a pool at 118, or with one thread: that pool, and at 2656 the runtime after one `DispatchRt` from it
(`ProgressCut`). With no pool and two threads or more: `BuildInCuts`, whose `RetainedCut` has a pool that is set up (`RetainedCut.pool`). -/
def BuildInPoolOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  (∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ BuildPreHeld rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    CutsFills (BuildStopOf Ep rt k tb tlsOff m) k (fun d ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m d)
      (fun d d' ↦ ProverAsm.Statement.Commit.KsAt d'.dmem (stateBase d) (keccakInputsOf a.blocks (shape a).n).toList)
      (WarmCall FailStop (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a)
      (WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) FailStop
      (fun w e L C ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m e) L D) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L D)

/-- **`BuildInPoolOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev BuildInPool [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  BuildInPoolOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S Si k σ M tb tlsOff x pi hold a m L D

/-- **The pool at `e` is the one that the setup made**: after the states `D` the setup of `POOL` was called at `s` and returned at `q` with the pool `r` (`SetupBack`, with `SetUp`), both before `e`, and at `e` the pool `r.p`, with the workers `r.wp`, is ready. It is the only one there: each pool that is ready in the memory at `e`, so also the one of the packet in `RetainedCut`, is this one. -/
def SetupPoolAt [Host] (rt : Runtime) (Si n : Nat) (tb : BitVec 64) (tlsOff : Nat) (L D : List MachineState) (e : MachineState) : Prop :=
  ∃ s q r, ProverAsm.Runtime.X64.DispSite.SetupBack rt Si tb tlsOff n (ProverAsm.Layout.X64.Build.Disp.PlAt tb tlsOff) s q r ∧ D ++ [s] ++ [q] ++ [e] <+ L ∧
    (∃ σb sc, PoolReady σb n r.p r.wp (tb + addrOf workerIdDtpoffLabel) sc e.data.dmem) ∧ ∀ σb T p wp cell sc, PoolReady σb T p wp cell sc e.data.dmem → T = n ∧ p = r.p ∧ wp = r.wp

/-- **`BuildInCutsOf` for a run with no pool at 118 and `n` threads, two or more, with the setup of `POOL`**: at 2656 the pool is the one that the setup made on the way, after 118 (`SetupPoolAt`). -/
def BuildInSetupOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (n : Nat) (L D : List MachineState) : Prop :=
  let rt' := holeRt rt m.dmem
  let Stp := ColdEndStopOf Ep rt' Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩
  CutsFills (BuildStopOf Ep rt k tb tlsOff m) k (fun d ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m d)
    (fun d d' ↦ ProverAsm.Statement.Commit.KsAt d'.dmem (stateBase d) (keccakInputsOf a.blocks (shape a).n).toList)
    (fun t s ↦ ColdCall Stp rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s ∨ WarmCall Stp rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s)
    (fun t s r ↦ ColdDone rt' (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t n s r ∨ WarmDone rt' (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a t s r)
    Stp (fun w e L C ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C ∧ SetupPoolAt rt' Si n tb tlsOff L D e) L D

/-- **`prove_execution` from its entry `mx` on the path `L`**, after the states `D`, `mx`'s the last. First the state at 69, or the return of a run with unconstrained reads (`FrontErr`).
Then the build's start at 118, with its facts, the ready state with the memory `M` that the process keeps (`ReadyFrom`, `BuildFrom`), the blocks `Bs` as at `cpu::prove`'s
call (`BlocksFrom`), `BuildOn` and `BuildInCuts`; or the error exit at 112
(`FrontErr`), or a stop inside `layout_of`, for a cause in `Lc`. `Z`, `σ0`, `m0`: `cpu::prove`'s call. -/
def ExecutionInOf [Host] (F : LegRead) (Ep : MachineState → Prop) (Lc : LayoutEnds) {Block : Type} (Bs : HeapBlock → Prop) (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (rt : Runtime) (S Si k : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (bl ebl kbl : List HeapBlock) (ρ : Nat) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (L D : List MachineState) : Prop :=
  ∃ s, D ++ [s] <+ L ∧ (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx s ∨
    ∃ d, s = ⟨d, Host.addrOf (k + 69)⟩ ∧ At69 mx d ∧ ∃ s', F L (LayoutStopOf Lc rt S k d) (D ++ [s]) s' ∧
      (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx s' ∨ LayoutStopOf Lc rt S k d s' ∨
        ∃ (m1 : MachineData) (σ1 : RtState) (a : BuildArgs), s' = ⟨m1, Host.addrOf (k + 118)⟩ ∧
          At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1 ∧
          Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧ BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem ∧
          ∃ M t, ReadyFrom Z σ0 m0 σ1 tb tlsOff M m1 ∧ BuildFrom Z σ0 m0 (S + 8) σ1 tb M t a m1 ∧ BlocksFrom Bs m0 σ1 M a m1 ∧
            BuildOnOf Ep rt (S + 8) Si k σ1 M tb tlsOff x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 L (D ++ [s] ++ [s']) ∧
            BuildInCutsOf F Ep rt (S + 8) Si k σ1 M tb tlsOff x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 L (D ++ [s] ++ [s'])))

/-- **`ExecutionInOf` where each state is only named on the path, and the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ExecutionIn [Host] {Block : Type} (Bs : HeapBlock → Prop) (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (rt : Runtime) (S Si k : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (bl ebl kbl : List HeapBlock) (ρ : Nat) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (L D : List MachineState) : Prop :=
  ExecutionInOf namedLeg (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨mx, Host.addrOf k⟩) LayoutCause Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx L D

end

public section

variable [Host] {b0 : MachineState} {C0 : List MachineState}

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop}

/-- `KeptOn` for a shorter part of the path before it. -/
theorem KeptOn.anti {w e : MachineState} {L C D : List MachineState} (hd : D <+ C) (h : KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C) :
    KeptOn rt S k σ M tb tlsOff x pi hold a m w e L D := by
  obtain ⟨h1, f, h2, h3⟩ := h
  exact ⟨h1, f, (hd.append (.refl _)).trans h2, h3⟩

theorem KeptOn.first {w e : MachineState} {L C : List MachineState} (h : KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C) :
    KeptOnOf firstLeg rt S k σ M tb tlsOff x pi hold a m w e L C := ⟨h.1, leg_first h.2 fun _ h ↦ h⟩

/-- **The build's chain with each leg up to its first stop.** -/
theorem BuildInCutsOf.first {Ep : MachineState → Prop} {L D : List MachineState} (h : BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L D) : BuildInCutsOf firstLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L D :=
  h.imp (CutsFills.first fun _ _ _ ↦ KeptOn.first) fun ⟨h1, n, h2, h3, h⟩ ↦ ⟨h1, n, h2, h3, CutsFills.first (fun _ _ _ ↦ KeptOn.first) h⟩

/-- `KeptOn` from `RetainedCut`: its last clause is the run to 2658. -/
theorem kept_on_in {μ : ChainKind} {w e : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m w.data e) :
    CanIn μ b0 C0 e (fun L ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L (C0 ++ [e])) := by
  obtain ⟨σb, T, pool, wp, sc, chunk, wt, h1, h2, h3, h4, h5, h5w, h6, h7, h8, h9, h10, h11, -, hf⟩ := id h
  exact .next hf fun f ⟨q1, σd, q2, q3, q4⟩ _ _ ↦ .pure fun _ hL ↦ ⟨h, f, hL, .inr ⟨σb, T, pool, wp, sc, chunk, wt, h1, h2, h3, h5, h5w, h9, q1, σd, q2, q3, q4⟩⟩

/-- `kept_on_in` for some path (`Can`). -/
theorem kept_on {w e : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m w.data e) :
    Can b0 C0 e (fun L ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L (C0 ++ [e])) :=
  kept_on_in (μ := .path) h

theorem BuildInPoolOf.cuts {Ep : MachineState → Prop} {L D : List MachineState} (h : BuildInPoolOf Ep rt S Si k σ M tb tlsOff x pi hold a m L D) : BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L D := by
  rcases h with ⟨_, _, _, _, -, -, -, -, h⟩ | ⟨-, -, h⟩
  · exact .inl (h.map (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ h ↦ h.1)
  · exact h

/-- **One memory shows one ready pool**, with two threads or more, whatever the runtime state and the scratches are (`ready_unique` has one runtime state). -/
private theorem ready_same {σ σ' : RtState} {T T' : Nat} {p p' wp wp' cell cell' : BitVec 64} {sc sc' : Scratches} {d : DataMem} (h : PoolReady σ T p wp cell sc d) (h' : PoolReady σ' T' p' wp' cell' sc' d) (h2 : 2 ≤ T) : T' = T ∧ p' = p ∧ wp' = wp := by
  obtain rfl := topologyAt_unique h.1.1 h'.1.1
  obtain ⟨a1, -, -, -, -, -, -, a2, -⟩ := (h.1.2.1 h2).pool
  obtain ⟨b1, -, -, -, -, -, -, b2, -⟩ := (h'.1.2.1 h2).pool
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (b1.2.symm.trans a1.2)
  exact ⟨rfl, rfl, BitVec.eq_of_toNat_eq (b2.2.symm.trans a2.2)⟩

/-- The setup forgotten. -/
theorem BuildInSetupOf.cuts {Ep : MachineState → Prop} {n : Nat} {L D : List MachineState} (hu : PoolUninit m.dmem) (h2 : 2 ≤ n) (ht : TopologyAt n m.dmem) (h : BuildInSetupOf Ep rt S Si k σ M tb tlsOff x pi hold a m n L D) :
    BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L D :=
  .inr ⟨hu, n, h2, ht, h.map (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ h ↦ h.1⟩

/-- The run with no pool and two threads or more: the steps are those of `retained_two`. The setup of `POOL` ends in `Ep` only (`hE`). The pool at 2656 is the setup's (`SetupPoolAt`). -/
private theorem inCuts_two_made_in {μ : ChainKind} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem)
    {T : Nat} {line : BitVec 64 × Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (ht : TopologyAt T m.dmem)
    (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hl : BuildLink)
    (n1 : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n8 : WideImage S σ tb tlsOff m) {M : BitVec 64 → Prop} (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) :
    CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInSetupOf Ep rt S Si k σ M tb tlsOff x pi hold a m T L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have W := F.coldStart (by have := B.si; omega) hpow hl ht hc ho (fun q hq ↦ n1 q (warmList_image hq)) n2 n3 n8
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have hfc := K.fills
  have E := coldCx_env_ends hE W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT B hcb hfc hcs
  -- a stop of the run is one of the build's
  have hstop : ∀ {e}, ColdEndStopOf Ep (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ e →
      BuildStopOf Ep rt k tb tlsOff m e := fun he ↦
    he.imp (fun hx ↦ ⟨hx.failure.1, hx.2.2, hx.failure.2⟩) fun he ↦ ⟨hc.once, ⟨T, h2, ht⟩, Si, B.pool, he⟩
  -- the parts of the entry that the end needs, with the hole owned
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hs := scratchPre_cold ho
  have hseed0 : SeedIn S σ 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (inRegions_sub hx hsS)
    offPool := blocksOffPool_one }
  have hseed : SeedIn S (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := { hseed0 with
    off := fun q hq ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hseed0.off q hq
      refine ⟨⟨fun ho ↦ ho.elim h1 fun hf ↦ ?_, h2⟩, h3⟩
      have h6 := hseed0.isSome hq
      have h7 := hf.2
      rw [Option.isNone_iff_eq_none] at h7
      rw [h7] at h6
      cases h6
    offPool := blocksOffPool_one }
  have hkeep : Keeps (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 (coldScratch tb tlsOff line) a hold m :=
    ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff, fun q hq hx ↦ hs q hq (inRegions_sub hx hsH), blocksOffPool_one⟩
  have hr0 : ProverX64V3Clmul.DispKit.Runs Host.exe ⟨m, Host.addrOf (k + 118)⟩ ⟨m, Host.addrOf (k + 118)⟩ := .refl _
  have hwin : ∀ {d : MachineData}, (coldCxOf Ep rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Window d → ∃ σw, WindowAt rt S σ σw tb tlsOff a m d ∧ 8 * frameWord d 904 ≤ 2 ^ 63 - 8 := fun hw ↦ by
    rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb, hoff, hn⟩
    · exact ⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
        (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize, w.stackLe⟩
    · exact ⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize, w.stackLe⟩
  -- the fills' contracts, plain and with the setup's call named
  have hF := coldCx_fills_named_ends (n := T) (cd := k) (σ := σ) (pool := 0#64) (wp := 0#64) (line := line) (prog := x.prog) (img := img) (steps := steps) (a := a) (m := m) hE B hfc
  refine (E.chain_made_in (b := b0) (C := C0) (s0 := ⟨m, Host.addrOf (k + 118)⟩) (G := BuildStopOf Ep rt k tb tlsOff m) (K := KeptOn rt S k σ M tb tlsOff x pi hold a m) hF.1
    (fun _ _ _ {_ _} hd h ↦ h.anti hd) (fun _ h hr ↦ hstop (h.resolve_right fun hn ↦ hn hr)) (fun cut C stop _ hw hpc hE ↦ ?_) hF.2 (coldCx_head B F.dispatcher hka hcs) h2 hr0).mono
      fun _ _ h ↦ h.map (fun _ h ↦ h) (fun _ hw ↦ (hwin hw).imp fun _ h ↦ h.1) (fun _ _ h ↦ h)
        (fun _ _ h ↦ h.1.imp (coldCall_untie h.2) (warmCall_untie h.2)) (fun _ _ _ h ↦ h) (fun _ h ↦ h.1.resolve_right fun hn ↦ hn h.2) fun _ e _ _ ⟨h1, s, q, r, hb, hL, hE⟩ ↦ ⟨h1, by
          obtain ⟨σb, sc, hP⟩ := hE.ready
          replace hP : PoolReady σb T r.p r.wp (tb + addrOf workerIdDtpoffLabel) sc e.data.dmem := hP
          exact ⟨s, q, r, hb, hL, ⟨σb, sc, hP⟩, fun _ _ _ _ _ _ h ↦ ready_same hP h h2⟩⟩
  obtain ⟨σw, -, hle⟩ := hwin hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
  obtain ⟨σb, T', pool, wp, sc, w, hEnd, t, htb, hoff, rfl, hK, hY⟩ := Cx.Ended.backReady (rt := rt) (σ := σ)
    (c := coldCxOf Ep rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m) rfl rfl E.start n1 F.dispatcher
    hseed (fun q hq ↦ (F.seedOff q hq).2.2.2.1) (F.rate.1 ▸ F.rate.2) hkeep n6 h2 hT hR hQ hE
  exact kept_on_in (retained_of_build K B F hpow W hpc hEnd t hK hY htb hoff hT hle ⟨fun _ h ↦ topologyAt_unique ht h, fun hu ↦ absurd hc.once hu⟩)

/-- The run where a pool is there at 118, or none is needed. -/
private theorem inPool_warm_in {μ : ChainKind} {Ep : MachineState → Prop} (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m) (hT : T < 2 ^ 64)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPoolOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have htb := W.tbs
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hseed : SeedIn S σ T pool wp tb sc (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (inRegions_sub hx hsS)
    offPool := fun b hbm ↦ hb b (hsS b hbm) }
  have hkeep : Keeps σ T pool wp sc a hold m := ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff,
    fun q hq hx ↦ hs q hq (inRegions_sub hx hsH), fun b hbm ↦ hb b (hsH b hbm)⟩
  refine (W.chain_in (b := b0) (C := C0) (K := fun w e L C ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m e)
    (fun _ _ _ {_ _} hd h ↦ ⟨h.1.anti hd, h.2⟩) F.args.lanesHeld F.spanBound B hcb hka K.fills hcs
    fun cut C stop ⟨σw, hw⟩ hpc hE hQ ↦ ?_).mono fun _ _ h ↦ .inl ⟨T, pool, wp, sc, htb, W.offEq, ⟨W.buildPre, F.args.lanesHeld⟩,
      ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩, h.map (fun _ hx ↦ .inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
      (fun _ ⟨σw, hw⟩ ↦ ⟨σw, window_of_state hw W.buildPre htb W.offEq hT F.rows.agrees.blocksSize⟩) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ h ↦ h⟩
  obtain ⟨σb, lines, hB⟩ := BuildPostRtTabs.toEnd hE.1
  obtain ⟨w, E, t⟩ := WarmStart.endAt W hB hE.2 hQ hseed (F.rate.1 ▸ F.rate.2) hkeep n6
  obtain ⟨σ', lines', _, -, -, -, -, -, hD, -, hit, -, hs', -⟩ := BuildPostRtTabs.toEnd hE.1
  have hp := ProverAsm.Layout.X64.Build.Back.placed_of_build W.buildPre W.placed hD hs'
  have hpl : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem := W.ready
  obtain ⟨_, -, -, -, -, -, hDb, -⟩ := id hB
  exact (kept_on_in (retained_of_build K B F hpow W hpc E t (W.retained hR hS hB hE.2) (W.stays hR hS hB) htb W.offEq hT hw.stackLe
    ⟨fun _ h ↦ topologyAt_unique hpl.1.1 h, fun _ ↦ ⟨hDb.2.2.2.2.2.2.2, .of_ready hpl⟩⟩)).mono fun _ _ h ↦
    ⟨h, .inl ⟨hpc, σ', lines', hD, ⟨hp.scratch, hp.starts, hp.tables, hp.buffers⟩, hit⟩⟩

/-- **`build_inPool_ends_in`, and with no pool at 118 and two threads or more the pool at 2656 is the one that the setup of `POOL` made** in this run: its call and its return come after 118 and before 2656 (`BuildInSetupOf`). -/
theorem build_inPool_made_in {μ : ChainKind} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPoolOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩]) ∧
    ∀ n, 2 ≤ n → PoolUninit m.dmem → TopologyAt n m.dmem → BuildInSetupOf Ep rt S Si k σ M tb tlsOff x pi hold a m n L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  have h8 : 8 ≤ S := by have := B.si; omega
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · by_cases h2 : 2 ≤ T
    · exact (inCuts_two_made_in (hE hc.once) K F B hpow h2 hT ht hc ho R.link (R.window.image_reads F hc.once ht h2) n2 n3 n6 R.image hR).mono fun _ _ h ↦ ⟨.inr ⟨hc.once, ⟨T, h2, ht⟩, h.cuts hc.once h2 ht⟩, fun n _ _ hn ↦ by
        obtain rfl := topologyAt_unique ht hn
        exact h⟩
    obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
    obtain rfl : T = 1 := by omega
    have W := (F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image).one F.link
    exact (inPool_warm_in K F B hpow W hT (scratchPre_cold ho) blocksOffPool_one n6 hR hS).mono fun _ _ h ↦ ⟨h, fun n h2 _ hn ↦ absurd (topologyAt_unique ht hn) (by omega)⟩
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact (inPool_warm_in K F B hpow (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image) hT hs hb n6 hR hS).mono fun _ _ h ↦ ⟨h, fun n h2 hu hn ↦ absurd hu (ready_not_uninit hready (topologyAt_unique hn hready.1.1 ▸ h2))⟩

/-- **The build from 118 in one chain, with the pool at 2656**, for every state of the pool and every count of threads. The premises are those of `build_onPath`. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem build_inPool_ends_in {μ : ChainKind} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPoolOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  (build_inPool_made_in hE K F B hpow R hR hS).mono fun _ _ h ↦ h.1

/-- `build_inPool_ends_in` for some path (`Can`). -/
theorem build_inPool_ends {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPoolOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inPool_ends_in (μ := .path) hE K F B hpow R hR hS

/-- **The build from 118 in one chain, with the pool at 2656**, for every state of the pool and every count of threads. The premises are those of `build_onPath`. -/
theorem build_inPool_in {μ : ChainKind} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPool rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inPool_ends_in (fun _ _ ↦ (B.df.hole _).from) K F B hpow R hR hS

/-- `build_inPool_in` for some path (`Can`). -/
theorem build_inPool (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPool rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inPool_in (μ := .path) K F B hpow R hR hS

/-- **The build from 118 in one chain**, for every state of the pool and every count of threads. The premises are those of `build_onPath`. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem build_inCuts_ends_in {μ : ChainKind} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  (build_inPool_ends_in hE K F B hpow R hR hS).mono fun _ _ h ↦ h.cuts

/-- `build_inCuts_ends_in` for some path (`Can`). -/
theorem build_inCuts_ends {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInCutsOf namedLeg Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inCuts_ends_in (μ := .path) hE K F B hpow R hR hS

/-- **The build from 118 in one chain**, for every state of the pool and every count of threads. The premises are those of `build_onPath`. -/
theorem build_inCuts_in {μ : ChainKind} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInCuts rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inCuts_ends_in (fun _ _ ↦ (B.df.hole _).from) K F B hpow R hR hS

/-- `build_inCuts_in` for some path (`Can`). -/
theorem build_inCuts (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInCuts rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_inCuts_in (μ := .path) K F B hpow R hR hS

end

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` in a call of Prove, from its entry to the build's start**, step by step: the state at 69, or the return of a run with unconstrained reads (`FrontErr`); from 69 the build's start at 118 with its facts, or the error exit at 112 (`FrontErr`), or a stop inside `layout_of`. The run comes to no cut of the build
(`FrontCode`). Where no pool is at 118, none was at Prove's entry. -/
theorem execution_to118 [CallShape] {Bs : HeapBlock → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (K : FrontCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Eventually (step1 Host.exe) (fun s ↦ FrontErr (warmHold σ1 tb T pool wp sc st.data.dmem) C b.rt (execStack b) cd σ1 x program e ks ebl kbl x.rho st.data s ∨
        ∃ d, s = ⟨d, Host.addrOf (cd + 69)⟩ ∧ At69 st.data d ∧ Eventually (step1 Host.exe) (fun s' ↦ FrontErr (warmHold σ1 tb T pool wp sc st.data.dmem) C b.rt (execStack b) cd σ1 x program e ks ebl kbl x.rho st.data s' ∨
          LayoutStopOf Lc b.rt (execStack b) cd d s' ∨
          ∃ (m1 : MachineData) (σ2 : RtState) (a : BuildArgs), s' = ⟨m1, Host.addrOf (cd + 118)⟩ ∧
            At118At cold b.rt (warmHold σ1 tb T pool wp sc st.data.dmem) st.data (execStack b + 8) σ1 T pool wp cell tb sc st.data d σ2 m1 ∧
            Entry b.rt (execStack b + 8) σ2 tb off x (reg st.data .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧ BuildRest (execStack b + 8) σ2 tb off a m1 ∧ ProgramPowersAt σ2 m1.dmem ∧
            (PoolUninit m1.dmem → PoolUninit b.m0.dmem) ∧
            ∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ2 tb off M m1 ∧ BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ2 tb M t a m1 ∧ BlocksFrom Bs m σ2 M a m1) s) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc, hkb⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans K.entry
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hlo := LayoutCall.of_front K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hP⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path ht
  have hK := he'.coldCaller A.shared.image A.shared.writes fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1
  obtain ⟨_, hp2⟩ := K.dropTrace
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, ?_⟩
  refine (prove_head (S := execStack b) K.main hp2 (by omega) hlib.2.2.2.2.2.2.2.2.1 C (headRepr_run Block) hpre.1).mono fun s hs ↦ ?_
  rcases hs with ⟨hu, hpc, hA⟩ | hs
  swap
  · exact .inl (.inl hs)
  obtain ⟨d, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine .inr ⟨d, rfl, hA, (front_cut_alloc W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM hu hA (powLens_of hrun hpre.1 hL hA)).mono fun s' hs' ↦ ?_⟩
  rcases hs' with ⟨hpc, σ', h1'⟩ | ⟨hpc, he2⟩ | hs'
  · obtain ⟨m1, pc⟩ := s'
    obtain rfl : pc = _ := hpc
    obtain ⟨a, hE, hR, hpow, hfr⟩ := entry_at118 W hP hpl hG hT hb L.build L.path hpre hstk hL hM hC hrun hspan h1' (A.made.stacked hv) rfl hK.late
    obtain ⟨M, t, hMr, hB', hBl⟩ := he'.build118 A.shared.image A.shared.writes h1' hR.image hfr hkb
    exact .inr (.inr ⟨m1, σ', a, rfl, h1', hE, hR, hpow, fun h ↦ Classical.byContradiction fun hn ↦ he'.pool118 h1' hn h, M, t, hMr, hB', hBl⟩)
  · exact .inl (.inr ⟨hpc, d, hA, he2⟩)
  · exact .inr (.inl (hs'.to hLc))

/-- **`execution_inCuts_ends` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem execution_inCuts_causes_in [CallShape] {μ : ChainKind} {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      CanIn μ b0 C0 st (fun L ↦ ExecutionInOf namedLeg Ep Lc Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) := by
  have h1 := B.build
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts B.contracts B.df (by show b.rt.budget + 124488 ≤ b.S - 3968 + 8; omega) B.worker
  obtain ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, h⟩ := execution_to118 hLc K.front L E B hv hX A h hb
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, .next h fun s hs _ _ ↦ ?_⟩
  rcases hs with hs | ⟨d, rfl, hA, h⟩
  · exact .pure fun _ hL ↦ ⟨s, hL, .inl hs⟩
  refine .next h fun s' hs' _ _ ↦ ?_
  rcases hs' with hs' | hs' | ⟨m1, σ', a, rfl, h1', hE, hR, hpow, hun, M, t, hMr, hB', hBl⟩
  · exact .pure fun _ hL ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, s', hL, .inl hs'⟩⟩
  · exact .pure fun _ hL ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, s', hL, .inr (.inl hs')⟩⟩
  have hN' := fun h ↦ hN (hun h)
  exact ((build_onPath_ends_in hN' K hE hB hpow hR hMr.ready hMr.safe).and (build_inCuts_ends_in hN' K hE hB hpow hR hMr.ready hMr.safe)).mono fun _ hL h ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, _, hL,
    .inr (.inr ⟨m1, σ', a, rfl, h1', hE, hR, hpow, M, t, hMr, hB', hBl, h.1, h.2⟩)⟩⟩

/-- `execution_inCuts_causes_in` for some path (`Can`). -/
theorem execution_inCuts_causes [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} {Lc : LayoutEnds} (hLc : HasAlloc Lc) (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Can b0 C0 st (fun L ↦ ExecutionInOf namedLeg Ep Lc Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_inCuts_causes_in (μ := .path) hLc hN K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry on one path** (`ExecutionIn`). The premises and the steps are those of `execution_onPath`. The setup of `POOL` ends in `Ep` only (`hN`). -/
theorem execution_inCuts_ends_in [CallShape] {μ : ChainKind} {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      CanIn μ b0 C0 st (fun L ↦ ExecutionInOf namedLeg Ep LayoutCause Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_inCuts_causes_in hasAlloc_cause hN K L E B hv hX A h hb

/-- `execution_inCuts_ends_in` for some path (`Can`). -/
theorem execution_inCuts_ends [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Can b0 C0 st (fun L ↦ ExecutionInOf namedLeg Ep LayoutCause Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_inCuts_ends_in (μ := .path) hN K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry on one path** (`ExecutionIn`). The premises and the steps are those of `execution_onPath`. -/
theorem execution_inCuts_in [CallShape] {μ : ChainKind} {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      CanIn μ b0 C0 st (fun L ↦ ExecutionIn Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_inCuts_ends_in (fun _ _ ↦ ((B.df.up (Nat.le_add_right _ 8)).pool.hole _).from) K L E B hv hX A h hb

/-- `execution_inCuts_in` for some path (`Can`). -/
theorem execution_inCuts [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Can b0 C0 st (fun L ↦ ExecutionIn Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_inCuts_in (μ := .path) K L E B hv hX A h hb

/-- **`prove_execution`'s chain with each leg up to its first stop.** `BuildOn` in it stays as it is. -/
theorem ExecutionInOf.first {Ep : MachineState → Prop} {Lc : LayoutEnds} {Bs : HeapBlock → Prop} {cold : Option Nat} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 mx : MachineData} {rt : Runtime} {S Si k T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    {program : ProverAsm.Model.Shim.Program} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks} {bl ebl kbl : List HeapBlock}
    {ρ κ : Nat} {img : MemoryImage κ} {steps : Array Step} {L D : List MachineState}
    (h : ExecutionInOf namedLeg Ep Lc Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc off x program e ks bl ebl kbl ρ img steps mx L D) :
    ExecutionInOf firstLeg Ep Lc Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc off x program e ks bl ebl kbl ρ img steps mx L D := by
  obtain ⟨s, hs, h | ⟨d, h1, h2, s', hs', h⟩⟩ := h
  · exact ⟨s, hs, .inl h⟩
  refine ⟨s, hs, .inr ⟨d, h1, h2, ?_⟩⟩
  rcases first_or (Stop := LayoutStopOf Lc rt S k d) hs' with ⟨q, h3, h4⟩ | h3
  · exact ⟨q, h3, .inr (.inl h4)⟩
  exact ⟨s', h3, h.imp_right (.imp_right fun ⟨m1, σ1, a, a1, a2, a3, a4, a5, M, t, a6, a7, a8, a9, h⟩ ↦ ⟨m1, σ1, a, a1, a2, a3, a4, a5, M, t, a6, a7, a8, a9, BuildInCutsOf.first h⟩)⟩

end

#guard_axioms build_inPool
#guard_axioms build_inPool_in
#guard_axioms build_inPool_made_in
#guard_axioms build_inCuts
#guard_axioms build_inCuts_in
#guard_axioms execution_inCuts
#guard_axioms execution_inCuts_in
#guard_axioms execution_inCuts_causes
#guard_axioms execution_inCuts_causes_in
#guard_axioms ExecutionInOf.first

end ProverAsm.Contract.Prove.Handoff
