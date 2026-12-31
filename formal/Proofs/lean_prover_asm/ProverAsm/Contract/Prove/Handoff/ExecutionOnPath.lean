module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverAsm.Contract.Prove.FillsInOrder118
public import ProverAsm.Contract.Prove.Handoff.Window118
public import ProverAsm.Contract.Prove.ProgressAt118
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry through 69 and 118 to the end of its build, on one path (x86-64)

Each definition speaks of a path `L` and of the states `D` that it went through, the last of them the state from which the clause starts. `D ++ [q] <+ L` says that the path went through `D`,
then `q`.

- `CutsOn`: after 118: the window (1856), the lanes' join (2009), the end of the build (2656), the end of the trace's drop (2658), in this order;
- `PoolOn`: after 118: the pool after the build; `FillsInOrder`: the six fills;
- `BuildOn`: the three on one path; `ExecutionOn`: after `prove_execution`'s entry: 69, then 118 with `BuildOn`;
- **`execution_onPath`**: from `prove_execution`'s entry in a call of Prove each run comes to a state for which there is such a path from Prove's entry. The steps are those of `prove_execution_retained_blocks`.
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
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs Can CanIn ChainKind)
open NativeRustc.ElfWitness (Sizes FlatSec)
open scoped List

@[expose] public section

/-- **The end `e` of the build (2656) with the end `f` of the trace's drop (2658)**: `RetainedCut` with the state `f` in the place of the run to it. -/
def DropDone [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m cut : MachineData) (e f : MachineState) : Prop :=
  ∃ σb T pool wp sc chunk w, 0 < chunk ∧
    ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
    TraceAt e.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
    let freed := traceBlocks e.data.dmem (proveBuildLoc.trace m)
    PacketAt rt S σb tb tlsOff x pi a hold freed m cut T pool wp sc w e.data ∧ WitnessKept a w e.data ∧
    RetainedAt σ M m σb tb tlsOff T pool wp sc e.data ∧
    f.pc = Host.addrOf (k + 2658) ∧ ∃ σd, σd.live = freed.foldl List.erase σb.live ∧
      PacketAt rt S σd tb tlsOff x pi a hold [] m cut T pool wp sc w f.data ∧ WitnessKept a w f.data ∧
      (ProgramPowersAt σd f.data.dmem ∧ TablesBuilt f.data.dmem) ∧
      witnessBlocks f.data.dmem (proveBuildLoc.witness m) = witnessBlocks e.data.dmem (proveBuildLoc.witness m) ∧
      layoutBlocks a.layout f.data.dmem (frameAt m 1896) = layoutBlocks a.layout e.data.dmem (frameAt m 1896) ∧
      gPowBlocks f.data.dmem = gPowBlocks e.data.dmem ∧
      WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) f.data.dmem = WarmMem σb T pool wp sc (tb + addrOf workerIdDtpoffLabel) e.data.dmem ∧
      RetainedAt σ M m σd tb tlsOff T pool wp sc f.data ∧
      (∀ q, FixedByte q → f.data.dmem.get? q = m.dmem.get? q) ∧ StaysAt S σ M tb (buildFreed a m) m σd T pool wp sc f.data

/-- **The build's cuts after its start `m` at 118, in their order**: the window `w` (1856), the join `j` of the lanes' fill (2009), the end `e` of the build (2656), the end `f` of the
trace's drop (2658). The first stop ends the list. -/
def CutsOnOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ w, D ++ [w] <+ L ∧ (BuildStopOf Ep rt k tb tlsOff m w ∨ (w.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m w.data) ∧
    ∃ j, D ++ [w] ++ [j] <+ L ∧ (BuildStopOf Ep rt k tb tlsOff m j ∨ (j.pc = Host.addrOf (k + 2009) ∧
        ProverAsm.Statement.Commit.KsAt j.data.dmem (stateBase w.data) (keccakInputsOf a.blocks (shape a).n).toList) ∧
      ∃ e, D ++ [w] ++ [j] ++ [e] <+ L ∧ (BuildStopOf Ep rt k tb tlsOff m e ∨ (e.pc = Host.addrOf (k + 2656) ∧ RetainedCut rt S k σ M tb tlsOff x pi hold a m w.data e) ∧
        ∃ f, D ++ [w] ++ [j] ++ [e] ++ [f] <+ L ∧ (AllocationStop f ∨ DropDone rt S k σ M tb tlsOff x pi hold a m w.data e f))))

/-- **`CutsOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev CutsOn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  CutsOnOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ M tb tlsOff x pi hold a m L D

/-- **The pool after the build** at a state after 118: `ProgressRun` with this state in the place of the run to it. -/
def PoolOnOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  ∃ p, D ++ [p] <+ L ∧
    ((∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ BuildPreHeld rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m ∧
        PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m p) ∨
      (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ PoolCutOf Ep rt k tb tlsOff m p))

/-- **`PoolOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev PoolOn [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  PoolOnOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S k σ tb tlsOff a m L D

/-- **The build from its start `m` at 118, on the path `L`**: its cuts, the six fills in their order with a pool's setup on a stack `Si`, and the pool after it. All three start at the same
state, and are on the same path. This does not say where a fill is against the cuts. -/
structure BuildOnOf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop where
  cuts : CutsOnOf Ep rt S k σ M tb tlsOff x pi hold a m L D
  fills : FillsInOrderOf Ep rt S Si k tb tlsOff a m L D
  pool : PoolOnOf Ep rt S k σ tb tlsOff a m L D

/-- **`BuildOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev BuildOn [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  BuildOnOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) rt S Si k σ M tb tlsOff x pi hold a m L D

/-- **`prove_execution` from its entry `mx` on the path `L`**, after the states `D`, `mx`'s the last. First the state at 69, or the return of a run with unconstrained reads (`FrontErr`).
Then the build's start at 118, with its facts, the ready state with the memory `M` that the process keeps (`ReadyFrom`, `BuildFrom`), the blocks `Bs` as at `cpu::prove`'s
call (`BlocksFrom`), and `BuildOn`; or the error exit at 112
(`FrontErr`), or a stop inside `layout_of`. `Z`, `σ0`, `m0`: `cpu::prove`'s call. -/
def ExecutionOnOf [Host] (Ep : MachineState → Prop) {Block : Type} (Bs : HeapBlock → Prop) (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (rt : Runtime) (S Si k : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (bl ebl kbl : List HeapBlock) (ρ : Nat) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (L D : List MachineState) : Prop :=
  ∃ s, D ++ [s] <+ L ∧ (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx s ∨
    ∃ d, s = ⟨d, Host.addrOf (k + 69)⟩ ∧ At69 mx d ∧ ∃ s', D ++ [s] ++ [s'] <+ L ∧
      (FrontErr (warmHold σ tb T pool wp sc mx.dmem) C rt S k σ x program e ks ebl kbl ρ mx s' ∨ LayoutStopIn rt S k d s' ∨
        ∃ (m1 : MachineData) (σ1 : RtState) (a : BuildArgs), s' = ⟨m1, Host.addrOf (k + 118)⟩ ∧
          At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1 ∧
          Entry rt (S + 8) σ1 tb tlsOff x (reg mx .r8) img steps (bl ++ gPowBlocks m1.dmem) a m1 ∧ BuildRest (S + 8) σ1 tb tlsOff a m1 ∧ ProgramPowersAt σ1 m1.dmem ∧
          ∃ M t, ReadyFrom Z σ0 m0 σ1 tb tlsOff M m1 ∧ BuildFrom Z σ0 m0 (S + 8) σ1 tb M t a m1 ∧ BlocksFrom Bs m0 σ1 M a m1 ∧
            BuildOnOf Ep rt (S + 8) Si k σ1 M tb tlsOff x (reg mx .r8) (bl ++ gPowBlocks m1.dmem) a m1 L (D ++ [s] ++ [s'])))

/-- **`ExecutionOnOf` where the setups' stops are what the trusted contracts allow**: for `POOL`'s one of its named ends (`PoolStopFrom`). -/
abbrev ExecutionOn [Host] {Block : Type} (Bs : HeapBlock → Prop) (cold : Option Nat) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (rt : Runtime) (S Si k : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (bl ebl kbl : List HeapBlock) (ρ : Nat) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (L D : List MachineState) : Prop :=
  ExecutionOnOf (ProverX64V3Clmul.DispKit.PoolStopFrom tb tlsOff ⟨mx, Host.addrOf k⟩) Bs cold C Z σ0 m0 rt S Si k σ T pool wp cell tb sc tlsOff x program e ks bl ebl kbl ρ img steps mx L D

end

public section

variable [Host] {b0 : MachineState} {C0 : List MachineState}

/-- **The build from its start at 118 on one path.** The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem build_onPath_ends_in {μ : ChainKind} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m)
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildOnOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have cuts : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ CutsOnOf Ep rt S k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
    refine .next (packets_retained_all_ends hE K F B hpow R hR hS) fun w hw _ _ ↦ ?_
    rcases hw with hw | ⟨p1, σw, hwin, hj⟩
    · exact .pure fun _ hL ↦ ⟨w, hL, .inl hw⟩
    refine .next hj fun j hj _ _ ↦ ?_
    rcases hj with hj | ⟨p2, hks, he⟩
    · exact .pure fun _ hL ↦ ⟨w, (List.sublist_append_left _ _).trans hL, .inr ⟨⟨p1, σw, hwin⟩, j, hL, .inl hj⟩⟩
    refine .next he fun e he _ _ ↦ ?_
    rcases he with he | ⟨p3, he⟩
    · exact .pure fun _ hL ↦ ⟨w, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL, .inr ⟨⟨p1, σw, hwin⟩, j, (List.sublist_append_left _ _).trans hL,
        .inr ⟨⟨p2, hks⟩, e, hL, .inl he⟩⟩⟩
    obtain ⟨σb, T, pool, wp, sc, chunk, wt, h1, h2, h3, h4, h5, h5w, h6, h7, h8, h9, h10, h11, hf⟩ := id he
    refine .next hf fun f hf _ _ ↦ .pure fun _ hL ↦ ?_
    have hL1 := (List.sublist_append_left _ _).trans hL
    have hL2 := (List.sublist_append_left _ _).trans hL1
    refine ⟨w, (List.sublist_append_left _ _).trans hL2, .inr ⟨⟨p1, σw, hwin⟩, j, hL2, .inr ⟨⟨p2, hks⟩, e, hL1, .inr ⟨⟨p3, he⟩, f, hL, hf.imp_right fun ⟨q1, σd, q2, q3, q4⟩ ↦
      ⟨σb, T, pool, wp, sc, chunk, wt, h1, h2, h3, h5, h5w, h9, q1, σd, q2, q3, q4⟩⟩⟩⟩⟩
  have pool : CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ PoolOnOf Ep rt S k σ tb tlsOff a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
    rcases progress_run_ends hE K F B hpow R with ⟨T, pool, wp, sc, h1, h2, h3, h4, h⟩ | ⟨h1, h2, h⟩
    · exact .next h fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨p, hL, .inl ⟨T, pool, wp, sc, h1, h2, h3, h4, hp⟩⟩
    · exact .next h fun p hp _ _ ↦ .pure fun _ hL ↦ ⟨p, hL, .inr ⟨h1, h2, hp⟩⟩
  exact (cuts.and ((fillsInOrder_run_ends_in hE K F B hpow R).and pool)).mono fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩

/-- `build_onPath_ends_in` for some path (`Can`). -/
theorem build_onPath_ends {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m)
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildOnOf Ep rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_onPath_ends_in (μ := .path) hE K F B hpow R hR hS

/-- **The build from its start at 118 on one path.** -/
theorem build_onPath_in {μ : ChainKind} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m)
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    CanIn μ b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildOn rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_onPath_ends_in (fun _ _ ↦ (B.df.hole _).from) K F B hpow R hR hS

/-- `build_onPath_in` for some path (`Can`). -/
theorem build_onPath {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff) (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m)
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildOn rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) :=
  build_onPath_in (μ := .path) K F B hpow R hR hS

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution` in a call of Prove, from its entry on one path** (`ExecutionOn`). The premises are those of `prove_execution_retained_blocks`. The setup of `POOL` ends in `Ep` only (`hN`). -/
theorem execution_onPath_ends_in [CallShape] {μ : ChainKind} {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      CanIn μ b0 C0 st (fun L ↦ ExecutionOnOf Ep Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc, hkb⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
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
  have hB : ColdLibsDf b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibsDf.of_contracts B.contracts B.df (by omega) B.worker
  have hlo := LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (S := execStack b) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨cold, T, pool, wp, sc, W, hT, hpre, hpl, hG, hP⟩ := pool_shared he' A.shared.image A.shared.writes A.shared.hole L.path ht
  have hK := he'.coldCaller A.shared.image A.shared.writes fun r hr q hq ↦ ((image_stack W rfl r hr).2 q hq).2.1
  obtain ⟨_, hp2⟩ := K.dropTrace
  refine ⟨σ1, e, ks, ebl, kbl, cold, T, pool, wp, sc, hran, ?_⟩
  refine .next (prove_head (S := execStack b) K.main hp2 (by omega) hlib.2.2.2.2.2.2.2.2.1 C (headRepr_run Block) hpre.1) fun s hs _ _ ↦ ?_
  rcases hs with ⟨hu, hpc, hA⟩ | hs
  swap
  · exact .pure fun _ hL ↦ ⟨s, hL, .inl (.inl hs)⟩
  obtain ⟨d, pc⟩ := s
  obtain rfl : pc = _ := hpc
  refine .next (front_cut W hT hpre.1.1.1.2.2.1 K.main (headRepr_run Block) hlo hpre hL hM hu hA (powLens_of hrun hpre.1 hL hA)) fun s' hs' _ _ ↦ ?_
  rcases hs' with ⟨hpc, σ', h1'⟩ | ⟨hpc, he2⟩ | hs'
  · obtain ⟨m1, pc⟩ := s'
    obtain rfl : pc = _ := hpc
    obtain ⟨a, hE, hR, hpow, hfr⟩ := entry_at118 W hP hpl hG hT hb L.build L.path hpre hstk hL hM hC hrun hspan h1' (A.made.stacked hv) rfl hK.late
    obtain ⟨M, t, hMr, hB', hBl⟩ := he'.build118 A.shared.image A.shared.writes h1' hR.image hfr hkb
    exact (build_onPath_ends_in (fun h ↦ hN (Classical.byContradiction fun hn ↦ he'.pool118 h1' hn h)) K hE hB hpow hR hMr.ready hMr.safe).mono fun _ hL h ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, _, hL,
      .inr (.inr ⟨m1, σ', a, rfl, h1', hE, hR, hpow, M, t, hMr, hB', hBl, h⟩)⟩⟩
  · exact .pure fun _ hL ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, s', hL, .inl (.inr ⟨hpc, d, hA, he2⟩)⟩⟩
  · exact .pure fun _ hL ↦ ⟨_, (List.sublist_append_left _ _).trans hL, .inr ⟨d, rfl, hA, s', hL, .inr (.inl hs')⟩⟩

/-- `execution_onPath_ends_in` for some path (`Can`). -/
theorem execution_onPath_ends [CallShape] {Bs : HeapBlock → Prop} {Ep : MachineState → Prop} (hN : PoolUninit b.m0.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt b.rt d) (b.rt.budget + 8) tb off) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Can b0 C0 st (fun L ↦ ExecutionOnOf Ep Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_onPath_ends_in (μ := .path) hN K L E B hv hX A h hb

/-- **`prove_execution` in a call of Prove, from its entry on one path** (`ExecutionOn`). The premises are those of `prove_execution_retained_blocks_on`. -/
theorem execution_onPath_in [CallShape] {μ : ChainKind} {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      CanIn μ b0 C0 st (fun L ↦ ExecutionOn Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_onPath_ends_in (fun _ _ ↦ ((B.df.up (Nat.le_add_right _ 8)).pool.hole _).from) K L E B hv hX A h hb

/-- `execution_onPath_in` for some path (`Can`). -/
theorem execution_onPath [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step} (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m) {st : MachineState}
    (h : AtExecutionWith Bs C (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st)
    (hb : TablesBuilt st.data.dmem) :
    ∃ (σ1 : RtState) (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)) (ks : ProverAsm.Model.Orch.Blocks) (ebl kbl : List HeapBlock)
      (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      Can b0 C0 st (fun L ↦ ExecutionOn Bs cold C (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b) (b.rt.budget + 8) cd σ1 T pool wp cell tb sc off x program e ks
        bl ebl kbl x.rho img steps st.data L (C0 ++ [st])) :=
  execution_onPath_in (μ := .path) K L E B hv hX A h hb

end

#guard_axioms build_onPath
#guard_axioms build_onPath_in
#guard_axioms execution_onPath
#guard_axioms execution_onPath_in

end ProverAsm.Contract.Prove.Handoff
