module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public import ProverAsm.Contract.Prove.RunCode
public import ProverAsm.Contract.Prove.BuildCallsAt118
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Runtime.HoleDrain
import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Layout.X64.Tables.NCommitted
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Witness.X64.BlockLanes.Spec
import ProverAsm.Heavy

/-!
# The prover's own call meets what P.05 gained (x86-64)

- `code_at_prover`: the functions of the pinned prover (`ListPlaced`) have each list of code of `P05Fixed`;
- **`premises_at_prover`**: from these functions, the library's contracts at the least stack `rt.budget`, `DfKept`, `rt.budget + 51888` bytes for a worker and `rt.budget + 124488` for the build, there are stacks at which
  every premise of `P05BuildProgressFixed` and `P05TableFillReturnFixed` holds that speaks of no state. These two bounds are those of the prover (`ProveLibrary`);
- `tausFit_at_prover`: the build's start in a call of the prover (`Handoff.Entry`) has `TausFit`.

- **`BuildMet`, `FillMet`**: all premises of the clause on the build, and of the clause on a fill, at one state. `BuildMet.run`, `FillMet.run`: with them the clause says what the run from this state does;
- **`buildMet_of_start`, `fillsMet_of_start`**: the build's start in a call of the prover (`FillStart`) has `BuildMet`, and its run comes to each of the six calls of a fill with `FillMet`. With no pool at the start and two
threads or more it has `NoPoolMet`, all premises of the clause for a build with no pool, and a call of a fill can come before the pool is set up (`ColdCall`).
-/

namespace Frozen.P05

open NativeRustcX64 ProverAsm.Statement ProverAsm.Runtime Wave0.Runtime
open ProverAsm.Statement.X64
open ProverAsm.Contract.Layout (BuildArgs BlockLanesIntoSpec NCommittedSpec TausFit)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)

public section

variable [Host] {rt : Runtime} {Sw Sbuild : Nat} {tb cell : BitVec 64} {off : Nat}

/-- The function at place `b` of the directory at place `a` is placed. -/
private theorem placed_in (h : ListPlaced) {a b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The pinned prover has all the code that `P05Fixed` names.** -/
theorem code_at_prover (h : ListPlaced) : BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) := by
  intro c hc
  simp only [RuntimeBodies, BuildBodies, FillBodies, FillBodiesMore, BuildBodiesMore, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact placed_in h (dir := poolFns) (a := 8) (b := 10) (l := ProverX64V3Clmul.Pool.ParallelDrain.entryLabel) rfl rfl
  · exact placed_in h (dir := poolFns) (a := 8) (b := 11) (l := ProverX64V3Clmul.Pool.ParallelPoolClosure0.entryLabel) rfl rfl
  · exact placed_in h (dir := poolFns) (a := 8) (b := 17) (l := ProverX64V3Clmul.Pool.TopologyTopologyClosure0.entryLabel) rfl rfl
  · exact placed_in h (dir := isaFns) (a := 4) (b := 27) (l := ProverX64V3Clmul.Isa.OnceCall.entryLabel) rfl rfl
  · exact placed_in h (dir := executeFns) (a := 2) (b := 27) (l := ProverX64V3Clmul.Execute.ExecuteRunClosure0.entryLabel) rfl rfl
  · exact placed_in h (dir := runtimeFns) (a := 10) (b := 47) (l := ProverX64V3Clmul.Runtime.ReserveCore.entryLabel) rfl rfl
  · exact placed_in h (dir := poolFns) (a := 8) (b := 3) (l := ProverX64V3Clmul.Pool.Closure0Closure0.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 23) (l := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.entryLabel) rfl rfl
  · exact placed_in h (dir := keccakGkrFns) (a := 6) (b := 43) (l := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 11) (l := ProverX64V3Clmul.Witness.Closure5Closure2.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 12) (l := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 30) (l := ProverX64V3Clmul.Witness.TableFill.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 31) (l := ProverX64V3Clmul.Witness.TableFill2.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 32) (l := ProverX64V3Clmul.Witness.TableFill3.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 33) (l := ProverX64V3Clmul.Witness.TableFill4.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 34) (l := ProverX64V3Clmul.Witness.TableFill5.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 7) (l := ProverX64V3Clmul.Witness.Closure0Closure22.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 8) (l := ProverX64V3Clmul.Witness.Closure0Closure23.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 10) (l := ProverX64V3Clmul.Witness.Closure2Closure2.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 9) (l := ProverX64V3Clmul.Witness.Closure0Closure24.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 6) (l := ProverX64V3Clmul.Witness.Closure0Closure2.entryLabel) rfl rfl
  · exact placed_in h (dir := verifierFns) (a := 13) (b := 3) (l := ProverX64V3Clmul.Verifier.FieldClmul.entryLabel) rfl rfl
  · exact placed_in h (dir := fieldFns) (a := 3) (b := 3) (l := ProverX64V3Clmul.Field.F64Inv.entryLabel) rfl rfl
  · exact placed_in h (dir := fieldFns) (a := 3) (b := 8) (l := ProverX64V3Clmul.Field.Gf264Frobenius.entryLabel) rfl rfl
  · exact placed_in h (dir := keccakFns) (a := 5) (b := 0) (l := ProverX64V3Clmul.Keccak.Keccak256KeccakF.entryLabel) rfl rfl
  · exact placed_in h (dir := keccakGkrFns) (a := 6) (b := 3) (l := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.entryLabel) rfl rfl
  · exact placed_in h (dir := keccakFns) (a := 5) (b := 3) (l := ProverX64V3Clmul.Keccak.WitnessXor.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 40) (l := ProverX64V3Clmul.Witness.TablePadding.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 41) (l := ProverX64V3Clmul.Witness.TablePadding2.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 42) (l := ProverX64V3Clmul.Witness.TablePadding3.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 43) (l := ProverX64V3Clmul.Witness.TablePadding4.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 44) (l := ProverX64V3Clmul.Witness.TablePadding5.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 18) (l := ProverX64V3Clmul.Witness.SplitStackClosure1Closure0.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 22) (l := ProverX64V3Clmul.Witness.SplitStackClosure1Closure05.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 20) (l := ProverX64V3Clmul.Witness.SplitStackClosure1Closure03.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 21) (l := ProverX64V3Clmul.Witness.SplitStackClosure1Closure04.entryLabel) rfl rfl
  · exact placed_in h (dir := witnessFns) (a := 15) (b := 19) (l := ProverX64V3Clmul.Witness.SplitStackClosure1Closure02.entryLabel) rfl rfl

/-- **Every premise of the two new clauses that speaks of no state holds at the prover's stacks**: the code, the contracts, and the bounds. -/
theorem premises_at_prover (h : ListPlaced) (hrc : RuntimeContracts rt rt.budget Sw tb cell off) (hdk : DfKept) (hSw : rt.budget + 51888 ≤ Sw) (hSb : rt.budget + 124488 ≤ Sbuild) :
    ∃ S Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm, RuntimeContracts rt S Sw tb cell off ∧ BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm ∧ (S ≤ Sj ∧ Sj ≤ Sw ∧ S ≤ Si) ∧ MemcpySpec Sm ∧
      (Sb + 8 ≤ Sbuild ∧ Sl + 8 ≤ Sbuild ∧ Sp + 8 ≤ Sbuild ∧ Sf + 8 ≤ Sbuild ∧ Ss + 8 ≤ Sbuild) ∧ (S ≤ SdFill ∧ SdFill ≤ Sw ∧ rt.budget + 4312 ≤ SdFill) ∧
      (S + 72464 ≤ Sf ∧ Si + 72464 ≤ Sf ∧ 72464 + SdFill + drainFrame ≤ Sf) ∧ (S + 2728 ≤ Sw ∧ ClaimStack rt SdFill ∧ 13696 ≤ Ss ∧ S + 512 ≤ Sp) ∧ RustAllocSpec rt S ∧
      ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S ∧ MemSpecs rt.budget ∧ BlockLanesIntoSpec rt Sb ∧ NCommittedSpec := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have L := ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hrc.1 hdk
  obtain ⟨_, pA⟩ := placed_in h (dir := isaFns) (a := 4) (b := 42) (l := ProverX64V3Clmul.Isa.RustcRustAlloc.entryLabel) (F := ProverX64V3Clmul.Isa.RustcRustAlloc.code) rfl rfl
  obtain ⟨_, pR⟩ := placed_in h (dir := runtimeFns) (a := 10) (b := 47) (l := ProverX64V3Clmul.Runtime.ReserveCore.entryLabel) (F := ProverX64V3Clmul.Runtime.ReserveCore.code) rfl rfl
  obtain ⟨_, pG⟩ := placed_in h (dir := runtimeFns) (a := 10) (b := 13) (l := ProverX64V3Clmul.Runtime.FinishGrowCore.entryLabel) (F := ProverX64V3Clmul.Runtime.FinishGrowCore.code) rfl rfl
  obtain ⟨_, pB⟩ := placed_in h (dir := keccakGkrFns) (a := 6) (b := 54) (l := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.entryLabel) (F := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code) rfl rfl
  obtain ⟨_, pL⟩ := placed_in h (dir := keccakGkrFns) (a := 6) (b := 1) (l := ProverX64V3Clmul.KeccakGkr.Closure0Closure1.entryLabel) (F := ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code) rfl rfl
  obtain ⟨_, pX⟩ := placed_in h (dir := keccakFns) (a := 5) (b := 3) (l := ProverX64V3Clmul.Keccak.WitnessXor.entryLabel) (F := ProverX64V3Clmul.Keccak.WitnessXor.code) rfl rfl
  obtain ⟨_, n1⟩ := placed_in h (dir := witnessFns) (a := 15) (b := 35) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns.entryLabel) (F := ProverX64V3Clmul.Witness.TableNCommittedColumns.code) rfl rfl
  obtain ⟨_, n2⟩ := placed_in h (dir := witnessFns) (a := 15) (b := 36) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns2.entryLabel) (F := ProverX64V3Clmul.Witness.TableNCommittedColumns2.code) rfl rfl
  obtain ⟨_, n3⟩ := placed_in h (dir := witnessFns) (a := 15) (b := 37) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns3.entryLabel) (F := ProverX64V3Clmul.Witness.TableNCommittedColumns3.code) rfl rfl
  obtain ⟨_, n4⟩ := placed_in h (dir := witnessFns) (a := 15) (b := 38) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns4.entryLabel) (F := ProverX64V3Clmul.Witness.TableNCommittedColumns4.code) rfl rfl
  obtain ⟨_, n5⟩ := placed_in h (dir := witnessFns) (a := 15) (b := 39) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns5.entryLabel) (F := ProverX64V3Clmul.Witness.TableNCommittedColumns5.code) rfl rfl
  have up {n : Nat} (hn : rt.budget ≤ n) := contracts_up hrc.1 hn
  have u1 := up (n := rt.budget + 128) (by omega)
  have u2 := up (n := rt.budget + 40984) (by omega)
  refine ⟨rt.budget + 128, rt.budget + 51888, 0, rt.budget + 42384, rt.budget + 640, rt.budget + 124480, rt.budget + 51888, 13696, rt.budget + 128, rt.budget + 40984, rt.budget, ?_, ?_, ?_, L.mem.copy, ?_, ?_, ?_, ?_,
    ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec pA u1.2.2.2.2.1 hrc.1.2.2.2.2.2.2.2.2.2.1 (Nat.add_le_add_left (by decide) _),
    ProverAsm.Runtime.X64.Reserve.reserve_core_spec pR pG hrc.1.2.2.2.2.2.2.1 hrc.1.2.2.2.2.2.2.2.2.1 (Nat.le_refl _) (by decide) (by decide) (by decide), L.mem,
    ProverAsm.Witness.X64.BlockLanes.Into.blockLanesInto_spec_placed pB pL pX u2.2.2.2.2.1 u2.2.2.2.2.2.1 u2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) (by omega),
    ProverAsm.Layout.X64.Tables.nCommitted_spec n5 n1 n2 n3 n4⟩
  · exact ⟨hrc.contracts (by omega) (by omega), fun S' a b ↦ hrc.2.1 S' (by omega) b, hrc.2.2⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **The build's start in a call of the prover has `TausFit`.** -/
theorem tausFit_at_prover {S κ : Nat} {σ : RtState} {x : Input} {pi : BitVec 64} {img : LeanVM.Semantics.MemoryImage κ} {steps : Array LeanVM.Prover.Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (F : ProverAsm.Contract.Prove.Handoff.Entry rt S σ tb off x pi img steps hold a m) : TausFit a.layout := by
  have h := F.admitted
  rw [F.layout] at h ⊢
  exact ProverAsm.Layout.X64.Build.tausFit_of_layoutOf h

end

/-! ## The clauses at one state -/

@[expose] public section

variable [Host]

/-- **All premises of `P05BuildProgressFixed` at the state `m` at directive 118 of `prove_execution` at `k`**, for some stacks and names of the pool: the code, the contracts, the bounds, and the state. -/
def BuildMet (rt : Runtime) (Sw Sbuild k : Nat) (tb cell : BitVec 64) (off : Nat) (σ : RtState) (a : BuildArgs) (m : MachineData) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
    (∃ S Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm, RuntimeContracts rt S Sw tb cell off ∧ BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm ∧ (S ≤ Sj ∧ Sj ≤ Sw ∧ S ≤ Si) ∧ MemcpySpec Sm ∧
      (Sb + 8 ≤ Sbuild ∧ Sl + 8 ≤ Sbuild ∧ Sp + 8 ≤ Sbuild ∧ Sf + 8 ≤ Sbuild ∧ Ss + 8 ≤ Sbuild) ∧ (S ≤ SdFill ∧ SdFill ≤ Sw ∧ rt.budget + 4312 ≤ SdFill) ∧
      (S + 72464 ≤ Sf ∧ Si + 72464 ≤ Sf ∧ 72464 + SdFill + drainFrame ≤ Sf) ∧ (S + 2728 ≤ Sw ∧ ClaimStack rt SdFill ∧ 13696 ≤ Ss ∧ S + 512 ≤ Sp) ∧ RustAllocSpec rt S ∧
      ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S ∧ MemSpecs rt.budget ∧ BlockLanesIntoSpec rt Sb ∧ NCommittedSpec) ∧
    ∃ T p wp, ∃ sc : ProverAsm.Statement.Commit.X64.Scratches, sc.tbs 0 = tb ∧ sc.off = off ∧ ProverAsm.Contract.Layout.BuildPreHeld rt Sbuild σ T p wp cell tb sc ProverAsm.Contract.Layout.proveBuildLoc a m ∧
      PoolPlacement σ T p wp cell sc m.dmem ∧ TausFit a.layout

/-- **All premises of `P05BuildNoPool` at the state `m` at directive 118**, but the condition on the setups' ends. -/
def NoPoolMet (rt : Runtime) (Sbuild Si k : Nat) (tb : BitVec 64) (off : Nat) (σ : RtState) (a : BuildArgs) (m : MachineData) : Prop :=
  ProverAsm.Contract.Prove.PlacedCode.RunCode k ∧ (∃ Sr Sd S2 Sm, ProverAsm.Contract.Prove.EntryImage.ColdLibs rt Sbuild Sr Sd S2 Sm Si tb off) ∧ rt.budget ≤ Si ∧
    (∃ x pi κ, ∃ (img : LeanVM.Semantics.MemoryImage κ) (steps : Array LeanVM.Prover.Step), ∃ hold, ProverAsm.Contract.Prove.Handoff.Entry rt Sbuild σ tb off x pi img steps hold a m) ∧
    ProverAsm.Contract.Prove.Handoff.ProgramPowersAt σ m.dmem ∧ ProverAsm.Contract.Prove.EntryImage.BuildRest Sbuild σ tb off a m ∧ PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem

/-- **All premises of `P05TableFillReturnFixed` at the state `s`, a call of table `t`'s fill**, for some stacks and names of the pool. -/
def FillMet (rt : Runtime) (Sw Sf : Nat) (cell tb : BitVec 64) (off t : Nat) (s : MachineState) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies ++ FillBodiesMore) ∧ (∃ S Sd, RuntimeContracts rt S Sw tb cell off ∧ S ≤ Sd ∧ Sd ≤ Sw ∧ S + 72464 ≤ Sf ∧ 72464 + Sd + drainFrame ≤ Sf ∧ ClaimStack rt Sd) ∧
    MemSpecs rt.budget ∧ ∃ v, (v, ProverAsm.Layout.X64.Build.S4.kindOf t) ∈ ProverAsm.Contract.Layout.tableKinds ∧ s.pc = Kraken.label! v.fill ∧
    ∃ σ T p wp sc a, sc.tbs 0 = tb ∧ sc.off = off ∧ ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, ProverAsm.Layout.X64.Build.S4.kindOf t, a, s.data, none⟩ ∧ PoolPlacement σ T p wp cell sc s.data.dmem

end

public section

variable [Host] {rt : Runtime} {Sw Sbuild Sf k t S Sm κ : Nat} {tb cell pi : BitVec 64} {off : Nat} {σ : RtState} {a : BuildArgs} {m : MachineData} {s : MachineState}

/-- **`BuildMet` is all that the clause asks**: with it the clause gives the run to 2656. -/
theorem BuildMet.run (h : BuildMet rt Sw Sbuild k tb cell off σ a m) (hc : ∀ S, P05BuildProgressFixed rt S Sw Sbuild tb cell off) :
    ∃ T p wp, ∃ sc : ProverAsm.Statement.Commit.X64.Scratches, Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' lines, ProverAsm.Statement.Commit.X64.DispatchRt rt σ σ' p wp cell T sc a.taken lines m st.data ∧
      PoolPlacement σ' T p wp cell { sc with lines := lines } st.data.dmem ∧ WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) ∨ AtStop st) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨hb, hk, ⟨S, Sj, Sl, Sb, Sp, Sf, SdFill, Ss, Si, S2, Sm, c1, c2, ⟨c3, c4, c5⟩, c6, ⟨c7, c8, c9, c10, c11⟩, ⟨c12, c13, c14⟩, ⟨c15, c16, c17⟩, ⟨c18, c19, c20, c21⟩, c22, c23, c24, c25, c26⟩, T, p, wp, sc, h1, h2, h3, h4, h5⟩ := h
  exact ⟨T, p, wp, sc, hc S hb c1 k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hk c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 σ T p wp sc a h1 h2 m ⟨h3, h4, h5⟩⟩

/-- **`NoPoolMet` is all that the clause asks**, with the condition on the setups' ends: with it the clause gives the run to 2656 and to the calls of the fills. -/
theorem NoPoolMet.run {Et Ep : MachineState → Prop} {Si : Nat} (h : NoPoolMet rt Sbuild Si k tb off σ a m) (hc : P05BuildNoPool rt tb off) (hN : ProverX64V3Clmul.DispKit.SetupsEnd Et Ep rt tb off) :
    Eventually (step1 Host.exe) (ProverAsm.Contract.Prove.Handoff.PoolCutOf Ep rt k tb off m) ⟨m, Host.addrOf (k + 118)⟩ ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧ ∀ t < 6,
      let rt' := ProverX64V3Clmul.Runtime.holeRt rt m.dmem
      let Stp := ProverAsm.Contract.Prove.EntryImage.ColdEndStopOf Ep rt' Si tb off ⟨m, Host.addrOf (k + 118)⟩
      Eventually (step1 Host.exe) (fun s ↦ (ProverAsm.Layout.X64.Build.S4.ColdCall Stp rt' (Sbuild - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t n s ∨
        ProverAsm.Layout.X64.Build.S4.WarmCall Stp rt' (Sbuild - 8) (tb + addrOf workerIdDtpoffLabel) tb off (k + 2113) a t s) ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨K, ⟨Sr, Sd, S2, Sm, B⟩, hSi, ⟨x, pi, κ, img, steps, hold, F⟩, hp, R, hu, n, h2, ht⟩ := h
  have h := hc Et Ep hN k Sbuild Sr Sd S2 Sm Si K B hSi σ x pi κ img steps hold a m F hp R hu n h2 ht
  exact ⟨h.1, n, h2, ht, h.2⟩

/-- **`FillMet` is all that the clause asks**: with it the clause gives the return of the fill, or a stop. -/
theorem FillMet.run (h : FillMet rt Sw Sf cell tb off t s) (hc : ∀ S Sd, P05TableFillReturnFixed rt S Sw Sf Sd cell tb off) :
    Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧ WordAt e.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
      ∃ σ' T p wp sc, PoolPlacement σ' T p wp cell sc e.data.dmem) ∨ AtStop e) s := by
  obtain ⟨hb, ⟨S, Sd, c1, c2, c3, c4, c5, c6⟩, c7, v, hv, hpc, σ, T, p, wp, sc, x, h1, h2, h3, h4⟩ := h
  obtain ⟨d, pc⟩ := s
  obtain rfl : pc = _ := hpc
  exact (hc S Sd hb c1 c2 c3 c4 c5 c6 c7 v _ hv σ T p wp sc x h1 h2 d ⟨h3, h4⟩).mono fun _ h ↦ h.imp_left fun ⟨a1, a2, σ', lines, _, a4, a5, _⟩ ↦ ⟨a1, a2, a5, σ', T, p, wp, _, a4⟩

open ProverAsm.Contract.Prove.Handoff in
/-- **The build's start in a call of the prover meets one of the two clauses on the build**: the one for a pool or one thread, or the one for no pool. -/
theorem buildMet_of_start {x : Input} {img : LeanVM.Semantics.MemoryImage κ} {steps : Array LeanVM.Prover.Step} {hold : List (BitVec 64 × Nat)} (h : ListPlaced) (hk : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hrc : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hSw : rt.budget + 51888 ≤ Sw) (hSb : rt.budget + 124488 ≤ S)
    (H : ProgressStart rt S k σ tb off x pi img steps hold a m s) (K : ProverAsm.Contract.Prove.PlacedCode.RunCode k) :
    BuildMet rt Sw S k tb (tb + addrOf workerIdDtpoffLabel) off σ (ProverAsm.Contract.Prove.EntryImage.onFoot a m) m ∨ NoPoolMet rt S (rt.budget + 8) k tb off σ a m := by
  rcases H.progress with ⟨T, p, wp, sc, h1, h2, h3, h4, -⟩ | ⟨h1, h2, -⟩
  · exact .inl ⟨code_at_prover h, hk, premises_at_prover h hrc hdk hSw hSb, T, p, wp, sc, h1, h2, h3, ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩, (tausFit_at_prover H.entry : TausFit a.layout)⟩
  · exact .inr ⟨K, ⟨_, _, _, _, ProverAsm.Contract.Prove.EntryImage.ColdLibs.of_contracts hrc hdk hSb hSw⟩, Nat.le_add_right _ _, ⟨_, _, _, _, _, _, H.entry⟩, H.powers, H.rest, h1, h2⟩

/-- **A call of a fill with a pool in the build of the prover meets the clause on the fills.** -/
theorem fillMet_of_call {Stp : MachineState → Prop} {ret : Nat} (h : ListPlaced) (hrc : RuntimeContracts rt rt.budget Sw tb cell off) (hm : MemSpecs rt.budget) (hSw : rt.budget + 51888 ≤ Sw) (hSf : rt.budget + 124480 ≤ Sf)
    (W : ProverAsm.Layout.X64.Build.S4.WarmCall Stp rt Sf cell tb off ret a t s) : FillMet rt Sw Sf cell tb off t s := by
  have e2 : drainFrame = 128 := rfl
  obtain ⟨v, h1, h2, -, σ, T, p, wp, sc, x, h4, h5, -, h7, h8, -⟩ := W
  refine ⟨fun c hc ↦ code_at_prover h c ?_, ⟨rt.budget, rt.budget + 51888, hrc, by omega, hSw, by omega, by omega, by omega, by omega⟩, hm, v, h1, h2, σ, T, p, wp, sc, x, h4, h5, h7, ⟨h8.scratch, h8.starts, h8.tables, h8.buffers⟩⟩
  simp only [List.mem_append] at hc ⊢
  rcases hc with (hc | hc) | hc
  · exact .inl (.inl (.inl (.inl hc)))
  · exact .inl (.inl (.inr hc))
  · exact .inl (.inr hc)

/-- The contracts of the library for the runtime that owns the hole. -/
private theorem contracts_owned (d : DataMem) (h : RuntimeContracts rt S Sw tb cell off) : RuntimeContracts (ProverX64V3Clmul.Runtime.holeRt rt d) S Sw tb cell off :=
  ⟨ProverX64V3Clmul.Runtime.contracts_holeRt h.1, fun S' a b ↦ ProverX64V3Clmul.Runtime.drainSpec_hole (h.2.1 S' a b), fun S' ↦ ProverX64V3Clmul.Runtime.once_call_hole (h.2.2 S')⟩

/-- **The six calls of the fills in the build from the state `m` at 118**, each at a state where the clause on the fills applies. With a pool at 118, or with one thread: each run comes to such a call, or to a failed
allocation. With no pool and two threads or more: it comes to a call with no pool (`ColdCall`), or to such a call with the pool that the build has set up, or to a stop. -/
@[expose] def FillsMet (rt : Runtime) (Sw S Si k : Nat) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  (∀ t < 6, Eventually (step1 Host.exe) (fun s ↦ FillMet rt Sw (S - 8) cell tb off t s ∨ ProverAsm.Runtime.FailStop s) ⟨m, Host.addrOf (k + 118)⟩) ∨
  (PoolUninit m.dmem ∧ ∃ n, 2 ≤ n ∧ TopologyAt n m.dmem ∧ ∀ t < 6,
    let rt' := ProverX64V3Clmul.Runtime.holeRt rt m.dmem
    let Stp := ProverAsm.Contract.Prove.EntryImage.ColdEndStop rt' Si tb off ⟨m, Host.addrOf (k + 118)⟩
    Eventually (step1 Host.exe) (fun s ↦ (ProverAsm.Layout.X64.Build.S4.ColdCall Stp rt' (S - 8) Si cell tb off (k + 2113) a t n s ∨ FillMet rt' Sw (S - 8) cell tb off t s) ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩)

open ProverAsm.Contract.Prove.Handoff in
/-- **The calls of the fills in a build of the prover meet the clause on the fills**, where there is a pool. -/
theorem fillsMet_of_start {Si : Nat} (h : ListPlaced) (hrc : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (hdk : DfKept) (hSw : rt.budget + 51888 ≤ Sw) (hSb : rt.budget + 124488 ≤ S)
    (H : FillCallsRun rt S Si k tb off a m) : FillsMet rt Sw S Si k tb off a m := by
  have hm := (ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hrc.1 hdk).mem
  rcases H with H | ⟨h1, n, h2, h3, H⟩
  · exact .inl fun t ht ↦ (H t ht).mono fun _ ↦ Or.imp_left (fillMet_of_call h hrc hm hSw (by omega))
  · exact .inr ⟨h1, n, h2, h3, fun t ht ↦ (H t ht).mono fun _ ↦ Or.imp_left (Or.imp_right (fillMet_of_call h (contracts_owned _ hrc) hm hSw (show rt.budget + 124480 ≤ S - 8 by omega)))⟩

end

end Frozen.P05

#guard_axioms Frozen.P05.code_at_prover
#guard_axioms Frozen.P05.premises_at_prover
#guard_axioms Frozen.P05.tausFit_at_prover
#guard_axioms Frozen.P05.NoPoolMet.run
#guard_axioms Frozen.P05.buildMet_of_start
#guard_axioms Frozen.P05.fillsMet_of_start
