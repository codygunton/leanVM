module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public import ProverAsm.Contract.Prove.RunCode
public import ProverAsm.Contract.Prove.Handoff.Defs
import ProverAsm.Contract.Prove.RunLibs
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

The remaining fact is `Entry` at a call of a fill: `p05_tableFillAtBuild` (`ProverAsm/Contract/Prove/BuildCallsAt118.lean`).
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

end Frozen.P05

#guard_axioms Frozen.P05.code_at_prover
#guard_axioms Frozen.P05.premises_at_prover
#guard_axioms Frozen.P05.tausFit_at_prover
