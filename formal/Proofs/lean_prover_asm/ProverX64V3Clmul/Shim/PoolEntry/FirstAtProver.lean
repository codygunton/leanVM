module

public import ProverX64V3Clmul.Shim.PoolEntry.BuildFirst
public import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The premises of P.05's clause on the build, at the prover's stacks (x86-64)

- `run_at_prover`: the pinned prover has all the code that `P05BuildProgressFirst` names;
- **`BuildMetFirst`**: all premises of `P05BuildProgressFirst` at one place of one execution; `BuildMetFirst.goes`: the clause applied there;
- **`buildMetFirst_of`**: they hold for a library of `rt.budget` bytes and a build of `rt.budget + 124488`, from what the state has and the placed code.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 Wave0.Runtime Frozen.P05
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.X64
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Layout.X64.Build (StopFacts)
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Prove (CpuProveExecution.code)

@[expose] public section

/-- The stacks of the build's callees, as numbers of bytes: the names are those of `P05BuildProgressFirst`. -/
structure BuildSizes where
  (S Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm : Nat)

/-- **All premises of `P05BuildProgressFirst`** at the place `i` of the execution `r`. -/
structure BuildMetFirst [Host] (rt : Runtime) (z : BuildSizes) (Sw Sbuild k : Nat) (tb cell : BitVec 64) (off : Nat) (σ : RtState) (T : Nat) (p wp : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (r : Nat → MachineState) (i : Nat) : Prop where
  code : BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: BuildRun)
  runtime : RuntimeContracts rt z.S Sw tb cell off
  library : LibraryAnswers rt rt.budget tb
  room : rt.budget + 128 ≤ z.S
  main : Placed CpuProveExecution.code k
  stub : ∀ n ∈ [1856, 2009, 2656], StubOff (Host.addrOf (k + n))
  budget : BuildFullBudget rt Sbuild z.S z.Sj z.Si z.Ss z.S2 z.Sm
  jobs : z.S ≤ z.Sj ∧ z.Sj ≤ Sw ∧ z.S ≤ z.Si ∧ rt.budget ≤ z.Sm ∧ max rt.budget 40984 + 1400 ≤ z.Sb
  callees : z.Sb + 8 ≤ Sbuild ∧ z.Sl + 8 ≤ Sbuild ∧ z.Sp + 8 ≤ Sbuild ∧ z.Sf + 8 ≤ Sbuild ∧ z.Ss + 8 ≤ Sbuild
  fills : z.S ≤ z.SdFill ∧ z.SdFill ≤ Sw ∧ rt.budget + 4312 ≤ z.SdFill ∧ z.S + 72464 ≤ z.Sf ∧ z.Si + 72464 ≤ z.Sf ∧ 72464 + z.SdFill + drainFrame ≤ z.Sf
  claims : z.S + 2728 ≤ Sw ∧ ClaimStack rt z.SdFill ∧ 13696 ≤ z.Ss ∧ z.S + 512 ≤ z.Sp
  thread : sc.tbs 0 = tb ∧ sc.off = off
  state : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m
  placement : PoolPlacement σ T p wp cell sc m.dmem
  heights : TausFit a.layout
  trace : Trace r
  base : (r 0).data.fsBase = Host.tp
  at_ : r i = ⟨m, Host.addrOf (k + 118)⟩

end

public section

variable [Host] {rt : Runtime} {z : BuildSizes} {Sw Sbuild k : Nat} {tb cell : BitVec 64} {off : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData} {r : Nat → MachineState} {i : Nat}

/-- **The clause applied there.** -/
theorem BuildMetFirst.goes (h : BuildMetFirst rt z Sw Sbuild k tb cell off σ T p wp sc a m r i) :
    OutCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (InDispatch rt z.S Sw cell off r) (fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ StopFacts a)) (fun _ ↦ True) (fun _ _ ↦ True)
      (fun _ st ↦ BuildKept rt σ T p wp cell tb sc a m st.data) i :=
  p05_buildProgress_first h.code h.runtime h.library h.room k z.Sj z.Sl z.Sb z.Sp z.Sf z.SdFill z.Ss z.Si z.S2 z.Sm h.main h.stub h.budget h.jobs.1 h.jobs.2.1 h.jobs.2.2.1 h.jobs.2.2.2.1 h.jobs.2.2.2.2 h.callees.1 h.callees.2.1 h.callees.2.2.1 h.callees.2.2.2.1 h.callees.2.2.2.2
    h.fills.1 h.fills.2.1 h.fills.2.2.1 h.fills.2.2.2.1 h.fills.2.2.2.2.1 h.fills.2.2.2.2.2 h.claims.1 h.claims.2.1 h.claims.2.2.1 h.claims.2.2.2 σ T p wp sc a h.thread.1 h.thread.2 m h.state h.placement h.heights r h.trace h.base i h.at_

/-- The function at place `b` of the directory at place `a` is placed. -/
private theorem placed_in (h : ListPlaced) {a b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- **The pinned prover has all the code that the clause names.** -/
theorem run_at_prover (h : ListPlaced) : BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: BuildRun) := fun c hc ↦ by
  rcases List.mem_cons.1 hc with rfl | hc
  · exact placed_in h (dir := poolFns) (a := 8) (b := 10) (l := ProverX64V3Clmul.Pool.ParallelDrain.entryLabel) rfl rfl
  rcases List.mem_append.1 hc with hc | hc
  · refine code_at_prover h c ?_
    simp only [List.mem_append] at hc ⊢
    exact hc.imp_left fun hc ↦ hc.imp_left fun hc ↦ hc.imp_left .inr
  · simp only [BuildCallees, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact placed_in h (dir := runtimeFns) (a := 10) (b := 13) (l := ProverX64V3Clmul.Runtime.FinishGrowCore.entryLabel) rfl rfl
    · exact placed_in h (dir := keccakGkrFns) (a := 6) (b := 54) (l := ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.entryLabel) rfl rfl
    · exact placed_in h (dir := keccakGkrFns) (a := 6) (b := 1) (l := ProverX64V3Clmul.KeccakGkr.Closure0Closure1.entryLabel) rfl rfl
    · exact placed_in h (dir := isaFns) (a := 4) (b := 42) (l := ProverX64V3Clmul.Isa.RustcRustAlloc.entryLabel) rfl rfl
    · exact placed_in h (dir := witnessFns) (a := 15) (b := 39) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns5.entryLabel) rfl rfl
    · exact placed_in h (dir := witnessFns) (a := 15) (b := 35) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns.entryLabel) rfl rfl
    · exact placed_in h (dir := witnessFns) (a := 15) (b := 36) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns2.entryLabel) rfl rfl
    · exact placed_in h (dir := witnessFns) (a := 15) (b := 37) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns3.entryLabel) rfl rfl
    · exact placed_in h (dir := witnessFns) (a := 15) (b := 38) (l := ProverX64V3Clmul.Witness.TableNCommittedColumns4.entryLabel) rfl rfl

/-- **The premises at the prover's stacks**, from the code, the contracts and the state. -/
theorem buildMetFirst_of (h : ListPlaced) (hm : Placed CpuProveExecution.code k) (C : RuntimeContracts rt rt.budget Sw tb cell off) (L : LibraryAnswers rt rt.budget tb) (hs : ∀ n ∈ [1856, 2009, 2656], StubOff (Host.addrOf (k + n)))
    (hSw : rt.budget + 51888 ≤ Sw) (hSb : rt.budget + 124488 ≤ Sbuild) (ht : sc.tbs 0 = tb) (ho : sc.off = off) (hst : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) (hP : PoolPlacement σ T p wp cell sc m.dmem) (hτ : TausFit a.layout)
    (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (hi : r i = ⟨m, Host.addrOf (k + 118)⟩) :
    BuildMetFirst rt ⟨rt.budget + 128, rt.budget + 51888, 0, rt.budget + 42384, rt.budget + 640, rt.budget + 124480, rt.budget + 51888, 13696, rt.budget + 128, rt.budget + 40984, rt.budget⟩ Sw Sbuild k tb cell off σ T p wp sc a m r i := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  refine ⟨run_at_prover h, ⟨C.contracts (Nat.le_add_right _ _) (by dsimp only; omega), fun S' a b ↦ C.2.1 S' (Nat.le_trans (Nat.le_add_right _ _) a) b, C.2.2⟩, L, Nat.le_refl _, hm, hs, ?_, ?_, ?_, ?_, ?_, ⟨ht, ho⟩, hst, hP, hτ, hr, hb, hi⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (dsimp only; omega)
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.BuildMetFirst.goes
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.buildMetFirst_of
