module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverX64V3Clmul.Execute.ExecOnce.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.CtxDef
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.WalkMem.KitDef
import ProverAsm.Heavy

/-!
# The stacks of Prove and of its workers, from the library's budget (x86-64)

`prove_published` takes seven bounds on five stacks: the library's budget `B`, Prove's stack `T` below its frame, a worker's `Sw`, and two that only the proof has, `S` for the
callees of `segments::run` and `Sc` for a claim. `prove_stacks_iff`: `S` and `Sc` exist exactly when

- `T` is at least `B + 128448` (the build of the witness) and at least `2 * B + 9936` (the layout),
- `Sw` is at least `B + 51888` (a job that fills the table of `KECCAK`).

So no constant can be less. The layout's bound is the greater one from `B = 118512` on. `proveLibrary_of_stacks` gives `ProveLibrary`
with the three bounds that are not in it, at `S = B + 5896`, the least one.

`claim_stacks_iff`: the same for the three bounds of `once_closed_in` and `seed_closed`, where `S` is the caller's and `Sc` is the only free stack.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage (ProveLibrary ProveLibraryDf)

public section

/-- **A claim's stack `Sc`** exists for the caller's `S` and a worker's `Sw` exactly when they have these bounds in the budget `B`. -/
theorem claim_stacks_iff {B S Sw : Nat} :
    (∃ Sc, B + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧ Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) ↔ B + 5896 ≤ S ∧ B + 8224 ≤ Sw := by
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : drainFrame = 128 := rfl
  exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨B + 6128, by omega⟩⟩

/-- **The stacks `S` and `Sc` of `prove_published`** exist for Prove's stack `T` and a worker's `Sw` exactly when these have the two bounds in the budget `B`. The first four
bounds are `ProveLibrary`'s, the last three `prove_published`'s own. -/
theorem prove_stacks_iff {B T Sw : Nat} :
    (∃ S Sc, B + 128448 ≤ T ∧ 2 * B + 9936 ≤ T ∧ S + segRunFrame + frameSize + 1696 ≤ T ∧ B + 51888 ≤ Sw ∧
      B + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧ Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame) ↔
      max (B + 128448) (2 * B + 9936) ≤ T ∧ B + 51888 ≤ Sw := by
  have e1 : segRunFrame = 5136 := rfl
  have e2 : frameSize = 2896 := rfl
  constructor
  · rintro ⟨_, _, h1, h2, -, h4, -⟩
    exact ⟨Nat.max_le.2 ⟨h1, h2⟩, h4⟩
  · rintro ⟨hT, hW⟩
    obtain ⟨h1, h2⟩ := Nat.max_le.1 hT
    obtain ⟨Sc, h⟩ := claim_stacks_iff.2 (⟨Nat.le_refl (B + 5896), by omega⟩ : _ ∧ B + 8224 ≤ Sw)
    exact ⟨B + 5896, Sc, h1, h2, by omega, hW, h⟩

/-- **Prove's library from the runtime's contracts and the two bounds**, at the least stack `S`, with a stack `Sc` and the other three bounds that `prove_published` takes. -/
theorem proveLibrary_of_stacks [Host] {rt : Runtime} {T Sw off : Nat} {tb cell : BitVec 64} (hRC : RuntimeContracts rt rt.budget Sw tb cell off) (hdk : DfKept)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hW : rt.budget + 51888 ≤ Sw) :
    ∃ Sc, ProveLibrary rt T Sw (rt.budget + 5896 + segRunFrame + frameSize) tb cell off ∧ rt.budget + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧
      Sc + SegRun.workerFrame + drainFrame + 232 ≤ rt.budget + 5896 + WalkMem.walkFrame := by
  obtain ⟨h1, h2⟩ := Nat.max_le.1 hT
  obtain ⟨Sc, h⟩ := claim_stacks_iff.2 (⟨Nat.le_refl (rt.budget + 5896), by omega⟩ : _ ∧ rt.budget + 8224 ≤ Sw)
  have e1 : segRunFrame = 5136 := rfl
  have e2 : frameSize = 2896 := rfl
  exact ⟨Sc, ⟨hRC, hdk, h1, h2, by omega, hW⟩, h⟩

/-- `proveLibrary_of_stacks` with `LibDf` in the place of `DfKept`. -/
theorem proveLibraryDf_of_stacks [Host] {rt : Runtime} {T Sw off : Nat} {tb cell : BitVec 64} (hRC : RuntimeContracts rt rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off)
    (hT : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T) (hW : rt.budget + 51888 ≤ Sw) :
    ∃ Sc, ProveLibraryDf rt T Sw (rt.budget + 5896 + segRunFrame + frameSize) tb cell off ∧ rt.budget + 6128 ≤ Sc ∧ Sc + SegRun.workerFrame ≤ Sw ∧
      Sc + SegRun.workerFrame + drainFrame + 232 ≤ rt.budget + 5896 + WalkMem.walkFrame := by
  obtain ⟨h1, h2⟩ := Nat.max_le.1 hT
  obtain ⟨Sc, h⟩ := claim_stacks_iff.2 (⟨Nat.le_refl (rt.budget + 5896), by omega⟩ : _ ∧ rt.budget + 8224 ≤ Sw)
  have e1 : segRunFrame = 5136 := rfl
  have e2 : frameSize = 2896 := rfl
  exact ⟨Sc, ⟨hRC, hdk, h1, h2, by omega, hW⟩, h⟩

end

#guard_axioms claim_stacks_iff
#guard_axioms prove_stacks_iff
#guard_axioms proveLibrary_of_stacks

end ProverX64V3Clmul.Execute.ExecOnce
