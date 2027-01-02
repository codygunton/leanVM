module

public import ProverAsm.Runtime.X64.Spawn.MinStackAbsentCounter
import ProverAsm.Heavy

/-!
# C12.05 `claimedStackBudgetAt` is the caller's obligation, not a theorem

The text takes the budget `S`, the worker's usable stack `Sw`, the frame sizes and the placement as free parameters,
and no premise relates them to the dispatch `D`. It is false for `S = 0`: `d0` is a dispatch of two threads and a job
entered at `0`, so each hypothesis of the text holds of it and the conclusion's `0 < S` fails.
-/

namespace Deployment.Runtime.Target

open NativeRustcX64 ProverAsm.Runtime

/-- A budget for a worker's job whose sizes and place are free parameters. -/
def ClaimedStackBudgetAt [Host] (S Sw nominal guard tls desc align startFrame workerFrame
    trampFrame : Nat) (base : BitVec 64) (usable : Nat) (D : Disp) (w : Nat)
    (jobEntry : MachineState) : Prop :=
  0 < w → w < D.T → jobEntry.pc = D.job.entry →
  0 < S ∧ D.rt.budget ≤ S ∧ S ≤ Sw ∧
  (WordAt D.m.dmem (addrOf spawnMinLabel) 8 (2 ^ 21 + 1)) ∧
  usable + guard + tls + desc + align ≤ nominal ∧
  Sw + startFrame + workerFrame + drainFrame + trampFrame + 8 ≤ usable ∧
  NoWrap base usable ∧ StackOk jobEntry.data Sw ∧
  (rspOf jobEntry.data).toNat % 16 = 8 ∧ jobEntry.data.df = false ∧
  (∀ q, scratchRet jobEntry.data Sw q → InRange base usable q ∧ D.σ.own q ∧
    ∀ b ∈ D.σ.live, ¬ InRange b.1 b.2 q) ∧
  (∀ v < D.T, v ≠ w → ∀ q, scratchRet jobEntry.data Sw q → ¬ D.Stk v q)

/-- A runtime with an empty invariant. -/
def rt0 : Runtime where
  budget := 0
  current := 0
  pre := fun _ ↦ True
  Inv := fun _ _ ↦ False
  inv_frame := fun _ _ _ h _ ↦ h
  inv_rec := fun _ _ h ↦ h.elim
  inv_tls := fun _ _ _ h ↦ h.elim

/-- A dispatch of two threads. -/
def d0 : Disp where
  rt := rt0
  S := 0
  T := 2
  tbs := fun _ ↦ 0
  off := 0
  job := { data := 0, vtable := 0, tasks := 0, entry := 0 }
  cell := 0
  σ := { own := fun _ ↦ False, live := [], tls := fun _ ↦ 0, thr := fun _ ↦ 0, arg := fun _ ↦ 0 }
  lines := fun _ ↦ (0, 0)
  first := 0
  m := {fsBase := 0}
  stk := fun _ ↦ 0
  mem := ∅
  idAt := fun _ ↦ 0
  idsOk := True
  slot := fun _ ↦ False
  priv := fun _ ↦ False
  stop := fun _ ↦ False

/-- No theorem proves `ClaimedStackBudgetAt` for every parameter. -/
theorem claimedStackBudgetAt_not_provable : ¬ ∀ (h : Host) (S Sw nominal guard tls desc align startFrame workerFrame trampFrame : Nat)
    (base : BitVec 64) (usable : Nat) (D : Disp) (w : Nat) (jobEntry : MachineState),
    @ClaimedStackBudgetAt h S Sw nominal guard tls desc align startFrame workerFrame trampFrame base usable D w jobEntry := by
  intro H
  exact absurd (H emptyHost 0 0 0 0 0 0 0 0 0 0 0 0 d0 1 ⟨{ fsBase := 0 }, 0⟩ (by decide) (by decide) rfl).1 (by decide)

#guard_axioms claimedStackBudgetAt_not_provable

end Deployment.Runtime.Target
