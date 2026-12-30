module

public import ProverGuest.StreamsSize
public import ProverGuest.Input
public import Security.Corollaries
import ProverGuest.PopsCheck
import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.B1.Main.VerifySubGoals
import LeanVM.Guest.Budget.ClosedPE
import LeanVM.Guest.Count.Deployed
import LeanVM.Guest.Budget.MainExact
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.EndExec
import LeanVM.Guest.Child.Agree
import LeanVM.Guest.Budget.Fits
import LeanVM.Guest.ProverGuest
import LeanVM.Guest.Start
import ProverAsm.Heavy

/-!
# The witness streams of a node in scope are within the counts of a C input

**`streamsCount_guest`**: for each node with `NodeRelation` under the deployed IV and within `DeployedLimits`, the guest's witness streams meet `StreamsCount`. The steps:

- a tree of the guest's calls pops the honest pushes, stream by stream, and has at most `2 ^ 25` words (`honest_tree`, from `mainCompletePE_deployed` and `words_le` in `lean_vm`);
- each function of the pinned core program pops itself at most 15 times its frame (`fn_pops`), so the tree pops at most `15 * 2 ^ 25` (`pops_le`);
- so the pushes are below `2 ^ 31` in size (`streamsCount_group`).

**For the guest of this fork, with the tables that `guest-export` writes.** Nothing here holds for another guest without new tables and new checks.
-/

namespace ProverGuest

open LeanVM LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node LeanVM.Protocol LeanVM.Semantics LeanVM.Prover ProverX64V3Clmul.Shim ProverAsm.Statement
open LeanVM.Parameters
open LeanVM.Guest.End (hdrOf bytecode work)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

/-- The words of the budget grow with those of `verify_sub` at the children's shapes. -/
theorem words_mono {Bv Bv' : ℕ → ℕ → ℕ} (u : End.Work) (h : ∀ p ∈ u.childShapes, Bv p.1 p.2 ≤ Bv' p.1 p.2) : (Count.deployedWords Bv).eval u ≤ (Count.deployedWords Bv').eval u := by
  have hs : (u.childShapes.map fun p ↦ Bv p.1 p.2).sum ≤ (u.childShapes.map fun p ↦ Bv' p.1 p.2).sum := sum_map_le h
  simp only [End.Linear.eval, Count.deployedWords]
  omega

/-- **A tree of the guest's calls that pops the honest pushes, with at most `2 ^ 25` words**, for each node in scope. -/
theorem honest_tree {iv : Digest256} {s : NodeStatement} {w : NodeWitness} (hr : NodeRelation bytecode iv s w) (hl : DeployedLimits s w) :
    ∃ (rd : Reader) (t : LeanVM.Guest.Memory.Tree), t.total B2C.fs ≤ 2 ^ 25 ∧ SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w) := by
  have hk := LeanVM.Guest.Child.acceptableChildren End.bytecode_length hr
  have hB := hl.toB hr
  obtain ⟨N, L, hcons, hin, hN, hNb, hrel⟩ := Budget.mainCompletePE_deployed Budget.mainExactHyp iv s w hr (GuestLimits.of_limits hB hr.1) hk (EndExec.budget_of_limits hB hr.1 hk)
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  let hdr := hdrOf (statementDigest iv s)
  let M := B1.Main.imageOf (logMem N) L hdr
  have hlow : B1.LowDef (logMem N) M.read := fun i hi ↦ by rw [MemoryImage.read_gpow h64 M ⟨i, hi⟩]; rfl
  have hL := B1.Main.memL_imageOf h64 hcons (fun q hq ↦ ⟨(hin q hq).1, le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := B1.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  have e0 : (1 : K) = Parameters.addressOfIndex 0 := by simp [Parameters.addressOfIndex]
  have e1 : Parameters.g = Parameters.addressOfIndex 1 := by simp [Parameters.addressOfIndex]
  obtain ⟨t, -, -, -, -, ht, -, -, hs, -⟩ := hrel M.read hlow hL (by rw [e0]; exact hh0) (by rw [e1]; exact hh1)
  refine ⟨M.read, t, ?_, hs⟩
  rw [ht]
  rw [Count.deployedBudget_words] at hNb
  refine Nat.le_trans hNb (Nat.le_trans (words_mono _ fun p hp ↦ ?_) (Budget.words_le hB hr.1))
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
  obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds End.bytecode_length hk hch
  exact (Budget.vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le

public section

/-- **The guest's pushes on a node in scope are below `2 ^ 31` in size.** -/
theorem honestPushes_size {s : NodeStatement} {w : NodeWitness} (hr : NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) s w) (hl : DeployedLimits s w) :
    popsSize (LeanVM.Guest.Prover.honestPushes (bytecodeWords guestProgram) (deployedIv guestProgram) s w) < 2 ^ 31 := by
  obtain ⟨rd, t, ht, hs⟩ := honest_tree hr hl
  rw [LeanVM.Guest.ProverGuest.honestPushes_eq]
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (popsSize_same hs).symm) (Nat.lt_of_le_of_lt (pops_le (P := coreProgram) (rd := rd) (fs := B2C.fs) fn_pops t) ?_)
  omega

/-- **The guest's witness streams on a node in scope are within the counts of a C input.** -/
theorem streamsCount_guest {s : NodeStatement} {w : NodeWitness} {ρ : Nat} (hr : NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) s w) (hl : DeployedLimits s w) :
    StreamsCount (guestInput s w ρ).adv.streams := streamsCount_group (honestPushes_size hr hl)

end

end ProverGuest

#guard_axioms ProverGuest.streamsCount_guest
