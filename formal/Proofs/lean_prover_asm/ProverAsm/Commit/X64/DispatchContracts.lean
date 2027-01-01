module

public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverAsm.Commit.X64.TrustedFields
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Ntt.Transform.WholeParts
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Heavy

/-!
# The commitment's fields with the runtime's contracts of the end statements

Four fields publish jobs: `rows`, `commit` and `ood` of the trusted `Commit.X64.Theorems`, and `transform`, which only
`TheoremsSw` has (`TransformSpecOnceTo` at `AllocAbort`: its precondition is the proof side's). A claim of such
a job calls the C library, so it needs more stack than the library's `S0`. `Contracts rt S0` has `drain`'s contract for
claims of `S0` bytes only. `RuntimeContracts rt S0 Sw` has it for each stack from `S0` to the workers' `Sw`, and
`RuntimeOk S0 Sw`, a premise of the end statements, gives it.

- `TheoremsSw`: the record with `RuntimeContracts` in these four fields, and with the workers' stack `workers` in its
  frames. It is the text that `Theorems` is to have. This module changes nothing that is trusted.
- `TheoremsSw.of_old`: the old record gives the new one.
- `TheoremsSw.of_runtime`: what a caller gets from it at the entry of an end statement (`RuntimeOk`).
- `claim_drains`: `drain`'s contract at the stack of each claim of `transform`, `replicate` and `mle_eval_par`.
- `dispatch_room`: the caller's stack has the claims' stack below each dispatch.
- `commitFrames`, `commitFrames_fit`: the frames' numbers, from the two stacks of the end statement.
- `ood_new`: the field `ood` holds at them.

`transform` and `commit` hold with more clauses in their preconditions (`Keep/CommitField.lean`). `rows` has no proof,
and no stack of its claims is known.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64
open ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (commitCode sinkStack jobStack transformStack commitStack commit_fits stack_eqs)
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget)
open ProverX64V3Clmul.Ntt.Replicate (replStack)

@[expose] public section

/-- The frames with the workers' stack for a claim. -/
structure FramesSw extends Frames where
  /-- The stack that a worker gives a claim. -/
  workers : Nat

/-- **The record with `RuntimeContracts` in the fields that dispatch.** `twiddle`, `standard` and `runLayers` are as in
`Theorems`. `transform`'s contract, which `Theorems` does not have, is `TransformSpecOnceTo` with the stops `AllocAbort`
for it and for the sink, the claims' stacks in the hole (`InHole`). -/
structure TheoremsSw (placed : ∀ [Host], Prop) (F : FramesSw) (commitAt oodAt : ∀ [Host], Int64 × Int64)
    (commitLoc : CommitLoc) (oodLoc : OodLoc) : Prop where
  twiddle : ∀ [Host], placed → TwiddleSpec
  standard : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → StandardSpec rt F.standard
  runLayers : ∀ [Host] rt tb cell, placed → Contracts rt F.rt tb cell F.scratchOff → RunLayersSpec rt F.runLayers
  transform : ∀ [Host] rt tb cell, placed → RuntimeContracts rt F.rt F.workers tb cell F.scratchOff →
    ProverX64V3Clmul.Ntt.Transform.TransformSpecOnceTo ProverX64V3Clmul.Runtime.AllocAbort
      ProverX64V3Clmul.Runtime.AllocAbort InHole rt F.transform F.sink cell tb F.scratchOff
  rows : ∀ [Host] rt tb cell, placed → RuntimeContracts rt F.rt F.workers tb cell F.scratchOff →
    RowsSpec rt F.rows cell tb F.scratchOff
  commit : ∀ [Host] rt tb cell, placed → RuntimeContracts rt F.rt F.workers tb cell F.scratchOff →
    CommitSpec rt F.commit cell tb F.scratchOff commitAt.1 commitAt.2 commitLoc
  ood : ∀ [Host] rt tb cell, placed → RuntimeContracts rt F.rt F.workers tb cell F.scratchOff →
    OodSpec rt F.ood cell tb F.scratchOff oodAt.1 oodAt.2 oodLoc

/-- **The commitment's frames** for the library's stack `S0` and the workers' `Sw`. `runLayers` and `rows` are the
caller's: `run_layers` needs `S0 + 1824`, and `rows` has no proof. -/
def commitFrames (S0 Sw layers rows off : Nat) : FramesSw where
  rt := S0
  standard := 6648 + max S0 invStack
  runLayers := layers
  transform := transformStack S0
  sink := sinkStack S0
  rows := rows
  commit := commitStack S0
  ood := max (closedStack S0) (duplexStack + frameSize) + 8
  scratchOff := off
  workers := Sw

end

public section

section
variable {placed : ∀ [Host], Prop} {F : FramesSw} {commitAt oodAt : ∀ [Host], Int64 × Int64} {commitLoc : CommitLoc}
  {oodLoc : OodLoc}

/-- **The old record and `transform`'s contract give the new one**: `RuntimeContracts` has `Contracts` as its first
part. -/
theorem TheoremsSw.of_old (h : Theorems placed F.toFrames commitAt oodAt commitLoc oodLoc)
    (ht : ∀ [Host] rt tb cell, placed → RuntimeContracts rt F.rt F.workers tb cell F.scratchOff →
      ProverX64V3Clmul.Ntt.Transform.TransformSpecOnceTo ProverX64V3Clmul.Runtime.AllocAbort
        ProverX64V3Clmul.Runtime.AllocAbort InHole rt F.transform F.sink cell tb F.scratchOff) :
    TheoremsSw placed F commitAt oodAt commitLoc oodLoc where
  twiddle := h.twiddle
  standard := h.standard
  runLayers := h.runLayers
  transform := ht
  rows rt tb cell hp hc := h.rows rt tb cell hp hc.1
  commit rt tb cell hp hc := h.commit rt tb cell hp hc.1
  ood rt tb cell hp hc := h.ood rt tb cell hp hc.1

/-- **What a caller gets at the entry of an end statement**, from `RuntimeOk` at the record's two stacks: the runtime
with
its precondition, and, if its `SCRATCH` is at the record's offset, the contracts of the four fields. `RuntimeOk` does
not say that the offset is the record's. -/
theorem TheoremsSw.of_runtime [Host] (h : TheoremsSw placed F commitAt oodAt commitLoc oodLoc) (hp : placed)
    {m : MachineData} {own : BitVec 64 → Prop} (hR : ProverAsm.Statement.RuntimeOk F.rt F.workers m own) :
    ∃ (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat), RtPre rt F.rt σ m ∧ own = σ.own ∧
      (off = F.scratchOff → ProverX64V3Clmul.Ntt.Transform.TransformSpecOnceTo ProverX64V3Clmul.Runtime.AllocAbort
          ProverX64V3Clmul.Runtime.AllocAbort InHole rt F.transform F.sink cell tb off ∧ RowsSpec rt F.rows cell tb off ∧
        CommitSpec rt F.commit cell tb off commitAt.1 commitAt.2 commitLoc ∧
          OodSpec rt F.ood cell tb off oodAt.1 oodAt.2 oodLoc) := by
  obtain ⟨rt, σ, tb, cell, off, hc, hpre, hown⟩ := hR
  refine ⟨rt, σ, tb, cell, off, hpre, hown, fun e => ?_⟩
  subst e
  exact ⟨h.transform rt tb cell hp hc, h.rows rt tb cell hp hc, h.commit rt tb cell hp hc, h.ood rt tb cell hp hc⟩

end

/-- **Each claim needs more than the C library's functions**, and no more than the deepest job (`jobStack`): the claims
of `mle_eval_par`, of `replicate`, and of `transform` with the sink. -/
theorem claim_stacks (S0 : Nat) : (S0 < claimStack S0 ∧ claimStack S0 ≤ jobStack S0) ∧
    (S0 < replStack S0 ∧ replStack S0 ≤ jobStack S0) ∧ S0 < jobStack S0 ∧ S0 + 2384 ≤ jobStack S0 := by
  have h1 : claimStack S0 = max S0 24 + 152 := rfl
  have h2 : replStack S0 = 64 + S0 := rfl
  obtain ⟨-, h3, -⟩ := stack_eqs S0
  omega

/-- **`drain`'s contract at the stack of each claim**, for workers with a stack that holds the deepest job. -/
theorem claim_drains [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S0 Sw tb cell off) (hw : jobStack S0 ≤ Sw) :
    DrainSpec rt (claimStack S0) cell off ∧ DrainSpec rt (replStack S0) cell off ∧
      DrainSpec rt (jobStack S0) cell off := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, -⟩ := claim_stacks S0
  exact ⟨h.2.1 _ (Nat.le_of_lt h1) (Nat.le_trans h2 hw), h.2.1 _ (Nat.le_of_lt h3) (Nat.le_trans h4 hw),
    h.2.1 _ (Nat.le_of_lt h5) hw⟩

/-- **The caller's stack below each dispatch**: `drain` runs the claims on the caller's stack too. From the outside in:

- `prove_execution` has `commitStack S0` bytes. `transform` and its return address fit in them, and so does
`ood_sample`;
- `transform` (624 bytes) has `drain` (`drainFrame`) and the deepest job below it, and `replicate` (176) with its job;
- the sink's stack is below the deep pass's closure (160) and below `hand_over`'s (32). -/
theorem dispatch_room (S0 : Nat) :
    transformStack S0 + 8 ≤ commitStack S0 ∧
      max (closedStack S0) (duplexStack + frameSize) + 8 ≤ commitStack S0 ∧
      jobStack S0 + drainFrame + 624 ≤ transformStack S0 ∧
      replStack S0 + drainFrame + 176 + 624 ≤ transformStack S0 ∧
      sinkStack S0 + 160 ≤ jobStack S0 ∧ sinkStack S0 + 32 ≤ jobStack S0 := by
  obtain ⟨-, hj, ht, he⟩ := commit_fits (Nat.le_refl S0) (Nat.le_refl (jobStack S0)) (Nat.le_refl (commitStack S0))
  exact ⟨he.transform, Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨he.eval, he.sample⟩) 8) he.ood, ht.dispatch,
    ht.replicate, hj.deep, hj.handOver⟩

/-- **The frames' numbers**: `commit` is the deepest of `standard`, `transform`, `commit` and `ood`, and it is
`max 280 S0 + 37944`. The workers need `max 280 S0 + 36552`. So an entry of the prover with `commitStack S0` bytes below
`prove_execution`'s frame has room for the four calls. -/
theorem commitFrames_fit (S0 Sw layers rows off : Nat) :
    let F := commitFrames S0 Sw layers rows off
    F.standard + 8 ≤ F.commit ∧ F.transform + 8 ≤ F.commit ∧ F.ood ≤ F.commit ∧
      F.commit = max 280 S0 + 37944 ∧ jobStack S0 = max 280 S0 + 36552 := by
  obtain ⟨-, -, -, he⟩ := commit_fits (Nat.le_refl S0) (Nat.le_refl (jobStack S0)) (Nat.le_refl (commitStack S0))
  obtain ⟨-, h2, -, h4⟩ := stack_eqs S0
  have hs : max S0 invStack + 6656 ≤ commitStack S0 := he.standard
  refine ⟨(?_ : 6648 + max S0 invStack + 8 ≤ commitStack S0), (dispatch_room S0).1, (dispatch_room S0).2.1, h4, h2⟩
  omega

/-- **The new field `ood` holds** at these frames, `prove_execution` placed at `k`. -/
theorem ood_new [Host] (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {S0 Sw layers rows off : Nat}
    (hw : jobStack S0 ≤ Sw) (rt : Runtime) (tb cell : BitVec 64)
    (hC : let F := commitFrames S0 Sw layers rows off
      RuntimeContracts rt F.rt F.workers tb cell F.scratchOff) :
    OodSpec rt (commitFrames S0 Sw layers rows off).ood cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748))
      proveOodLoc :=
  ood_field hP hp hC (Nat.le_trans (claim_stacks S0).1.2 hw) (Nat.le_refl _)

end

#guard_axioms TheoremsSw.of_old
#guard_axioms TheoremsSw.of_runtime
#guard_axioms claim_drains
#guard_axioms dispatch_room
#guard_axioms commitFrames_fit
#guard_axioms ood_new

end ProverAsm.Commit.X64
