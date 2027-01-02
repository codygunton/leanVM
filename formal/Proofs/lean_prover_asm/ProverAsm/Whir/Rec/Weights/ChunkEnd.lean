module

public import ProverAsm.Whir.Open.Calls.DispChunks
public import ProverAsm.Whir.Rec.Commit.SumAll
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# A chunk job of the recursive prover: from its end to the next cut (x86-64)

`chunks_end`: when `IN_TASK` is `0` again after the job, the blocks but the job's buffer, the `ProverState` and the frame but for the ranges given are as at the cut before the site, and the buffer holds the job's elements.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Whir.Open (FrLow itAt Lead ChunkLeft)
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m1 x e e' : MachineData} {own own2 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {J : ChunkJob} {F' : Nat} {Lf Lc : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The job is done and `IN_TASK` is clear.** `own2`: the blocks that are followed; the job writes none of them. -/
theorem chunks_end (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hS : recFrame + 8 ≤ S) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1)
    (hF : F' ≤ S) (hL : Lead m0 F' tb m1 x) (hf : FrSame m0 recFrame frN Lf m1.dmem x.dmem) (D : ChunkLeft rt S σ T pool wp tb cell sc taken a.ps m0 own recFrame 8 Lc J x e) (hout : ∀ q, J.Out q → InRegions own q)
    (h2 : ∀ b ∈ own2, b ∈ own) (hoff : ∀ b ∈ own2, ∀ q, InRange b.1 b.2 q → ¬ J.Out q)
    (r1 : rspOf e' = rspOf e) (r2 : e'.df = e.df) (r3 : Kept e.dmem e'.dmem) (r4 : ∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) (r5 : e'.dmem.get? (itAt tb) = some 0) :
    (∃ σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 m1.dmem own2 recFrame σ2 l2 own (Lf ++ Lc) e') ∧ ∀ j < J.n, ∀ i < J.sz, e'.dmem.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new x.dmem j i) := by
  obtain ⟨σ2, l2, hk⟩ := D.kept
  have hk := hk e' r1 (r2.trans D.df) r3 r4 r5
  have hr1 := H.rsp
  have hrf : recFrame = 7816 := rfl
  -- No byte of the frame, of the arguments or of the `ProverState` is `IN_TASK`.
  have hne : ∀ i < frN, slot m0 recFrame i ≠ itAt tb := fun i hi ↦ (slot_cases H hAr (F := recFrame) (by omega) hi).2.1
  have hnt : ∀ {q}, InRange a.ps proverStateBytes q → q ≠ itAt tb := fun hq he ↦ by
    rw [he] at hq
    exact H.task_blocks ⟨_, List.mem_cons_self, hq⟩
  have f3 : FrSame m0 recFrame frN [] e.dmem e'.dmem := fun i hi _ ↦ r4 _ (hne i hi)
  have fr : FrSame m0 recFrame frN (Lf ++ Lc) m1.dmem e'.dmem := by
    have := (hf.trans D.frame).trans f3
    rwa [List.append_nil] at this
  have same : ∀ q, InRegions own q → ¬ J.Out q → e'.dmem.get? q = m1.dmem.get? q := fun q hq hw ↦
    ((r4 q fun he ↦ own_off H h hF hq (.inr he)).trans (D.held q hq hw)).trans (hL.same q (own_off H h hF hq))
  refine ⟨⟨σ2, l2, ⟨⟨hk, fr, fun b hb q hq ↦ same q ⟨b, h2 b hb, hq⟩ (hoff b hb q hq), h2⟩, fun q hq ↦ ((r4 q (hnt hq)).trans (D.state q hq)).trans (hL.same q fun hx ↦ hx.elim (fun hx ↦
    ps_stk H hq (H.stkR.mpr (by unfold FrLow at hx; omega))) (hnt hq))⟩⟩, fun j hj i hi ↦ ?_⟩
  refine (r4 _ fun he ↦ own_off H h hF (hout _ ?_) (.inr he)).trans (D.new j hj i hi)
  have h1 : J.sz * j + J.sz ≤ J.sz * J.n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  show InRange J.base (J.sz * J.n) _
  exact inRange_lt' (by omega)

end

#guard_axioms chunks_end

end

end ProverAsm.Whir.Rec.Weights
