module

public import ProverAsm.Commit.X64.Keep.BlockSegs
public import ProverAsm.Contract.Commit.MerkleAdmissible
public import ProverAsm.Contract.Commit.SinkRealized

/-!
# A Merkle claim's block steps keep its later blocks ready

- `ready_step_of_ne`: a step of a claim on its task `t` keeps the readiness of every claim none of whose blocks is `t`;
- `mStepsL_mem`: each step of a claim is its step on one of its blocks;
- `merkle_later`: `SinkCodeStepsIn.later` for the Merkle job's window, the run invariant `MQ`: block `i`'s steps are task
  `first0 + i`'s (`mBsteps`), and no later block is that task.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder
  ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64}

/-- **A step of a window's claim on its task `t` keeps the readiness of a claim none of whose blocks is `t`**:
`Merkle.ready_step`, whose proof reads of the two claims' ranges only that the step's task is none of the claim's
blocks (`hne`). The claim's blocks stay at their first step, so not done, fitting and with their `Pre`. -/
theorem ready_step_of_ne (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h)
    {eff : Nat → List K → DataMem → DataMem} {aT : TransformArgs} {first0 wt : Nat} {blk : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hw0 : 0 < wt) (hw : wt ∣ first0) {c c' : Claim}
    (hc : c.stop ≤ wt) (hc' : c'.stop ≤ wt) {t : Nat} (ht : t ∈ Ctx.claimBlocks first0 c')
    (hne : ∀ i, c.start ≤ i → i < c.stop → first0 + i ≠ t) {s : DataMem × (Claim → MLoc)}
    (hQ : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s)
    (hr : aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b c s.1) :
    aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b c
      (liftStep c' (cstep cx p base uptr N cut Arena (fun _ ↦ a) c' t) s).1 := by
  obtain ⟨d, ls⟩ := s
  have hi' := (mq_step hL hfa hw0 hw hc' ht hQ).1
  obtain ⟨hi, d0, x, hR, hout, h1⟩ := hQ
  obtain ⟨x', hR', -, hx'⟩ := step_rep hL hfa ht hR h1
  obtain ⟨j', hj1, hj2, rfl⟩ := mem_claimBlocks ht
  generalize liftStep c' (cstep cx p base uptr N cut Arena (fun _ ↦ a) c' (first0 + j')) (d, ls) = s'
    at hi' hR' ⊢
  obtain ⟨d', ls'⟩ := s'
  dsimp only [TransformArgs.claimReady, merkleJob] at hr hi' ⊢
  intro i h1 h2
  obtain ⟨-, hfit, hxs, d1, y, hRy, hy, -⟩ := hr i h1 h2
  rw [row_div hfirst] at hy
  have hne : first0 + i ≠ first0 + j' := hne i h1 h2
  have hx2 : AtStart (x'.2 (first0 + i)) := by
    rw [hx' _ hne]; exact (atStart_det hL hRy hR (lt_of_atStart hRy hy)).mp hy
  have hlv := (inv_leaves hi').trans hN
  have htw : (first0 + i) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  refine ⟨fun hd ↦ ?_, ?_, hxs, d0, x', rep_canon hR', by rw [row_div hfirst]; exact hx2, fun t' ht' ↦ ?_⟩
  · have := ((merkleDone_iff_at hL hR' hlv _).mp hd).2
    rw [row_div hfirst] at this
    exact this hx2
  · obtain ⟨a1, a2, a3, -, a5⟩ := (hfit : MerkleFits p cx.sh.b _ _ d)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hi']; rwa [inv_rows hi] at a1
    · rw [inv_leaves hi']; rwa [inv_leaves hi] at a3
    · have hlen : flagsLen p d' = cx.G0 := (len_word hL.hdr hR' ((onceDone_iff hL.hdr hR').mp ho)).2
      rw [hlen, hlv, ← G0_mul cx,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hi']; rwa [inv_cut hi] at a5
  · rw [row_div hfirst, htw] at ht'
    have hj : (first0 + j') / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
    rw [hx' t' fun e ↦ ht' (by rw [e]; exact hj)]
    exact hout t' ht'

/-- A step of a claim's steps is its step on one of its blocks. -/
theorem mStepsL_mem {first0 : Nat} {c : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) :
    ∃ t ∈ Ctx.claimBlocks first0 c, f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c t := by
  rw [mSplit] at hf
  obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
  refine ⟨first0 + i, ?_, List.eq_of_mem_replicate hf⟩
  rw [List.mem_range'_1] at hi
  simp only [Ctx.claimBlocks, claimTasks, List.mem_map, List.mem_range'_1]
  exact ⟨i, ⟨hi.1, by omega⟩, rfl⟩

/-- **`SinkCodeStepsIn.later` for the Merkle job** on the window of `wt` blocks of `2^b` rows from task `first0`, each
handed its finished rows: from the window's readiness the run invariant `MQ` holds, every step of the window's claims
keeps it, and from it a claim's steps of block `i` keep each later block of the claim ready (`ready_step_of_ne`). -/
theorem merkle_later (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h)
    {eff : Nat → List K → DataMem → DataMem} {aT : TransformArgs} {first0 wt : Nat} {blk : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {j : SinkJob} (hj : j = merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)) {blkR : Nat → List K}
    (hblk : blkR = blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) :
    ∃ Q : DataMem × (Claim → MLoc) → Prop,
      (∀ d, j.Ready aT.firstRow aT.windowRows cx.sh.b blkR d → Q (d, l0)) ∧
      (∀ c : Claim, c.stop ≤ wt → ∀ f ∈ Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c,
        ∀ s, Q s → Q (liftStep c f s)) ∧
      ∀ (c : Claim) (i i' : Nat), c.stop ≤ wt → c.start ≤ i → i < i' → i' < c.stop →
        ∀ f ∈ mBsteps (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c i, ∀ s, Q s →
        BlockReady j cx.sh.b (aT.firstRow + i' * 2 ^ cx.sh.b) (blkR (aT.firstRow + i' * 2 ^ cx.sh.b)) s.1 →
          BlockReady j cx.sh.b (aT.firstRow + i' * 2 ^ cx.sh.b) (blkR (aT.firstRow + i' * 2 ^ cx.sh.b))
            (liftStep c f s).1 := by
  subst hj hblk
  have hlen : ∀ f, (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane f).length = 2 ^ cx.sh.b * aT.numNtts :=
    fun f ↦ by simp [blockRows]
  refine ⟨MQ cx p base units uptr N cut lh tabs Arena Free first0 wt, fun d h ↦ mq_of_window hL hfirst hwt hw0 hw h,
    fun c hc f hf s hq ↦ ?_, fun c i i' hc hi hii hi' f hf s hq hr ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := mStepsL_mem hf
    exact mq_step hL hfa hw0 hw hc ht hq
  · obtain rfl : f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c (first0 + i) := List.eq_of_mem_replicate hf
    have ht : first0 + i ∈ Ctx.claimBlocks first0 c := by
      simp only [Ctx.claimBlocks, claimTasks, List.mem_map, List.mem_range'_1]
      exact ⟨i, ⟨hi, by omega⟩, rfl⟩
    have h := ready_step_of_ne hL hfa hN hfirst hw0 hw (c := ⟨i', i' + 1, c.worker⟩) (show i' + 1 ≤ wt by omega) hc ht
      (fun k h1 _ ↦ by dsimp only at h1; omega) hq fun k h1 h2 ↦ by
        obtain rfl : k = i' := by dsimp only at h1 h2; omega
        exact ⟨hr.1, by have := hr.2.1; rwa [hlen] at this, hr.2.2⟩
    obtain ⟨r1, r2, r3⟩ := h i' (Nat.le_refl _) (Nat.lt_succ_self _)
    exact ⟨r1, by rw [hlen]; exact r2, r3⟩

end

end

#guard_axioms ready_step_of_ne
#guard_axioms merkle_later

end ProverAsm.Commit.X64.Keep
