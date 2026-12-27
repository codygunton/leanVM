module

public import ProverAsm.Contract.Commit.MerklePublishLin
public import ProverAsm.Contract.Commit.MerklePublishReady
public import ProverAsm.Contract.Commit.TransformOff
import ProverAsm.Heavy

/-!
# The published Merkle job's calls are admissible for the pool's contract

`merkle_sinkAdmissible` and `merkle_sinkAdmissibleOff` for the enriched job: its precondition is `MerklePreP`, and a
claim's steps are `pSteps`, with the flags' allocation as a step of its own.

- `merkleP_sinkAdmissible`: `SinkAdmissible`, from the sink's code realized by `SinkCodeSteps`. The effect of a claim is
  the same as for `MerklePre`, so are its footprints. The renaming keeps the readiness by `merklePreP_same`. The
  linearizable branch is `pubLinearizable` and `pubReadySteps`.
- `merkleP_sinkAdmissibleOff`: `SinkAdmissibleOff Bad`, from the sink's code for the calls whose stacks are off `Bad`.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64}

/-- **The published job's calls on the window are admissible** (`SinkAdmissible`, its linearizable branch):
`merkle_sinkAdmissible` with `MerklePreP` and the steps `pSteps`. The footprints, the renaming's exceptions and the
scratch cells are the same. -/
theorem merkleP_sinkAdmissible [Kraken.Labels] (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64)
    (aT : TransformArgs) (k first0 wt : Nat) (blk blkR : Nat → List K) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (rs : List (BitVec 64 × Nat))
    (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hAF : ∀ q, Arena q → ¬ Free q) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : k = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hJ : ∀ q, HdrW p q ∨ InBuilder base uptr N cut q → J q ∧ ¬ InRegions rs q)
    (hJrt : ∀ q, J q → OffRt σ T sc.tbs sc.off sc.lines q)
    (hH : ∀ d q, FlagsBlk p d q → Arena q → ∃ b ∈ H d, InRange b.1 b.2 q)
    (hcell : ∀ i < 8, ¬ Hdr p (cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder base uptr N cut (cell + BitVec.ofNat 64 i) ∧ ¬ Arena (cell + BitVec.ofNat 64 i))
    (exe : Executable) (rt : Runtime) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hreal : SinkStepsRealized exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow k blkR L O (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0) l0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleSame p Arena Free)) :
    SinkAdmissible exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) aT.firstRow k blkR
      σ T sc cell
      (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)) k)
      (MerkleSame p Arena Free)
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleInv p base units uptr N cut lh tabs Arena Free) J H
      (aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)) k) Free rs wt := by
  subst hk
  have hEff : ∀ c d, claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) cx.sh.b) c d =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) (d, l0 c)).1 :=
    claimEff_eq (units := units) (lh := lh) (tabs := tabs) (Free := Free) (wt := wt) (blk := blk) aT hfirst
  -- the worker's cell is off the header, the nodes and counters and `Arena`
  have hc : ∀ q, InRange cell 8 q → ¬ Hdr p q ∧ ¬ InBuilder base uptr N cut q ∧ ¬ Arena q := fun q hr ↦ by
    have := hcell _ hr
    rwa [← eq_add_of_inRange hr] at this
  have hHdrF : ∀ q, Hdr p q → ¬ Free q := fun q ⟨i, hi, e⟩ ↦ by rw [e]; exact (hL.hdr i hi).2.2
  refine ⟨fun d q ↦ FlagsBlk p d q ∧ Arena q, fun q ↦ Arena q ∨ Free q ∨ PtrWord p q,
    fun _ q ↦ HdrW p q ∨ InBuilder base uptr N cut q, fun _ q ↦ ¬ InRange cell 8 q,
    ⟨MerkleSame.refl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun c d d' h ↦ ?_,
      fun d d' h q _ _ hP ↦ h.outside q (fun h' ↦ hP (.inl h')) (fun h' ↦ hP (.inr (.inl h')))
        fun h' ↦ hP (.inr (.inr h'))⟩,
    ⟨fun c d q hq ↦ ?_, fun c d d' h q hq ↦ ?_, fun c i hi ↦ ⟨fun hW ↦ ?_, fun hR ↦ hR (inRange_add hi)⟩⟩,
    fun d q h ↦ hH d q h.1 h.2,
    fun d d' hi hk hs ↦ inv_of_read hi hk fun q hq ↦ hs q fun ⟨_, hw⟩ ↦
      hw.elim (merkleRead_not_hdrW hi hq) (merkleRead_not_inBuilder hi hq),
    merkle_invSame base units uptr N cut lh tabs,
    merkle_readySame base units uptr N cut lh tabs _ (Pre := MerklePreP cx p base uptr N cut Arena Free wt blk)
      (fun _ _ _ _ h hp ↦ merklePreP_same hL hF h hp) aT cx.sh.b,
    ⟨fun d d' hi hk hs ↦ inv_of_read_free hL hi hk fun q hq ↦ hs q (hi.1 q (merkleRead_own hq)).2.1,
      fun c d d' hr _ hs ↦ ?_, fun c d d' hs q hq ↦ ?_⟩,
    hJrt, fun _ q hq ↦ hJ q hq,
    .inr ⟨MLoc, pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0, l0, L, O,
      pubLinearizable hL hF hfa hfirst hwt hw0 hw T, pubReadySteps hL hF hfa hN hfirst hwt hw0 hw, hLa, hOa, hreal⟩⟩
  · -- `congr`
    rw [hEff, hEff]; exact eff_same hL hF hfa first0 c h
  · -- a claim writes its footprint and the flags' block of `Arena`
    beta_reduce at hq
    rw [hEff] at hq ⊢
    by_cases hB : FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c)
      (d, l0 c)).1 q
    · have hA : ¬ Arena q := fun ha ↦ hq (.inr ⟨hB, ha⟩)
      by_cases hg : MerkleInst.Good cx p Arena d
      · rcases eff_flagsBlk_cases hL hfa.2 first0 c d hB with hB0 | ⟨i, hi, rfl⟩
        · refine absurd ?_ hA
          rw [eq_add_of_inRange hB0.2]
          exact (hg hB0.1).1.2 _ hB0.2
        · exact absurd (hfa.2 i hi) hA
      · show (runSteps ((claimLabels first0 c).map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c))
          (d, fun _ ↦ none)).1.get? q = d.get? q
        rw [steps_bad hg c]
    · exact eff_footB hL hfa.2 first0 c d q fun h ↦ h.elim (fun h ↦ hq (.inl (.inl h)))
        fun h ↦ h.elim (fun h ↦ hq (.inl (.inr h))) hB
  · -- what a claim writes depends only on all but the cell
    rw [hEff, hEff]
    refine eff_agree (X := fun q ↦ ¬ InRange cell 8 q) (fun q hh hr ↦ (hc q hr).1 hh)
      (fun q hb hr ↦ (hc q hr).2.1 hb) (fun q ha hr ↦ (hc q hr).2.2 ha) first0 c (fun q hq ↦ h q (.inl hq)) q
      fun hr ↦ ?_
    rcases hq with hq | hq
    · exact (hc q hr).1 (hdr_of_hdrW hq)
    · exact (hc q hr).2.1 hq
  · rcases hW with hW | hW
    · exact (hcell i hi).1 (hdr_of_hdrW hW)
    · exact (hcell i hi).2.1 hW
  · -- `FreeFrame`'s readiness: a change of the scratch cells is a renaming, the flags in `Arena` (`Pre`)
    by_cases hcs : c.start < c.stop
    · have hP : MerklePreP cx p base uptr N cut Arena Free wt blk _ _ d := (hr c.start le_rfl hcs).2.2
      exact merkle_readySame base units uptr N cut lh tabs _ (Pre := MerklePreP cx p base uptr N cut Arena Free wt blk)
        (fun _ _ _ _ h hp ↦ merklePreP_same hL hF h hp)
        aT cx.sh.b c d d' (same_of_free (cx := cx) hL hAF (flagsIn_of_preP hL hP) hs) hr
    · intro i h1 h2; omega
  · -- what a claim writes outside the scratch cells does not depend on them
    rw [hEff, hEff]
    exact eff_agree (X := fun q ↦ ¬ Free q) (fun q hh ↦ hHdrF q hh) hF hAF first0 c
      (fun q hq ↦ (hs q hq).symm) q hq

/-- **The published job's calls on the window are admissible off `Bad`** (`SinkAdmissibleOff`), from the sink's code for
the calls whose stacks are off `Bad`. -/
theorem merkleP_sinkAdmissibleOff [Kraken.Labels] {Bad : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs}
    {first0 wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hkT : aT.blockLog T = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0) {exe : Executable} {rt : Runtime}
    {Ss : Nat} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} (hLa : ∀ d, AlignedWords (L d))
    (hOa : AlignedWords O)
    (hreal : SinkStepsRealizedOff Bad exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) L O
      (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0) l0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b
          (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane))
      (MerkleSame p Arena Free)) :
    SinkAdmissibleOff Bad exe rt Ss T aT (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H := by
  unfold SinkAdmissibleOff
  dsimp only
  rw [hkT, hwt]
  exact ⟨MLoc, pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0, l0, L, O,
    pubLinearizable hL hF hfa hfirst hwt hw0 hw T, pubReadySteps hL hF hfa hN hfirst hwt hw0 hw, hLa, hOa, hreal⟩

end

end

#guard_axioms merkleP_sinkAdmissible
#guard_axioms merkleP_sinkAdmissibleOff

end ProverAsm.Contract.Commit.Merkle
