module

public import ProverAsm.Contract.Commit.MerkleAdmissible
public import ProverAsm.Contract.Commit.TransformOff
import ProverAsm.Heavy

/-!
# The Merkle sink's calls are admissible off a set of stacks

`merkle_sinkAdmissibleOff` is the second branch of `merkle_sinkAdmissible` for `SinkAdmissibleOff`: the window's claims
are linearizable and keep each other's blocks ready, for the same steps as in `merkle_sinkAdmissible`. The sink's code
that realizes the steps, for the calls whose stacks are off `Bad`, is a premise.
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

/-- **The Merkle sink's calls on the window are admissible off `Bad`** (`SinkAdmissibleOff`): the window of `wt` blocks
of `2^b` rows from task `first0` (`wt ∣ first0`), the flags placed at `a` in `Arena`, the block log `k`, a builder laid
out as the steps need (`Layout`) of `N = 2^h` leaves. The premise `hreal` is the sink's code. -/
theorem merkle_sinkAdmissibleOff [Kraken.Labels] {Bad : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs}
    {k first0 wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hL : Layout p base uptr N cut Arena Free) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : k = cx.sh.b) (hkT : aT.blockLog T = k)
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt)
    (hw0 : 0 < wt) (hw : wt ∣ first0) {exe : Executable} {rt : Runtime}
    {Ss : Nat} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} (hLa : ∀ d, AlignedWords (L d))
    (hOa : AlignedWords O)
    (hreal : SinkStepsRealizedOff Bad exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow k (blockRows aT.N aT.start aT.numNtts k aT.lane) L O
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k
          (blockRows aT.N aT.start aT.numNtts k aT.lane))
      (MerkleSame p Arena Free)) :
    SinkAdmissibleOff Bad exe rt Ss T aT (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) J H := by
  subst hk
  have hEffF : claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b) =
      fun c d ↦ (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) (d, l0 c)).1 :=
    funext₂ (claimEff_eq (cx := cx) (p := p) (base := base) (units := units) (uptr := uptr) (N := N) (cut := cut)
      (lh := lh) (tabs := tabs) (Arena := Arena) (Free := Free) (a := a) (wt := wt) (blk := blk) aT hfirst)
  -- the site's obligations from the window's quiet start
  have hlin : Linearizable ((merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready
        aT.firstRow aT.windowRows cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane))
      (MerkleSame p Arena Free) (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
        (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b)) T := by
    rw [hEffF]
    refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d hd ↦ ?_⟩
    obtain ⟨d0, x, hR, hq⟩ := quiet_of_window hL hfirst hwt hw0 hw hd
    obtain ⟨hob, -, -⟩ := merkle_obligations (cx := cx) (d0 := d0) (first := first0)
      (fun i hi ↦ ⟨(hL.hdr i hi).2.1, (hL.hdr i hi).2.2⟩) (simulates hL fun _ ↦ hfa) heldOk l0 held_l0 T
    exact hob.2 c n cs ht ι hι d (mpre_of_quiet hR hq)
  unfold SinkAdmissibleOff
  dsimp only
  rw [hkT, hwt]
  refine ⟨MLoc, Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0, l0, L, O, hlin,
    ⟨MQ cx p base units uptr N cut lh tabs Arena Free first0 wt,
      fun d hd ↦ mq_of_window hL hfirst hwt hw0 hw hd, fun _ hs ↦ hs.1, fun c hc f hf s hs ↦ ?_,
      fun c c' hc hc' hap f hf s hs hr ↦ ?_⟩, hLa, hOa, hreal⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact mq_step hL hfa hw0 hw hc (Ctx.mem_claimBlocks_of_labels ht) hs
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact ready_step hL hfa hN hfirst hw0 hw hc hc' hap (Ctx.mem_claimBlocks_of_labels ht) hs hr

end

end

#guard_axioms merkle_sinkAdmissibleOff

end ProverAsm.Contract.Commit.Merkle
