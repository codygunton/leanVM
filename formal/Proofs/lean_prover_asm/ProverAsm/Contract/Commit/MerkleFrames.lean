module

public import ProverAsm.Contract.Commit.MerkleComposes
public import ProverAsm.Contract.Commit.MerkleStepFoot
public import ProverAsm.Contract.Commit.TransformEntry

/-!
# The Merkle sink changes only its own memory: `SinkFrames`

- `merkle_sinkFrames`: `SinkFrames` for the Merkle sink's job, on the linearizable branch, at
  `merkle_sinkAdmissible_w`'s witnesses: the blocks the claims allocate are bytes of `Arena` (the job's `Fresh`) in
  the flags' block; the renamed words are `Arena`, the scratch cells and the flags' pointer; a renaming keeps the
  flags' block or puts it in `Arena` (`MerkleSame.heapOff`); each step writes only the footprint and the flags' block,
  and grows the heap only into `Arena` (`cstep_footB`, `cstep_heap`).
- `merkle_conv`'s use at a claim, `merkle_claimConv`: a claim's result up to `Same` is up to a change of the scratch
  cells. A ready claim's flags, once allocated, are in `Arena` (its `Pre`), and its steps keep that.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.TransformFacts ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64}

/-- **A renaming keeps the heap's blocks on their old bytes or puts them in `Arena`.** -/
theorem MerkleSame.heapAt {d d' : DataMem} (h : MerkleSame p Arena Free d d') {q : BitVec 64}
    (hq : HeapAt (merkleHeap p) d' q) : HeapAt (merkleHeap p) d q ∨ Arena q :=
  Classical.byContradiction fun hn ↦
    MerkleSame.heapOff h (X := fun q ↦ ¬ HeapAt (merkleHeap p) d q ∧ ¬ Arena q) (fun _ ha hx ↦ hx.2 ha)
      (fun _ hd hx ↦ hx.1 hd) q hq (not_or.mp hn)

/-- **The Merkle sink's calls change only the sink's own memory** (`SinkFrames`), from `merkle_sinkAdmissible`'s
hypotheses. The atomic words are header words, nodes, counters or the flags; the model's new heap blocks are in
`Place`, bytes of the hole; the hole is unmapped in `d0` or the flags are allocated there (`hd0`); and the sink's code
realizes the claims' steps (`hreal`: the machine side, decision 10). -/
theorem merkle_sinkFrames [Kraken.Labels] (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64)
    (aT : TransformArgs) (k first0 wt : Nat) (blk blkR : Nat → List K) (J : BitVec 64 → Prop)
    (rs : List (BitVec 64 × Nat)) (d0 : DataMem)
    (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hAF : ∀ q, Arena q → ¬ Free q) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : k = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hJ : ∀ q, HdrW p q ∨ InBuilder base uptr N cut q → J q ∧ ¬ InRegions rs q)
    (hJrt : ∀ q, J q → OffRt σ T sc.tbs sc.off sc.lines q)
    (hcell : ∀ i < 8, ¬ Hdr p (cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder base uptr N cut (cell + BitVec.ofNat 64 i) ∧ ¬ Arena (cell + BitVec.ofNat 64 i))
    (exe : Executable) (rt : Runtime) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (Place : BitVec 64 → Prop) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hLJ : ∀ d q, InWords (L d) q → (HdrW p q ∨ InBuilder base uptr N cut q) ∨ HeapAt (merkleHeap p) d q)
    (hPl : ∀ q, Place q → InHole q)
    (hd0 : HoleUnmapped d0 ∨ ∃ q, HeapAt (merkleHeap p) d0 q)
    (hreal : SinkStepsRealizedIn exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) J (merkleHeap p) T
      wt aT.firstRow k blkR L O Place (fun q ↦ HdrW p q ∨ InBuilder base uptr N cut q)
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleSame p Arena Free)) :
    SinkFrames exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) aT.firstRow k blkR
      σ T sc cell
      (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) k)
      (MerkleSame p Arena Free)
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleInv p base units uptr N cut lh tabs Arena Free) J (merkleHeap p)
      (aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) k) Free rs wt d0 := by
  obtain ⟨hU, hC, hIF, hIS, hRS, hFF, hlin, hRSt, hIFB⟩ :=
    merkle_sinkAdmissible_w T cell aT k first0 wt blk blkR hL hF hAF hfa hN hk hfirst hwt hw0 hw hcell
  refine ⟨_, _, _, _, hU, hC, fun d q h ↦ ⟨⟨_, mem_merkleHeap h.1.1, h.1.2⟩, h.2⟩, hIF, hIS, hRS, hFF, hJrt,
    fun _ q hq ↦ hJ q hq, ?_, fun d d' h q hq ↦ MerkleSame.heapAt h hq,
    merkleHeap_ignores fun q hq hf ↦ ?_,
    .inr ⟨MLoc, _, l0, L, O, Place, _, hlin, hRSt, hIFB, fun c f hf s ↦ ?_, hLa, hOa, hJ, hLJ, hPl, hd0, hreal⟩⟩
  · rintro q (h | h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (hJ q (.inl (.inl h))).1
  · obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW hq
    exact (hL.hdr i hi).2.2 hf
  · obtain ⟨t, rfl⟩ := mStepsL_cstep hf
    exact ⟨cstep_footB hL hfa.2 c t s, fun q hq ↦ cstep_heap hfa.2 hL c t s hq⟩

/-- **A claim's result up to `Same` is up to a change of the scratch cells** (`TransformEntryAt.conv`), for a ready
claim of a block or more: its first block's `Pre` puts the flags, once allocated, in `Arena`, and the claim's steps
keep them there (`FlagsGuard.of_steps`), so `merkle_conv` applies. -/
theorem merkle_claimConv (aT : TransformArgs) {first0 wt : Nat} {blk : Nat → List K}
    (hL : Layout p base uptr N cut Arena Free) (hAF : ∀ q, Arena q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    {C : BitVec 64 → Prop} (hC : ∀ q, C q → Free q) {cl : Claim} {d0 d d' : DataMem} (hcl : cl.start < cl.stop)
    (hr : aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b cl d0) (hs : SameOutside d d' C)
    (h : MerkleSame p Arena Free d' (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b) cl d0)) :
    MerkleSame p Arena Free d (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b) cl d0) := by
  have hg0 : FlagsGuard p Arena d0 := by
    dsimp only [TransformArgs.claimReady, merkleJob] at hr
    obtain ⟨-, -, -, m, x, hR, -⟩ := hr cl.start le_rfl hcl
    exact fun ho ↦ ⟨(hR.2.2.2.1 ho).1, (hR.2.2.2.1 ho).2.1⟩
  refine merkle_conv cx hL hAF hC ?_ hs h
  rw [claimEff_eq aT hfirst]
  exact FlagsGuard.of_steps hL hfa cl _ _ hg0

end

#guard_axioms merkle_sinkFrames
#guard_axioms merkle_claimConv

end

end ProverAsm.Contract.Commit.Merkle
