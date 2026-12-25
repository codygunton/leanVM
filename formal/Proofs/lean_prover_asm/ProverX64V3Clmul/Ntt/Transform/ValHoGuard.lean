module

public import ProverX64V3Clmul.Ntt.Transform.ValHoDrain
public import ProverX64V3Clmul.Ntt.Transform.ValMerkleGuard

/-!
# The hand-over's guard, kept (`Call.HoGuard`)

`Call.hoGuard_of`: the guard `Call.hoG` is kept by the sink's `Same` and by a change of the workers' `SCRATCH`
cells, from `SinkAdmissible`'s linearizable branch with rev 6 (`HoLinOk`) and two facts on the heap. The regions'
words (`Env`) and the window (`WinCode`) are kept by proof: `Same` changes only the blocks `B` (in `Fresh`) and the
pointer words `P` (in `J`, `Fresh` or the cells), and none of these holds a byte of the job's regions. The heap off
the regions is the sink's own fact: rev 7.1's (D') (held draft) states it in `TransformPre` for each sink.

For the Merkle sink, (D') holds for every set `X` of bytes off `Arena` (the Merkle job's `Fresh`): `merkle_D`
(`ValMerkleGuard`).
- `Call.hoGuard_merkle`: the guard kept for a call whose sink is the Merkle sink's job, with `X` the job's regions.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.Merkle (merkleHeap)

@[expose] public section

/-! ## The guard kept -/

section
variable {c : Call}

/-- **`Env` and the window move** to memory that agrees on the job's regions. -/
theorem Call.envWin_of_agree {d d' : DataMem} (h : c.hoArgs.Env d ∧ c.WinCode d)
    (hag : ∀ p, InRegions c.hoArgs.rs p → d'.get? p = d.get? p) : c.hoArgs.Env d' ∧ c.WinCode d' :=
  ⟨h.1.of_agree hag, fun r hr l hl ↦
    (winBuf_congr (fun p hp ↦ hag p ⟨_, Call.win_rs, hp⟩) hr hl).trans (h.2 r hr l hl)⟩

/-- **`Same` keeps the bytes off the renamed blocks and words**: for a renaming `B`, `P` (`UpToBlocks`) whose blocks
are in `Fresh` and whose words are in `J`, `Fresh` or `Cells`, memories that `Same` relates agree on every byte of
`R` that is off `J`, `Fresh` and `Cells`. -/
theorem agree_of_same_off {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P Fresh J Cells R : BitVec 64 → Prop} (hu : UpToBlocks eff Same B P)
    (hB : ∀ d p, B d p → Fresh p) (hP : ∀ p, P p → J p ∨ Fresh p ∨ Cells p) (hRJ : ∀ p, R p → ¬ J p)
    (hRF : ∀ p, R p → ¬ Fresh p) (hRC : ∀ p, R p → ¬ Cells p) {d d' : DataMem} (hs : Same d d') :
    ∀ p, R p → d'.get? p = d.get? p := fun p hp ↦
  (hu.agree d d' hs p (fun hb ↦ hRF p hp (hB d p hb)) (fun hb ↦ hRF p hp (hB d' p hb))
    fun hP' ↦ (hP p hP').elim (hRJ p hp) fun h ↦ h.elim (hRF p hp) (hRC p hp)).symm

/-- **The guard kept by `Same` and by a change of the cells**, from `SinkAdmissible`'s linearizable branch with
rev 6 (`HoLinOk`: `B` in `Fresh`, `P` in `J`, `Fresh` or the cells), the job's regions off `J`, `Fresh` and the
cells, and the heap's two facts (`hHs`, `hHf`: rev 7.1's (D') at the regions). -/
theorem Call.hoGuard_of {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hCrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.cellsF p)
    (hHs : ∀ d d', c.j.Same d d' → c.hoArgs.HeapOff d → c.hoArgs.HeapOff d')
    (hHf : ∀ d d', c.hoArgs.HeapOff d → Kept d d' → SameOutside d d' c.cellsF → c.hoArgs.HeapOff d') :
    c.HoGuard := by
  refine ⟨fun d d' hs hg ↦ ?_, fun d d' hg hk hso ↦ ?_⟩
  · unfold Call.hoG at hg ⊢
    obtain ⟨he, hw, ho⟩ := hg
    have hag : ∀ p, InRegions c.hoArgs.rs p → d'.get? p = d.get? p := fun p hp ↦
      (hx.hu.agree d d' hs p (fun hb ↦ hFrs p hp (hx.hB d p hb)) (fun hb ↦ hFrs p hp (hx.hB d' p hb))
        fun hP ↦ (hx.hP p hP).elim (hJrs p hp) fun h ↦ h.elim (hFrs p hp) (hCrs p hp)).symm
    obtain ⟨he', hw'⟩ := Call.envWin_of_agree ⟨he, hw⟩ hag
    exact ⟨he', hw', hHs d d' hs ho⟩
  · unfold Call.hoG at hg ⊢
    obtain ⟨he, hw, ho⟩ := hg
    obtain ⟨he', hw'⟩ := Call.envWin_of_agree ⟨he, hw⟩ fun p hp ↦ hso p (hCrs p hp)
    exact ⟨he', hw', hHf d d' ho hk hso⟩

/-- **The guard kept for the Merkle sink** (`HoGuard`), its job `merkleJob` and its heap `merkleHeap`: `hoGuard_of`
with the heap's facts from `merkle_D` at the job's regions, which are off `Arena` because they are off `Fresh`. -/
theorem Call.hoGuard_merkle {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hCrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.cellsF p)
    {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : ProverAsm.Model.Merkle.LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {eff MPre}
    (hj : c.j = merkleJob p base units uptr N cut lh tabs Arena Free eff MPre) (hH : c.H = merkleHeap p)
    (hL : ProverAsm.Runtime.MerkleInst.Layout p base uptr N cut Arena Free) (hC : ∀ q, c.cellsF q → Free q) :
    c.HoGuard := by
  have hArs : ∀ q, Arena q → ¬ InRegions c.hoArgs.rs q := fun q hA hq ↦ hFrs q hq (by rw [hj]; exact hA)
  obtain ⟨hD1, hD2⟩ := merkle_D hL hC hArs
  refine Call.hoGuard_of hx hJrs hFrs hCrs (fun d d' hs ho ↦ ?_) fun d d' ho hk hso ↦ ?_
  · have hs' : MerkleSame p Arena Free d d' := by rw [hj] at hs; exact hs
    have h := hD1 d d' hs' (by rw [← hH]; exact ho)
    rw [← hH] at h
    exact h
  · have h := hD2 d d' (by rw [← hH]; exact ho) hk hso
    rw [← hH] at h
    exact h

end

end

end ProverX64V3Clmul.Ntt.Transform
