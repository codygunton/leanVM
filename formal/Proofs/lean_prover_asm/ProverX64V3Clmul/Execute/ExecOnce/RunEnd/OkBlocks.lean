module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkWrite
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the function's blocks at the run's end

- `capBlock_hdr`, `capBlock_pos`: a `Vec`'s buffer as the drops name it;
- `RtX.perm`, `RtX.blk`: the order of the function's blocks is free; what a block of it is;
- `used_le`: the cells used, from the pages' blocks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (OkMoved MemHdrs MemFullAt RowsHdr RowSetForm RowSetHolds okBlocks runExec runAt_of pageRegs
  pageBytes stepRows)
open ProverX64V3Clmul.Execute.SegRun (linkBucket pageCells cellBytes)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview lb tblk shape_of block_eq)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove (runBlocks)

public section

theorem capBlock_hdr {h : VecHdr} {z q : BitVec 64} {s : Nat} (hz : z = h.cap) (hq : q = h.ptr) :
    capBlock z (q, s * h.cap.toNat) = h.block s := by
  subst hz hq
  rfl

theorem capBlock_pos {z q : BitVec 64} {n : Nat} (h : z ≠ 0) : capBlock z (q, n) = [(q, n)] := ite_eq_right h

/-- **`k` blocks of `L` bytes pairwise apart fit in the address space.** -/
theorem blocks_fit {k L : Nat} {pg : Nat → BitVec 64} (hw : ∀ i < k, NoWrap (pg i) L)
    (hd : ∀ i < k, ∀ j < k, i ≠ j → Apart (pg i) L (pg j) L) : k * L ≤ 2 ^ 64 := by
  have hi : Function.Injective fun p : Fin k × Fin L ↦ (pg p.1 + BitVec.ofNat 64 p.2).toFin := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h' := congrArg BitVec.toNat (BitVec.toFin_inj.mp h)
    have wi := hw i i.isLt
    have wj := hw j j.isLt
    have ha := a.isLt
    have hb := b.isLt
    unfold NoWrap at wi wj
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h'
    rw [Nat.mod_eq_of_lt (a := a.val) (by omega), Nat.mod_eq_of_lt (a := b.val) (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    have hij : i = j := by
      by_contra hne
      have := hd i i.isLt j j.isLt (fun e ↦ hne (Fin.ext e))
      unfold Apart at this
      omega
    subst hij
    rw [Fin.ext (show a.val = b.val by omega)]
  have := Fintype.card_le_of_injective _ hi
  simpa using this

section
variable [Kraken.Labels] {c : Call} {X : BitVec 64 → Prop} {Lr : Others} {bl bl' : List Region} {σ : RtState} {d : MachineData}

/-- The order of the function's blocks is free. -/
theorem RtX.perm (h : RtX c X Lr σ bl d) (hp : bl.Perm bl') : RtX c X Lr σ bl' d where
  at' := h.at'
  own := h.own
  live b := (h.live b).trans (or_congr_left hp.mem_iff)
  sep b hb := h.sep b (hp.mem_iff.mpr hb)
  nodup := hp.nodup_iff.mp h.nodup
  src b hb := h.src b (hp.mem_iff.mpr hb)
  hole := h.hole
  threads := h.threads

/-- A block of the function's is live, not at zero, below `2 ^ 63` bytes. -/
theorem RtX.blk (h : RtX c X Lr σ bl d) {b : Region} (hb : b ∈ bl) :
    b ∈ σ.live ∧ NoWrap b.1 b.2 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 := by
  have h1 := (h.live b).mpr (.inl hb)
  obtain ⟨-, h2, -, h3, h4, -⟩ := h.at'.2.1.2.2 b h1
  exact ⟨h1, h2, h3, h4⟩

/-- **The cells used are at most `2 ^ 63`**: their pages are blocks apart. -/
theorem used_le {hm : MemHdrs} {y : Mem GPow} (h : RtX c X Lr σ bl d) (hF : MemFullAt d.dmem (memA c) hm y)
    (hp : (pageRegs hm.pg y.pages).Sublist bl) : y.used ≤ 2 ^ 63 := by
  have hm' : ∀ i < y.pages, (hm.pg i, pageBytes) ∈ bl := fun i hi ↦
    hp.subset (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hinj : ∀ i < y.pages, ∀ j < y.pages, i ≠ j → (hm.pg i, pageBytes) ≠ (hm.pg j, pageBytes) := fun i hi j hj hne e ↦ by
    have hN : (pageRegs hm.pg y.pages).Nodup := h.nodup.sublist hp
    have h1 := List.nodup_iff_injective_getElem.mp hN
    have := @h1 ⟨i, by simpa [pageRegs] using hi⟩ ⟨j, by simpa [pageRegs] using hj⟩ (by simpa [pageRegs] using e)
    exact hne (congrArg Fin.val this)
  have hfit := blocks_fit (k := y.pages) (L := pageBytes) (pg := hm.pg) (fun i hi ↦ (h.blk (hm' i hi)).2.1)
    fun i hi j hj hne ↦ by
      exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.at'.2.1.2.1 _ (h.blk (hm' i hi)).1 _
        (h.blk (hm' j hj)).1 (hinj i hi j hj hne)
  have h1 := hF.mem.usedLe
  have h2 : pageBytes = 32 * 65536 := rfl
  have h3 : pageCells = 65536 := rfl
  rw [h2] at hfit
  rw [h3] at h1
  omega

end

end

end ProverX64V3Clmul.Execute.ExecOnce
