module

public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Hints.Words

/-!
# `walk::<Segment>`'s rows across a change of memory

`RowsAt.agree`: the frame's `RowSet` (`RowsAt`, `SegWalk/Op.lean`) reads only its six tables'
headers and counts in the frame (`rowsArea`: `R + 1152` to `R + 1312` and `R + 1424` to
`R + 1456`) and the chunks' headers
in each table's outer block; where memory agrees on those and on the rows' blocks, and the blocks
are still live, the rows are in place. A call that writes only its own ranges, its scratch stack
and the runtime's memory keeps them so (the opcode handlers' pieces, `Arith/`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub VecHdrAt.of_agree)
open ProverAsm.Model.Segments (Segment)

@[expose] public section

/-- The frame's bytes of the `RowSet`: the six tables' headers and counts (`rowsOff`), the first
five from `R + 1152`, `KECCAK`'s from `R + 1424`. -/
def rowsArea (R : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (R + 1152#64) 160 p ∨ InRange (R + 1424#64) 32 p

end

public section

/-- The rows' area lies in the 304 bytes from `R + 1152`. -/
theorem rowsArea_wide {R p : BitVec 64} (hp : rowsArea R p) : InRange (R + 1152#64) 304 p := by
  unfold InRange
  rcases hp with hp | hp
  · unfold InRange at hp; omega
  · unfold InRange at hp
    have e : p - (R + 1152#64) = (p - (R + 1424#64)) + 272#64 := by
      show p - (R + (1152 : BitVec 64)) = (p - (R + (1424 : BitVec 64))) + (272 : BitVec 64)
      ring
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A byte of table `t`'s 32 frame bytes is in the rows' area. -/
theorem rowsArea_of {R p : BitVec 64} {t o : Nat} (ht : t < 6) (ho : o < 32)
    (hp : p = R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 o) : rowsArea R p := by
  subst hp
  unfold rowsArea
  rcases (show t < 5 ∨ t = 5 by omega) with h5 | rfl
  · have hk : rowsOff t = 1152 + 32 * t := by
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
        rfl
    rw [hk]
    have := inRange_off (b := R + 1152#64) (n := 160) (o := 32 * t) (i := o) (by omega)
    exact .inl (by rwa [BitVec.add_assoc R, ← BitVec.ofNat_add] at this)
  · have := inRange_off0 (b := R + 1424#64) (n := 32) (i := o) ho
    exact .inr this

/-- A table's block is a row block. -/
theorem mem_rowBlocks {rs : Nat → RowTable} {t : Nat} (ht : t < 6) {b : Region}
    (hb : b ∈ (rs t).blocks t) : b ∈ rowBlocks rs :=
  List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hb⟩

variable {σ σ' : RtState} {d d' : DataMem} {R : BitVec 64} {g : Segment} {rs : Nat → RowTable}

/-- **Table `t` where memory agrees** on its frame bytes and its blocks. -/
theorem RowTableAt.agree {t : Nat} (ht : t < 6)
    (h : RowTableAt d (R + BitVec.ofNat 64 (rowsOff t)) (rs t))
    (hag : ∀ p, (rowsArea R p ∨ InRegions (rowBlocks rs) p) → d'.get? p = d.get? p) :
    RowTableAt d' (R + BitVec.ofNat 64 (rowsOff t)) (rs t) := by
  have hhdr : ∀ o < 32, d'.get? (R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 o) =
      d.get? (R + BitVec.ofNat 64 (rowsOff t) + BitVec.ofNat 64 o) :=
    fun o ho ↦ hag _ (.inl (rowsArea_of ht ho rfl))
  refine { h with
    outer := VecHdrAt.of_agree h.outer fun p hp ↦ ?_
    chunks := fun i hi ↦ VecHdrAt.of_agree (h.chunks i hi) fun p hp ↦ ?_
    count := h.count.of_agree fun i hi ↦ ?_ }
  · -- the outer header, the frame's
    unfold InRange at hp
    rw [← base_off (R + BitVec.ofNat 64 (rowsOff t)) p]
    exact hhdr _ (by omega)
  · -- a chunk's header, in the outer block
    have hlen := h.outer.2.2.2
    have hcap : (rs t).outer.cap ≠ 0 := fun h0 ↦ by
      have : (rs t).outer.cap.toNat = 0 := by rw [h0]; rfl
      omega
    have hmem : ((rs t).outer.ptr, 24 * (rs t).outer.cap.toNat) ∈ rowBlocks rs :=
      mem_rowBlocks ht (by
        simp only [RowTable.blocks, VecHdr.block, hcap, ↓reduceIte, List.mem_append,
          List.mem_singleton, true_or])
    refine hag p (.inr ⟨_, hmem, inRange_sub (o := 24 * i) (N := 24) (by omega) hp⟩)
  · -- the count, the frame's
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
      BitVec.add_assoc _ (BitVec.ofNat 64 24),
      ← BitVec.ofNat_add]
    exact hhdr _ (by omega)

/-- **The rows where memory agrees** on the rows' area and the rows' blocks, the blocks live
under the new runtime. -/
theorem RowsAt.agree (h : RowsAt σ d R g rs)
    (hag : ∀ p, (rowsArea R p ∨ InRegions (rowBlocks rs) p) → d'.get? p = d.get? p)
    (hlive : ∀ b ∈ rowBlocks rs, b ∈ σ'.live) : RowsAt σ' d' R g rs where
  tables t ht := (h.tables t ht).agree ht hag
  counts := h.counts
  live b hb := by
    obtain ⟨-, hm, hnw⟩ := h.live b hb
    refine ⟨hlive b hb, fun i hi ↦ ?_, hnw⟩
    rw [hag _ (.inr ⟨b, hb, inRange_off0 hi⟩)]
    exact hm i hi
  disj := h.disj
  frame := h.frame

end

end ProverX64V3Clmul.Execute.SegWalk
