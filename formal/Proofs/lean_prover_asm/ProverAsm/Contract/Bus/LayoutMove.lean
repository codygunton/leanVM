module

public import ProverAsm.Contract.Bus.LayoutPlacements
public import ProverAsm.Contract.Prove.RunRepr
import ProverAsm.Heavy

/-!
# A layout moved to another address

`layoutAt_move`: the `Layout` at `a` in `d` lies at `a'` in `d'` when `d'` has its 208 bytes at `a'` and each byte of
its heap blocks (`LayoutDrop.layoutBlocks`) where `d` has it. `layoutBlocks_move`: its heap blocks are then the same.
-/

namespace ProverAsm.Contract.Bus.Callees

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Contract.Prove (Moved)
open NativeRustcX64.Sym (addr_add)

public section

variable {d d' : DataMem} {a a' p : BitVec 64}

/-- A `K` has 8 bytes. -/
theorem length_kBytes (x : K) : x.toBytes.length = 8 := by
  simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- A byte of a block, by its offset. -/
theorem inRange_block {b : BitVec 64} {n i : Nat} (h : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- Bytes at another address. -/
theorem bytes_move {n : Nat} (h : Moved d d' a a' n) {xs : List UInt8} (hx : BytesAt d a xs) (hn : xs.length ≤ n) :
    BytesAt d' a' xs := fun i hi ↦ (h i (by omega)).trans (hx i hi)

/-- The elements of a `Vec` are where they were, when its buffer's bytes are. -/
theorem vecBuf_moved {size n : Nat} (hv : VecAt d a p n)
    (h : ∀ q, InRegions (vecBuf d size a) q → d'.get? q = d.get? q) : Moved d d' p p (size * n) := by
  intro i hi
  obtain ⟨cap, h0, h1, -, hle, -⟩ := hv
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  have hc : fieldOf d a 0 = cap :=
    fieldOf_of_usizeAt (by rwa [show off a (8 * 0) = a from BitVec.add_zero _])
  have hp : bufOf d a = p := by
    unfold bufOf
    rw [fieldOf_of_usizeAt (k := 1) h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine h _ ⟨(p, size * cap), ?_, inRange_block
    (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))⟩
  unfold vecBuf
  rw [hc, hp, ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- A `Vec`'s buffer is at its pointer. -/
theorem bufOf_eq {n : Nat} (hv : VecAt d a p n) : bufOf d a = p := by
  obtain ⟨-, -, h1, -⟩ := hv
  unfold bufOf
  rw [fieldOf_of_usizeAt (k := 1) h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Agreement on the first of two lists of blocks. -/
theorem agree_left {bs cs : List (BitVec 64 × Nat)} (h : ∀ q, InRegions (bs ++ cs) q → d'.get? q = d.get? q) :
    ∀ q, InRegions bs q → d'.get? q = d.get? q := fun q ⟨r, hr, hq⟩ ↦ h q ⟨r, List.mem_append_left _ hr, hq⟩

/-- Agreement on the second of two lists of blocks. -/
theorem agree_right {bs cs : List (BitVec 64 × Nat)} (h : ∀ q, InRegions (bs ++ cs) q → d'.get? q = d.get? q) :
    ∀ q, InRegions cs q → d'.get? q = d.get? q := fun q ⟨r, hr, hq⟩ ↦ h q ⟨r, List.mem_append_right _ hr, hq⟩

mutual

/-- **A coordinate at another address**, its blocks where they were. -/
theorem coord_move {a a' : BitVec 64} (h : Moved d d' a a' 32) : ∀ {c : Coord}, LCoordAt d a c →
    (∀ q, InRegions (coordBlocks d a c) q → d'.get? q = d.get? q) → LCoordAt d' a' c
  | .const _, hc, _ => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usizeAt_congr hc.1 (h.take (by omega)),
      bytes_move (h.sub (k := 8) (by omega)) hc.2 (Nat.le_of_eq (length_kBytes _))⟩
  | .col _, hc, _ => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usizeAt_congr hc.1 (h.take (by omega)), usizeAt_congr hc.2 (h.sub (by omega))⟩
  | .scaled _ _, hc, _ => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usizeAt_congr hc.1 (h.take (by omega)), usizeAt_congr hc.2.1 (h.sub (by omega)),
      bytes_move (h.sub (k := 8) (by omega)) hc.2.2 (Nat.le_of_eq (length_kBytes _))⟩
  | .prod _ _ _, hc, _ => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usizeAt_congr hc.1 (h.take (by omega)), usizeAt_congr hc.2.1 (h.sub (by omega)),
      usizeAt_congr hc.2.2.1 (h.sub (by omega)),
      bytes_move (h.sub (k := 8) (by omega)) hc.2.2.2 (Nat.le_of_eq (length_kBytes _))⟩
  | .index, hc, _ => by simp only [LCoordAt] at hc ⊢; exact usizeAt_congr hc (h.take (by omega))
  | .pub _, hc, _ => by
    simp only [LCoordAt] at hc ⊢
    exact ⟨usizeAt_congr hc.1 (h.take (by omega)), usizeAt_congr hc.2 (h.sub (by omega))⟩
  | .sum _, hc, hb => by
    simp only [LCoordAt] at hc ⊢
    simp only [coordBlocks] at hb
    obtain ⟨h1, p, h2, h3⟩ := hc
    rw [bufOf_eq h2] at hb
    exact ⟨usizeAt_congr h1 (h.take (by omega)), p, (h.sub (by omega)).vecAt h2,
      coords_move (vecBuf_moved h2 (agree_right hb)) h3 (agree_left hb)⟩

/-- Coordinates in a buffer that stays, their blocks where they were. -/
theorem coords_move {p : BitVec 64} : ∀ {cs : List Coord}, Moved d d' p p (32 * cs.length) → LCoordsAt d p cs →
    (∀ q, InRegions (coordsBlocks d p cs) q → d'.get? q = d.get? q) → LCoordsAt d' p cs
  | [], _, _, _ => by simp only [LCoordsAt]
  | _ :: _, h, hc, hb => by
    simp only [List.length_cons] at h
    simp only [LCoordsAt] at hc ⊢
    simp only [coordsBlocks] at hb
    exact ⟨coord_move (h.take (by omega)) hc.1 (agree_left hb),
      coords_move (h.sub (o := 32) (by omega)) hc.2 (agree_right hb)⟩

end

/-- The blocks of the block `i` of a `Vec<Block>` are blocks of the `Vec`. -/
theorem blocksBlocks_get : ∀ (bs : List Block) (p : BitVec 64) (i : Nat) (hi : i < bs.length),
    ∀ r ∈ coordsVecBlocks d (off p (40 * i)) bs[i].coords, r ∈ blocksBlocks d p bs
  | _ :: _, p, 0, _, r, hr => by
    rw [show off p (40 * 0) = p from BitVec.add_zero _] at hr
    exact List.mem_append_left _ hr
  | _ :: bs, p, i + 1, hi, r, hr => by
    refine List.mem_append_right _ (blocksBlocks_get bs (off p 40) i (Nat.lt_of_succ_lt_succ hi) r ?_)
    rwa [show off (off p 40) (40 * i) = off p (40 * (i + 1)) by
      unfold off; rw [addr_add, show 40 + 40 * i = 40 * (i + 1) by omega]]

/-- A `Vec<Block>` at another address, its blocks where they were. -/
theorem blocksVec_move {bs : List Block} (h : Moved d d' a a' 24) (hc : LBlocksVecAt d a bs)
    (hb : ∀ q, InRegions (blocksVecBlocks d a bs) q → d'.get? q = d.get? q) : LBlocksVecAt d' a' bs := by
  obtain ⟨p, hv, h1⟩ := hc
  unfold blocksVecBlocks at hb
  rw [bufOf_eq hv] at hb
  have hm := vecBuf_moved hv (agree_right hb)
  refine ⟨p, h.vecAt hv, fun i hi ↦ ?_⟩
  obtain ⟨⟨q, h2, h3⟩, h4, h5⟩ := h1 i hi
  have he : ∀ r, InRegions (coordsVecBlocks d (off p (40 * i)) bs[i].coords) r → d'.get? r = d.get? r :=
    fun r ⟨x, hx, hr⟩ ↦ agree_left hb r ⟨x, blocksBlocks_get bs p i hi x hx, hr⟩
  unfold coordsVecBlocks at he
  rw [bufOf_eq h2] at he
  exact ⟨⟨q, (hm.sub (k := 24) (by omega)).vecAt h2, coords_move (vecBuf_moved h2 (agree_right he)) h3 (agree_left he)⟩,
    usizeAt_congr h4 (hm.sub (by omega)), usizeAt_congr h5 (hm.sub (by omega))⟩

/-- **A layout at another address**: with its 208 bytes moved from `a` to `a'` and its heap blocks' bytes where they
were, it is the same layout. -/
theorem layoutAt_move {L : LayoutRs} (hL : LayoutAt d a L) (h : Moved d d' a a' 208)
    (hb : ∀ q, InRegions (layoutBlocks L d a) q → d'.get? q = d.get? q) : LayoutAt d' a' L := by
  obtain ⟨h1, h2, h3, ⟨p, h4, h5⟩, h6, h7, h8, h9⟩ := hL
  unfold layoutBlocks at hb
  have hm := vecBuf_moved h4 (agree_right hb)
  have b1 := agree_left (agree_left (agree_left hb))
  have b2 := agree_right (agree_left (agree_left hb))
  have b3 := agree_right (agree_left hb)
  refine ⟨blocksVec_move (h.take (by omega)) h1 b1, blocksVec_move (h.sub (by omega)) h2 b2,
    blocksVec_move (h.sub (by omega)) h3 b3, ⟨p, (h.sub (by omega)).vecAt h4, fun i hi ↦ ?_⟩,
    usizeAt_congr h6 (h.sub (by omega)), usizeAt_congr h7 (h.sub (by omega)),
    fun i hi ↦ usizeAt_congr (h8 i hi) ((h.sub (o := 112) (k := 48) (by omega)).sub (by omega)),
    fun i hi ↦ usizeAt_congr (h9 i hi) ((h.sub (o := 160) (k := 48) (by omega)).sub (by omega))⟩
  have hs : Moved d d' (off p (24 * i)) (off p (24 * i)) 24 := hm.sub (by omega)
  have := h5 i hi
  cases hp : L.placements[i] <;> rw [hp] at this
  · exact usizeAt_congr this (hs.take (by omega))
  · exact ⟨usizeAt_congr this.1 (hs.take (by omega)), usizeAt_congr this.2.1 (hs.sub (by omega)),
      usizeAt_congr this.2.2 (hs.sub (by omega))⟩

/-! ## The blocks of a moved layout -/

theorem field_move {n k : Nat} (h : Moved d d' a a' n) (hk : 8 * k + 8 ≤ n) : fieldOf d' a' k = fieldOf d a k :=
  (h.sub (o := 8 * k) (k := 8) hk).word

theorem bufOf_move {n : Nat} (h : Moved d d' a a' n) (hn : 16 ≤ n) : bufOf d' a' = bufOf d a := by
  unfold bufOf
  rw [field_move (k := 1) h (by omega)]

theorem vecBuf_move {n size : Nat} (h : Moved d d' a a' n) (hn : 16 ≤ n) : vecBuf d' size a' = vecBuf d size a := by
  unfold vecBuf
  rw [field_move (k := 0) h (by omega), bufOf_move h hn]

mutual

/-- The blocks of a coordinate at another address. -/
theorem coordBlocks_move {a a' : BitVec 64} (h : Moved d d' a a' 32) : ∀ {c : Coord}, LCoordAt d a c →
    (∀ q, InRegions (coordBlocks d a c) q → d'.get? q = d.get? q) → coordBlocks d' a' c = coordBlocks d a c
  | .const _, _, _ => by simp only [coordBlocks]
  | .col _, _, _ => by simp only [coordBlocks]
  | .scaled _ _, _, _ => by simp only [coordBlocks]
  | .prod _ _ _, _, _ => by simp only [coordBlocks]
  | .index, _, _ => by simp only [coordBlocks]
  | .pub _, _, _ => by simp only [coordBlocks]
  | .sum _, hc, hb => by
    simp only [LCoordAt] at hc
    simp only [coordBlocks] at hb ⊢
    obtain ⟨-, p, h2, h3⟩ := hc
    have hs : Moved d d' (off a 8) (off a' 8) 24 := h.sub (by omega)
    rw [bufOf_move hs (by omega), vecBuf_move hs (by omega)]
    rw [bufOf_eq h2] at hb ⊢
    rw [coordsBlocks_move (vecBuf_moved h2 (agree_right hb)) h3 (agree_left hb)]

/-- The blocks of coordinates in a buffer that stays. -/
theorem coordsBlocks_move {p : BitVec 64} : ∀ {cs : List Coord}, Moved d d' p p (32 * cs.length) → LCoordsAt d p cs →
    (∀ q, InRegions (coordsBlocks d p cs) q → d'.get? q = d.get? q) → coordsBlocks d' p cs = coordsBlocks d p cs
  | [], _, _, _ => by simp only [coordsBlocks]
  | _ :: _, h, hc, hb => by
    simp only [List.length_cons] at h
    simp only [LCoordsAt] at hc
    simp only [coordsBlocks] at hb ⊢
    rw [coordBlocks_move (h.take (by omega)) hc.1 (agree_left hb),
      coordsBlocks_move (h.sub (o := 32) (by omega)) hc.2 (agree_right hb)]

end

/-- The blocks of `Block`s in a buffer that stays. -/
theorem blocksBlocks_move : ∀ {bs : List Block} {p : BitVec 64}, Moved d d' p p (40 * bs.length) →
    (∀ i (hi : i < bs.length), ∃ q, VecAt d (off p (40 * i)) q bs[i].coords.length ∧ LCoordsAt d q bs[i].coords) →
    (∀ q, InRegions (blocksBlocks d p bs) q → d'.get? q = d.get? q) → blocksBlocks d' p bs = blocksBlocks d p bs
  | [], _, _, _, _ => by simp only [blocksBlocks]
  | b :: bs, p, h, hc, hb => by
    simp only [List.length_cons] at h
    simp only [blocksBlocks] at hb ⊢
    obtain ⟨q, h2, h3⟩ := hc 0 (Nat.succ_pos _)
    rw [show off p (40 * 0) = p from BitVec.add_zero _] at h2
    simp only [List.getElem_cons_zero] at h2 h3
    have h0 : Moved d d' p p 24 := h.take (by omega)
    have h1 := agree_left hb
    unfold coordsVecBlocks at h1 ⊢
    rw [bufOf_move h0 (by omega), vecBuf_move h0 (by omega)]
    rw [bufOf_eq h2] at h1 ⊢
    rw [coordsBlocks_move (vecBuf_moved h2 (agree_right h1)) h3 (agree_left h1),
      blocksBlocks_move (h.sub (o := 40) (by omega)) (fun i hi ↦ ?_) (agree_right hb)]
    have := hc (i + 1) (Nat.succ_lt_succ hi)
    rwa [show off p (40 * (i + 1)) = off (off p 40) (40 * i) by
      unfold off; rw [addr_add, show 40 + 40 * i = 40 * (i + 1) by omega]] at this

theorem blocksVecBlocks_move {bs : List Block} (h : Moved d d' a a' 24) (hc : LBlocksVecAt d a bs)
    (hb : ∀ q, InRegions (blocksVecBlocks d a bs) q → d'.get? q = d.get? q) :
    blocksVecBlocks d' a' bs = blocksVecBlocks d a bs := by
  obtain ⟨p, hv, h1⟩ := hc
  unfold blocksVecBlocks at hb ⊢
  rw [bufOf_move h (by omega), vecBuf_move h (by omega)]
  rw [bufOf_eq hv] at hb ⊢
  rw [blocksBlocks_move (vecBuf_moved hv (agree_right hb)) (fun i hi ↦ (h1 i hi).1) (agree_left hb)]

/-- **The heap blocks of a moved layout** are the same. -/
theorem layoutBlocks_move {L : LayoutRs} (hL : LayoutAt d a L) (h : Moved d d' a a' 208)
    (hb : ∀ q, InRegions (layoutBlocks L d a) q → d'.get? q = d.get? q) :
    layoutBlocks L d' a' = layoutBlocks L d a := by
  obtain ⟨h1, h2, h3, -⟩ := hL
  unfold layoutBlocks at hb ⊢
  rw [blocksVecBlocks_move (h.take (by omega)) h1 (agree_left (agree_left (agree_left hb))),
    blocksVecBlocks_move (h.sub (by omega)) h2 (agree_right (agree_left (agree_left hb))),
    blocksVecBlocks_move (h.sub (by omega)) h3 (agree_right (agree_left hb)),
    vecBuf_move (n := 24) (h.sub (o := 72) (by omega)) (by omega)]

end

#guard_axioms layoutAt_move
#guard_axioms layoutBlocks_move

end ProverAsm.Contract.Bus.Callees
