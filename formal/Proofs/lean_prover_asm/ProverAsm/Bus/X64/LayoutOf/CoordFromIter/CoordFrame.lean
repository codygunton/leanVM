module

public import ProverAsm.Bus.X64.LayoutOf.CoordMem
public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# A placed coordinate across a change of memory

A placed coordinate (`CoordIn`) reads its 32 bytes and the blocks its shape owns (`CShape.blocks`): in a
memory that agrees with the old one there, it is the same coordinate (`CoordIn.move`); likewise placed
coordinates (`CoordsInL.move`), a `Vec<Coord>` (`CoordsIn.move`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Model.Layout (Coord)

@[expose] public section

variable {d d' : DataMem}

theorem Same.sub' {a : BitVec 64} {n : Nat} (h : Same d d' a a n) {k m : Nat} (hk : k + m ≤ n) :
    Same d d' (off a k) (off a k) m := h.sub hk

/-- The 8 bytes of a `K` word, moved. -/
theorem bytesK_move {a : BitVec 64} {v : LeanVM.Parameters.K} (h : BytesAt d a v.toBytes)
    (hs : Same d d' a a 8) : BytesAt d' a v.toBytes :=
  BytesAt.move h fun i hi => hs i (by
    have : v.toBytes.length = 8 := by
      simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    omega)

/-- **An atom across a change of memory** that keeps its 32 bytes. -/
theorem lCoordAt_move {a : BitVec 64} {c : Coord} (h : LCoordAt d a c) (hc : ∀ cs, c ≠ .sum cs)
    (hs : Same d d' a a 32) : LCoordAt d' a c := by
  have h0 : Same d d' a a 8 := hs.head (by omega)
  match c, h with
  | .const v, ⟨h1, h2⟩ =>
    exact ⟨UsizeAt.move h1 h0, bytesK_move h2 (hs.sub (k := 8) (by omega))⟩
  | .col i, ⟨h1, h2⟩ => exact ⟨UsizeAt.move h1 h0, UsizeAt.move h2 (hs.sub (k := 8) (by omega))⟩
  | .scaled i v, ⟨h1, h2, h3⟩ =>
    exact ⟨UsizeAt.move h1 h0, UsizeAt.move h2 (hs.sub (k := 8) (by omega)), bytesK_move h3 (hs.sub (k := 16) (by omega))⟩
  | .prod i j v, ⟨h1, h2, h3, h4⟩ =>
    exact ⟨UsizeAt.move h1 h0, UsizeAt.move h2 (hs.sub (k := 8) (by omega)), UsizeAt.move h3 (hs.sub (k := 16) (by omega)),
      bytesK_move h4 (hs.sub (k := 24) (by omega))⟩
  | .index, h1 => exact UsizeAt.move h1 h0
  | .pub s, ⟨h1, h2⟩ => exact ⟨UsizeAt.move h1 h0, UsizeAt.move h2 (hs.sub (k := 8) (by omega))⟩
  | .sum cs, _ => exact absurd rfl (hc cs)

theorem blocksL_cons (s : CShape) (ss : List CShape) :
    CShape.blocksL (s :: ss) = s.blocks ++ CShape.blocksL ss := by
  simp only [CShape.blocksL]

theorem blocks_sum (b : Buf) (ks : List CShape) : (CShape.sum b ks).blocks = b.block 32 ++ CShape.blocksL ks := by
  simp only [CShape.blocks]

theorem off_off (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

mutual

/-- **A placed coordinate across a change of memory** that keeps its 32 bytes and its shape's blocks. -/
theorem CoordIn.move : ∀ {a : BitVec 64} {c : Coord} {s : CShape}, CoordIn d a c s →
    Same d d' a a 32 → Agree d d' s.blocks → CoordIn d' a c s
  | _, .sum cs, .sum b ks, h, hs, hb => by
    obtain ⟨h6, hv, hl⟩ := h
    rw [blocks_sum] at hb
    refine ⟨UsizeAt.move h6 (hs.head (by omega)), VecHdrAt.move hv (hs.sub (k := 8) (by omega)),
      CoordsInL.move hl (fun k hk => ?_) (hb.mono fun r hr => List.mem_append_right _ hr)⟩
    have hle := hv.2.2.2.1
    exact Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun i hi => by
      have := Buf.inElem (size := 32) (b := b) hle hk hi
      rwa [off] at this
  | _, .sum _, .atom, h, _, _ => h.elim
  | _, .const _, .sum _ _, h, _, _ | _, .col _, .sum _ _, h, _, _ | _, .scaled _ _, .sum _ _, h, _, _
  | _, .prod _ _ _, .sum _ _, h, _, _ | _, .index, .sum _ _, h, _, _ | _, .pub _, .sum _ _, h, _, _ => h.elim
  | _, .const _, .atom, h, hs, _ => lCoordAt_move (c := .const _) h (fun _ h => by cases h) hs
  | _, .col _, .atom, h, hs, _ => lCoordAt_move (c := .col _) h (fun _ h => by cases h) hs
  | _, .scaled _ _, .atom, h, hs, _ => lCoordAt_move (c := .scaled _ _) h (fun _ h => by cases h) hs
  | _, .prod _ _ _, .atom, h, hs, _ => lCoordAt_move (c := .prod _ _ _) h (fun _ h => by cases h) hs
  | _, .index, .atom, h, hs, _ => lCoordAt_move (c := .index) h (fun _ h => by cases h) hs
  | _, .pub _, .atom, h, hs, _ => lCoordAt_move (c := .pub _) h (fun _ h => by cases h) hs

/-- **Placed coordinates across a change of memory** that keeps their slots and their shapes' blocks. -/
theorem CoordsInL.move : ∀ {p : BitVec 64} {cs : List Coord} {ss : List CShape}, CoordsInL d p cs ss →
    (∀ k < cs.length, Same d d' (off p (32 * k)) (off p (32 * k)) 32) → Agree d d' (CShape.blocksL ss) →
    CoordsInL d' p cs ss
  | _, [], [], _, _, _ => trivial
  | p, _ :: cs, s :: ss, h, hs, hb => by
    rw [blocksL_cons] at hb
    refine ⟨CoordIn.move h.1 (by simpa [off] using hs 0 (by simp))
      (hb.mono fun r hr => List.mem_append_left _ hr),
      CoordsInL.move h.2 (fun k hk => ?_) (hb.mono fun r hr => List.mem_append_right _ hr)⟩
    rw [off_off, show 32 + 32 * k = 32 * (k + 1) by omega]
    exact hs (k + 1) (by simp; omega)
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => h.elim

end

/-- **A `Vec<Coord>` across a change of memory** that keeps its 24 bytes and its blocks. -/
theorem CoordsIn.move {a : BitVec 64} {cs : List Coord} {b : Buf} {ss : List CShape}
    (h : CoordsIn d a cs b ss) (hs : Same d d' a a 24) (hb : Agree d d' (vecBlocks b ss)) :
    CoordsIn d' a cs b ss := by
  obtain ⟨hv, hl⟩ := h
  refine ⟨VecHdrAt.move hv hs, CoordsInL.move hl (fun k hk => ?_) (hb.mono fun r hr => List.mem_append_right _ hr)⟩
  exact Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun i hi => by
    have := Buf.inElem (size := 32) (b := b) hv.2.2.2.1 hk hi
    rwa [off] at this

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
