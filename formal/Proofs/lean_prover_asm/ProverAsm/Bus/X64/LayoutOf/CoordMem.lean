module

public import ProverAsm.Contract.Bus.Callees

/-!
# A `leaf::Coord` in memory with the blocks it owns

`Contract.Bus.Callees.LCoordAt` says what a `Coord` at an address reads as; it does not say where
a `Sum`'s terms are. The functions that build, offset or drop coordinates in place
(`spec_from_iter_nested`'s `coord`, `offset_coords`, `drop_glue::<Vec<Coord>>`) need that: the
buffer of each `Sum`, which they write or free. A `CShape` is that placement: an atom, or a
`Sum`'s buffer (`LayoutTables.Buf`) and the shapes of its terms.

- `CoordIn d a c s`: the `Coord` `c` at `a`, its `Sum`s' buffers as `s` says (`coordIn_lCoordAt`:
  then `LCoordAt d a c`);
- `CoordsIn d a cs b ss`: a `Vec<Coord>` at `a` holding `cs` in the buffer `b`, the terms placed
  as `ss`;
- `CoordssIn`, `coordssBlocks`: a `Vec<Vec<Coord>>` likewise;
- `CShape.blocks`, `vecBlocks b ss`: the heap blocks they own (a buffer of capacity `0` owns none).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf

open NativeRustcX64 ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutTables (Buf VecHdrAt)
open ProverAsm.Model.Layout (Coord)

/-- Where a `Coord`'s `Sum`s are: an atom (any variant but `Sum`), or a `Sum`'s buffer and the
shapes of its terms. -/
inductive CShape where
  | atom
  | sum (buf : Buf) (kids : List CShape)

mutual

/-- The heap blocks a coordinate of shape `s` owns: each `Sum`'s buffer, of 32-byte terms. -/
def CShape.blocks : CShape → List (BitVec 64 × Nat)
  | .atom => []
  | .sum b ks => b.block 32 ++ CShape.blocksL ks

/-- The heap blocks of the coordinates of shapes `ss`. -/
def CShape.blocksL : List CShape → List (BitVec 64 × Nat)
  | [] => []
  | s :: ss => s.blocks ++ CShape.blocksL ss

end

mutual

/-- The nesting of `Sum`s: `0` for an atom. -/
def CShape.depth : CShape → Nat
  | .atom => 0
  | .sum _ ks => CShape.depthL ks + 1

/-- The deepest nesting of the shapes `ss`. -/
def CShape.depthL : List CShape → Nat
  | [] => 0
  | s :: ss => max s.depth (CShape.depthL ss)

end

/-- The blocks a `Vec<Coord>` in the buffer `b`, its terms of shapes `ss`, owns. -/
def vecBlocks (b : Buf) (ss : List CShape) : List (BitVec 64 × Nat) := b.block 32 ++ CShape.blocksL ss

mutual

/-- **The `Coord` `c` at `a`, placed as `s`**: an atom reads as `LCoordAt`; a `Sum` has its tag `6`,
then a `Vec<Coord>` in the buffer `b` holding its terms, placed as `ks`. -/
def CoordIn (d : DataMem) : BitVec 64 → Coord → CShape → Prop
  | a, .sum cs, .sum b ks => UsizeAt d a 6 ∧ VecHdrAt d (off a 8) b cs.length ∧ CoordsInL d b.ptr cs ks
  | _, .sum _, .atom => False
  | _, .const _, .sum _ _ | _, .col _, .sum _ _ | _, .scaled _ _, .sum _ _ | _, .prod _ _ _, .sum _ _
  | _, .index, .sum _ _ | _, .pub _, .sum _ _ => False
  | a, .const v, .atom => LCoordAt d a (.const v)
  | a, .col i, .atom => LCoordAt d a (.col i)
  | a, .scaled i k, .atom => LCoordAt d a (.scaled i k)
  | a, .prod i j k, .atom => LCoordAt d a (.prod i j k)
  | a, .index, .atom => LCoordAt d a .index
  | a, .pub s, .atom => LCoordAt d a (.pub s)

/-- The coordinates `cs` from `p`, 32 bytes each, placed as `ss`. -/
def CoordsInL (d : DataMem) : BitVec 64 → List Coord → List CShape → Prop
  | _, [], [] => True
  | p, c :: cs, s :: ss => CoordIn d p c s ∧ CoordsInL d (off p 32) cs ss
  | _, [], _ :: _ | _, _ :: _, [] => False

end

/-- **A `Vec<Coord>` at `a`** holding `cs` in the buffer `b`, the terms placed as `ss`. -/
def CoordsIn (d : DataMem) (a : BitVec 64) (cs : List Coord) (b : Buf) (ss : List CShape) : Prop :=
  VecHdrAt d a b cs.length ∧ CoordsInL d b.ptr cs ss

/-- **A `Vec<Vec<Coord>>` at `a`** holding `css` in the buffer `b` (24-byte `Vec`s), row `i` in the
buffer `rows[i].1`, its terms placed as `rows[i].2`. -/
def CoordssIn (d : DataMem) (a : BitVec 64) (css : List (List Coord)) (b : Buf)
    (rows : List (Buf × List CShape)) : Prop :=
  VecHdrAt d a b css.length ∧ rows.length = css.length ∧
    ∀ i (h : i < css.length) (h' : i < rows.length),
      CoordsIn d (off b.ptr (24 * i)) css[i] rows[i].1 rows[i].2

/-- The blocks a `Vec<Vec<Coord>>` in the buffer `b`, its rows placed as `rows`, owns. -/
def coordssBlocks (b : Buf) (rows : List (Buf × List CShape)) : List (BitVec 64 × Nat) :=
  b.block 24 ++ rows.flatMap fun r ↦ vecBlocks r.1 r.2

mutual

/-- **A placed coordinate reads as `LCoordAt`.** -/
theorem coordIn_lCoordAt {d : DataMem} : ∀ {a : BitVec 64} {c : Coord} {s : CShape},
    CoordIn d a c s → LCoordAt d a c
  | _, .sum cs, .sum b ks, h => by
    obtain ⟨h6, ⟨hc, hp, hl, hle, hcap, hnz, hal⟩, hs⟩ := h
    simp only [LCoordAt]
    exact ⟨h6, b.ptr, ⟨b.cap, hc, hp, hl, hle, hcap, hnz, hal⟩, coordsInL_lCoordsAt hs⟩
  | _, .sum _, .atom, h => h.elim
  | _, .const _, .sum _ _, h | _, .col _, .sum _ _, h | _, .scaled _ _, .sum _ _, h
  | _, .prod _ _ _, .sum _ _, h | _, .index, .sum _ _, h | _, .pub _, .sum _ _, h => h.elim
  | _, .const _, .atom, h | _, .col _, .atom, h | _, .scaled _ _, .atom, h
  | _, .prod _ _ _, .atom, h | _, .index, .atom, h | _, .pub _, .atom, h => h

/-- **Placed coordinates read as `LCoordsAt`.** -/
theorem coordsInL_lCoordsAt {d : DataMem} : ∀ {p : BitVec 64} {cs : List Coord} {ss : List CShape},
    CoordsInL d p cs ss → LCoordsAt d p cs
  | _, [], [], _ => trivial
  | _, _ :: _, _ :: _, h => ⟨coordIn_lCoordAt h.1, coordsInL_lCoordsAt h.2⟩
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

end

/-- Placed coordinates have as many shapes as coordinates. -/
theorem CoordsInL.length {d : DataMem} : ∀ {p : BitVec 64} {cs : List Coord} {ss : List CShape},
    CoordsInL d p cs ss → ss.length = cs.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp only [List.length_cons, h.2.length]
  | _, [], _ :: _, h | _, _ :: _, [], h => h.elim

end ProverAsm.Bus.X64.LayoutOf

end
