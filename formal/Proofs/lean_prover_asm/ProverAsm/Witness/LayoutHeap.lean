module

public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Contract.Bus.LayoutPlacements
public import ProverAsm.Witness.LayoutBuild
public import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# A `Layout` in a heap

For a state that holds a layout of the model in memory, with the blocks that its drop frees.

- `layoutH h L`: the heap blocks of the layout `L`, one after the other from the bump value `h` of the witness's library (`bumpNext`), each
  with its words; `layoutW h L`: the 26 words of the `Layout` itself; `layoutN h L`: the bump value after the blocks.
- `layout_ok`: **each memory with these words holds `L`** (`LayoutAt`), and each block that the layout's drop frees (`layoutBlocks`) is one of
  `layoutH`'s. It is for every layout whose numbers are words (`LayoutSmall`).
- `layout_chain`: the blocks are those of a sequence of allocations. `layoutN_le`: a bound of the bump value.
-/

namespace ProverAsm.Witness.LayoutHeap

open NativeRustcX64 LeanVM LeanVM.Parameters
open ProverAsm.Runtime.LibcWitness (bumpNext)
open ProverAsm.Model.Layout ProverAsm.Model.End ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (usz_ws length_ws)
open XmssAsm.Witness (HoldsAt)

@[expose] public section

/-- A block: its address, its bytes' number, its words. -/
abbrev Blk := Nat × Nat × List Nat

/-- A block as the contracts write it. -/
def toB (b : Blk) : HeapBlock := (BitVec.ofNat 64 b.1, b.2.1)

/-! ## The blocks of a `Vec` -/

/-- The bump value after a buffer of `n` bytes: a buffer of no byte is no block. -/
def alloc (h n : Nat) : Nat := if n = 0 then h else bumpNext h n

/-- The buffer's address, dangling if it has no byte. -/
def ptr (h n : Nat) : Nat := if n = 0 then 8 else h + 16

/-- The buffer's block. -/
def mkB (h n : Nat) (ws : List Nat) : List Blk := if n = 0 then [] else [(h + 16, n, ws)]

/-- The `Vec`'s three words, `n` elements of `size` bytes. -/
def vecW (h size n : Nat) : List Nat := [n, ptr h (size * n), n]

/-! ## The layout's blocks -/

mutual

/-- The bump value after the blocks of a `Coord`. -/
def coordN : Nat → Coord → Nat
  | h, .sum cs => coordsN (alloc h (32 * cs.length)) cs
  | h, _ => h

/-- The bump value after the blocks of `Coord`s. -/
def coordsN : Nat → List Coord → Nat
  | h, [] => h
  | h, c :: cs => coordsN (coordN h c) cs

end

/-- The four words of a `Coord`. -/
def coordW (h : Nat) : Coord → List Nat
  | .const v => [0, v.lane.toNat, 0, 0]
  | .col i => [1, i, 0, 0]
  | .scaled i k => [2, i, k.lane.toNat, 0]
  | .prod i j k => [3, i, j, k.lane.toNat]
  | .index => [4, 0, 0, 0]
  | .pub s => [5, s, 0, 0]
  | .sum cs => 6 :: vecW h 32 cs.length

/-- The words of `Coord`s. -/
def coordsW : Nat → List Coord → List Nat
  | _, [] => []
  | h, c :: cs => coordW h c ++ coordsW (coordN h c) cs

mutual

/-- The blocks of a `Coord`. -/
def coordH : Nat → Coord → List Blk
  | h, .sum cs => mkB h (32 * cs.length) (coordsW (alloc h (32 * cs.length)) cs) ++ coordsH (alloc h (32 * cs.length)) cs
  | _, _ => []

/-- The blocks of `Coord`s. -/
def coordsH : Nat → List Coord → List Blk
  | _, [] => []
  | h, c :: cs => coordH h c ++ coordsH (coordN h c) cs

end

/-- The bump value after the `Vec<Coord>` of a `Block`. -/
def blockN (h : Nat) (b : Block) : Nat := coordsN (alloc h (32 * b.coords.length)) b.coords

/-- The bump value after those of `Block`s. -/
def blocksN : Nat → List Block → Nat
  | h, [] => h
  | h, b :: l => blocksN (blockN h b) l

/-- The words of `Block`s, five each. -/
def blocksW : Nat → List Block → List Nat
  | _, [] => []
  | h, b :: l => (vecW h 32 b.coords.length ++ [b.kappa, b.rows]) ++ blocksW (blockN h b) l

/-- The blocks of `Block`s. -/
def blocksH : Nat → List Block → List Blk
  | _, [] => []
  | h, b :: l => (mkB h (32 * b.coords.length) (coordsW (alloc h (32 * b.coords.length)) b.coords) ++ coordsH (alloc h (32 * b.coords.length)) b.coords) ++
      blocksH (blockN h b) l

/-- The bump value after a `Vec<Block>`. -/
def bvecN (h : Nat) (l : List Block) : Nat := blocksN (alloc h (40 * l.length)) l

/-- The blocks of a `Vec<Block>`. -/
def bvecH (h : Nat) (l : List Block) : List Blk := mkB h (40 * l.length) (blocksW (alloc h (40 * l.length)) l) ++ blocksH (alloc h (40 * l.length)) l

/-- The three words of a placement. -/
def plW : Option LeanVM.Protocol.Verifier.Placement → List Nat
  | none => [0, 0, 0]
  | some x => [1, x.variableCount, x.index]

/-- **The layout's own 26 words**, its heap blocks from `h`. -/
def layoutW (h : Nat) (L : LayoutRs) : List Nat :=
  vecW h 40 L.push.length ++ (vecW (bvecN h L.push) 40 L.pull.length ++ (vecW (bvecN (bvecN h L.push) L.pull) 40 L.count.length ++
    (vecW (bvecN (bvecN (bvecN h L.push) L.pull) L.count) 24 L.placements.length ++ ([L.shape.mu, L.shape.nLanes] ++ (L.taus.toList ++ L.rows.toList)))))

/-- **The layout's heap blocks**, from the bump value `h`. -/
def layoutH (h : Nat) (L : LayoutRs) : List Blk :=
  bvecH h L.push ++ (bvecH (bvecN h L.push) L.pull ++ (bvecH (bvecN (bvecN h L.push) L.pull) L.count ++
    mkB (bvecN (bvecN (bvecN h L.push) L.pull) L.count) (24 * L.placements.length) (L.placements.flatMap plW)))

/-- The bump value after them. -/
def layoutN (h : Nat) (L : LayoutRs) : Nat := alloc (bvecN (bvecN (bvecN h L.push) L.pull) L.count) (24 * L.placements.length)

/-! ## The numbers are words -/

mutual

/-- The numbers of a `Coord` are words. -/
def coordOk : Coord → Bool
  | .col i => decide (i < 2 ^ 64)
  | .scaled i _ => decide (i < 2 ^ 64)
  | .prod i j _ => decide (i < 2 ^ 64) && decide (j < 2 ^ 64)
  | .pub s => decide (s < 2 ^ 64)
  | .sum cs => coordsOk cs
  | .const _ | .index => true

/-- Those of `Coord`s. -/
def coordsOk : List Coord → Bool
  | [] => true
  | c :: cs => coordOk c && coordsOk cs

end

/-- Those of `Block`s. -/
def blocksOk (l : List Block) : Bool := l.all fun b ↦ coordsOk b.coords && decide (b.kappa < 2 ^ 64) && decide (b.rows < 2 ^ 64)

/-- **The layout's numbers are words.** -/
def LayoutSmall (L : LayoutRs) : Bool :=
  blocksOk L.push && blocksOk L.pull && blocksOk L.count && (L.placements.all fun p ↦ (plW p).all fun x ↦ decide (x < 2 ^ 64)) &&
    decide (L.shape.mu < 2 ^ 64) && decide (L.shape.nLanes < 2 ^ 64) && (L.taus.toList ++ L.rows.toList).all fun x ↦ decide (x < 2 ^ 64)

/-! ## A bound of the blocks' room -/

mutual

/-- The room of a `Coord`'s blocks, at most. -/
def coordR : Coord → Nat
  | .sum cs => 32 * cs.length + 31 + coordsR cs
  | _ => 0

/-- That of `Coord`s. -/
def coordsR : List Coord → Nat
  | [] => 0
  | c :: cs => coordR c + coordsR cs

end

/-- That of `Block`s. -/
def blocksR : List Block → Nat
  | [] => 0
  | b :: l => 32 * b.coords.length + 31 + coordsR b.coords + blocksR l

/-- That of a layout. -/
def layoutR (L : LayoutRs) : Nat :=
  (40 * L.push.length + 31 + blocksR L.push) + (40 * L.pull.length + 31 + blocksR L.pull) + (40 * L.count.length + 31 + blocksR L.count) + (24 * L.placements.length + 31)

/-! ## A sequence of allocations -/

/-- **The blocks `l` are those of a sequence of allocations**, from the bump value `h` to `h'`, each of its words' size. -/
def Chain : Nat → List Blk → Nat → Prop
  | h, [], h' => h = h'
  | h, b :: l, h' => b.1 = h + 16 ∧ 0 < b.2.1 ∧ b.2.1 = 8 * b.2.2.length ∧ Chain (bumpNext h b.2.1) l h'

/-- **A memory with the words of the blocks.** -/
def Holds (d : DataMem) (bs : List Blk) : Prop := ∀ b ∈ bs, HoldsAt d (BitVec.ofNat 64 b.1) (b.2.2.flatMap w)

end

public section

/-! ## The sequence -/

theorem Chain.append : ∀ {l l' : List Blk} {h h' h'' : Nat}, Chain h l h' → Chain h' l' h'' → Chain h (l ++ l') h''
  | [], _, _, _, _, h1, h2 => by cases h1; exact h2
  | _ :: _, _, _, _, _, ⟨a, b, c, h1⟩, h2 => ⟨a, b, c, h1.append h2⟩

theorem chain_mkB {h n : Nat} {ws : List Nat} (hw : n = 8 * ws.length) : Chain h (mkB h n ws) (alloc h n) := by
  unfold mkB alloc
  split
  · exact rfl
  · exact ⟨rfl, Nat.pos_of_ne_zero ‹_›, hw, rfl⟩

theorem coordW_length (h : Nat) (c : Coord) : (coordW h c).length = 4 := by cases c <;> rfl

theorem coordsW_length : ∀ (cs : List Coord) (h : Nat), (coordsW h cs).length = 4 * cs.length
  | [], _ => rfl
  | c :: cs, h => by rw [coordsW, List.length_append, coordW_length, coordsW_length cs, List.length_cons]; omega

mutual

theorem coord_chain : ∀ (c : Coord) (h : Nat), Chain h (coordH h c) (coordN h c)
  | .sum cs, h => by
    rw [coordH, coordN]
    exact (chain_mkB (by rw [coordsW_length]; omega)).append (coords_chain cs _)
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .pub _, _ => by simp only [coordH, coordN, Chain]

theorem coords_chain : ∀ (cs : List Coord) (h : Nat), Chain h (coordsH h cs) (coordsN h cs)
  | [], _ => by simp only [coordsH, coordsN, Chain]
  | c :: cs, h => by
    rw [coordsH, coordsN]
    exact (coord_chain c h).append (coords_chain cs _)

end

theorem blocks_chain : ∀ (l : List Block) (h : Nat), Chain h (blocksH h l) (blocksN h l)
  | [], _ => rfl
  | b :: l, h => ((chain_mkB (by rw [coordsW_length]; omega)).append (coords_chain _ _)).append (blocks_chain l _)

theorem blocksW_length : ∀ (l : List Block) (h : Nat), (blocksW h l).length = 5 * l.length
  | [], _ => rfl
  | b :: l, h => by
    rw [blocksW, List.length_append, blocksW_length l, List.length_cons]
    show 5 + _ = _
    omega

theorem bvec_chain (l : List Block) (h : Nat) : Chain h (bvecH h l) (bvecN h l) :=
  (chain_mkB (by rw [blocksW_length]; omega)).append (blocks_chain l _)

theorem plsW_length : ∀ l : List (Option LeanVM.Protocol.Verifier.Placement), (l.flatMap plW).length = 3 * l.length
  | [] => rfl
  | p :: l => by
    rw [List.flatMap_cons, List.length_append, plsW_length l, List.length_cons]
    cases p <;> simp only [plW, List.length_cons, List.length_nil] <;> omega

/-- **The layout's blocks are those of a sequence of allocations.** -/
theorem layout_chain (L : LayoutRs) (h : Nat) : Chain h (layoutH h L) (layoutN h L) :=
  (bvec_chain _ _).append ((bvec_chain _ _).append ((bvec_chain _ _).append (chain_mkB (by rw [plsW_length]; omega))))

theorem layoutW_length (h : Nat) (L : LayoutRs) : (layoutW h L).length = 26 := by
  simp [layoutW, vecW]

theorem Chain.le : ∀ {l : List Blk} {h h' : Nat}, Chain h l h' → h ≤ h'
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, ⟨_, _, _, h⟩ => Nat.le_trans (by unfold bumpNext; omega) h.le

theorem Chain.mod : ∀ {l : List Blk} {h h' : Nat}, Chain h l h' → h % 16 = 0 → h' % 16 = 0
  | [], _, _, h, h0 => by cases h; exact h0
  | _ :: _, _, _, ⟨_, _, _, h⟩, _ => h.mod (by unfold bumpNext; omega)

/-- Each block is between the two bump values. -/
theorem Chain.at : ∀ {l : List Blk} {h h' : Nat}, Chain h l h' → ∀ b ∈ l, h + 16 ≤ b.1 ∧ b.1 + b.2.1 ≤ h' ∧ b.2.1 = 8 * b.2.2.length
  | _ :: _, _, _, ⟨a, _, c, h⟩, b, hb => by
    have hl := h.le
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨by omega, by unfold bumpNext at hl; omega, c⟩
    · have := h.at b hb
      refine ⟨?_, this.2⟩
      have := this.1
      unfold bumpNext at this
      omega

/-- The blocks are apart. -/
theorem Chain.apart : ∀ {l : List Blk} {h h' : Nat}, Chain h l h' → l.Pairwise fun a b ↦ a.1 + a.2.1 ≤ b.1
  | [], _, _, _ => .nil
  | _ :: _, _, _, ⟨a, _, _, h⟩ => .cons (fun b hb ↦ by
      have := (h.at b hb).1
      unfold bumpNext at this
      omega) h.apart

/-! ## The bound -/

theorem alloc_le (h n : Nat) : alloc h n ≤ h + n + 31 := by unfold alloc bumpNext; split <;> omega

mutual

theorem coordN_le : ∀ (c : Coord) (h : Nat), coordN h c ≤ h + coordR c
  | .sum cs, h => by
    have h1 := coordsN_le cs (alloc h (32 * cs.length))
    have h2 := alloc_le h (32 * cs.length)
    simp only [coordN, coordR]
    omega
  | .const _, _ | .col _, _ | .scaled _ _, _ | .prod _ _ _, _ | .index, _ | .pub _, _ => by simp only [coordN, coordR]; omega

theorem coordsN_le : ∀ (cs : List Coord) (h : Nat), coordsN h cs ≤ h + coordsR cs
  | [], _ => by simp only [coordsN, coordsR]; omega
  | c :: cs, h => by
    have h1 := coordsN_le cs (coordN h c)
    have h2 := coordN_le c h
    simp only [coordsN, coordsR]
    omega

end

theorem blocksN_le : ∀ (l : List Block) (h : Nat), blocksN h l ≤ h + blocksR l
  | [], _ => Nat.le_refl _
  | b :: l, h => by
    have h1 := blocksN_le l (blockN h b)
    have h2 := coordsN_le b.coords (alloc h (32 * b.coords.length))
    have h3 := alloc_le h (32 * b.coords.length)
    simp only [blocksN, blocksR, blockN] at *
    omega

theorem layoutN_le (L : LayoutRs) (h : Nat) : layoutN h L ≤ h + layoutR L := by
  have k : ∀ (l : List Block) h, bvecN h l ≤ h + (40 * l.length + 31 + blocksR l) := fun l h ↦ by
    have h1 := blocksN_le l (alloc h (40 * l.length))
    have h2 := alloc_le h (40 * l.length)
    unfold bvecN
    omega
  have h1 := k L.push h
  have h2 := k L.pull (bvecN h L.push)
  have h3 := k L.count (bvecN (bvecN h L.push) L.pull)
  have h4 := alloc_le (bvecN (bvecN (bvecN h L.push) L.pull) L.count) (24 * L.placements.length)
  unfold layoutN layoutR
  omega

/-! ## The memory -/

variable {d : DataMem}

theorem off_ofNat (a k : Nat) : off (BitVec.ofNat 64 a) k = BitVec.ofNat 64 (a + k) := (BitVec.ofNat_add _ _).symm

/-- The words of the second list are after those of the first. -/
theorem holds_split {a : Nat} {l l' : List Nat} (h : HoldsAt d (BitVec.ofNat 64 a) ((l ++ l').flatMap w)) :
    HoldsAt d (BitVec.ofNat 64 a) (l.flatMap w) ∧ HoldsAt d (BitVec.ofNat 64 (a + 8 * l.length)) (l'.flatMap w) := by
  rw [List.flatMap_append] at h
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · have := h (8 * l.length + i) (by rw [List.length_append, length_ws]; omega)
    rw [List.getElem_append_right (by rw [length_ws]; omega)] at this
    simp only [length_ws, Nat.add_sub_cancel_left] at this
    rw [← this, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem word_at {a : Nat} {l : List Nat} (h : HoldsAt d (BitVec.ofNat 64 a) (l.flatMap w)) (k : Nat) (hk : k < l.length) (hx : l[k] < 2 ^ 64) :
    UsizeAt d (BitVec.ofNat 64 (a + 8 * k)) l[k] := usz_ws h k _ hk (BitVec.ofNat_add _ _) rfl hx

theorem bytes_of {a : BitVec 64} {v : K} (h : UsizeAt d a v.lane.toNat) : BytesAt d a v.toBytes := by
  have := h.2
  rwa [show v.lane.toNat.toUInt64 = v.lane from UInt64.ofNat_toNat] at this

/-- **A `Vec`'s words**: the `Vec`, its buffer's address, and its block. -/
theorem vec_ok {a h size n : Nat} {ws : List Nat} (hw : HoldsAt d (BitVec.ofNat 64 a) ((vecW h size n).flatMap w)) (h0 : 0 < size) (h16 : h % 16 = 0) (hh : alloc h (size * n) < 2 ^ 63) :
    VecAt d (BitVec.ofNat 64 a) (BitVec.ofNat 64 (ptr h (size * n))) n ∧ bufOf d (BitVec.ofNat 64 a) = BitVec.ofNat 64 (ptr h (size * n)) ∧
      vecBuf d size (BitVec.ofNat 64 a) = (mkB h (size * n) ws).map toB := by
  have hp : ptr h (size * n) < 2 ^ 63 ∧ ptr h (size * n) ≠ 0 ∧ ptr h (size * n) % 8 = 0 := by
    unfold ptr
    unfold alloc bumpNext at hh
    split at hh <;> rename_i hz
    · rw [ite_eq_left hz]; decide
    · rw [ite_eq_right hz]; omega
  have hn : n < 2 ^ 63 := by
    have hnz : n ≤ size * n := Nat.le_mul_of_pos_left n h0
    unfold alloc bumpNext at hh
    split at hh <;> omega
  have u0 := word_at hw 0 (by decide : 0 < 3) (show n < 2 ^ 64 by omega)
  have u1 := word_at hw 1 (by decide : 1 < 3) (show ptr h (size * n) < 2 ^ 64 by omega)
  have u2 := word_at hw 2 (by decide : 2 < 3) (show n < 2 ^ 64 by omega)
  have e : (BitVec.ofNat 64 (ptr h (size * n))).toNat = ptr h (size * n) := by rw [BitVec.toNat_ofNat]; omega
  have f0 : fieldOf d (BitVec.ofNat 64 a) 0 = n := fieldOf_of_usizeAt (by rw [off_ofNat]; exact u0)
  have f1 : bufOf d (BitVec.ofNat 64 a) = BitVec.ofNat 64 (ptr h (size * n)) :=
    congrArg (BitVec.ofNat 64) (fieldOf_of_usizeAt (by rw [off_ofNat]; exact u1))
  refine ⟨⟨n, u0, ?_, ?_, Nat.le_refl _, hn, fun hz ↦ hp.2.1 (by rw [← e, hz]; rfl), by rw [e]; exact hp.2.2⟩, f1, ?_⟩
  · rw [e, off_ofNat]; exact u1
  · rw [off_ofNat]; exact u2
  · unfold vecBuf mkB
    rw [f0, f1]
    by_cases hz : n = 0
    · subst hz; rfl
    · have : size * n ≠ 0 := Nat.mul_ne_zero (by omega) hz
      simp only [hz, this, ↓reduceIte, ptr, List.map_cons, List.map_nil, toB]

theorem Holds.left {l l' : List Blk} (h : Holds d (l ++ l')) : Holds d l := fun b hb ↦ h b (List.mem_append_left _ hb)
theorem Holds.right {l l' : List Blk} (h : Holds d (l ++ l')) : Holds d l' := fun b hb ↦ h b (List.mem_append_right _ hb)

/-- The words of a buffer, where it has any. -/
theorem holds_buf {h n : Nat} {ws : List Nat} (hb : Holds d (mkB h n ws)) (hw : n = 8 * ws.length) : HoldsAt d (BitVec.ofNat 64 (ptr h n)) (ws.flatMap w) := by
  by_cases hz : n = 0
  · obtain rfl : ws = [] := List.length_eq_zero_iff.1 (by omega)
    exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  · have := hb (h + 16, n, ws) (by simp only [mkB, hz, ↓reduceIte, List.mem_singleton])
    simpa only [ptr, hz, ↓reduceIte] using this

theorem alloc_facts {h n : Nat} (h16 : h % 16 = 0) : h ≤ alloc h n ∧ alloc h n % 16 = 0 := by unfold alloc bumpNext; split <;> omega

private theorem sub_app {α β : Type} {f : α → β} {x y : List β} {a b : List α} (h1 : ∀ v ∈ x, v ∈ a.map f) (h2 : ∀ v ∈ y, v ∈ b.map f) : ∀ v ∈ y ++ x, v ∈ (a ++ b).map f := fun v hv ↦ by
  rw [List.map_append]
  exact (List.mem_append.1 hv).elim (fun h ↦ List.mem_append_right _ (h2 v h)) fun h ↦ List.mem_append_left _ (h1 v h)

mutual

theorem coord_ok : ∀ (c : Coord) (a h : Nat), HoldsAt d (BitVec.ofNat 64 a) ((coordW h c).flatMap w) → Holds d (coordH h c) → coordOk c = true → h % 16 = 0 → coordN h c < 2 ^ 63 →
    LCoordAt d (BitVec.ofNat 64 a) c ∧ ∀ b ∈ coordBlocks d (BitVec.ofNat 64 a) c, b ∈ (coordH h c).map toB
  | .const v, a, h, hw, _, _, _, _ => by
    simp only [LCoordAt, coordBlocks, off_ofNat]
    exact ⟨⟨word_at hw 0 (by decide : 0 < 4) (show 0 < 2 ^ 64 by decide), bytes_of (word_at hw 1 (by decide : 1 < 4) (UInt64.toNat_lt v.lane))⟩, fun _ h ↦ by cases h⟩
  | .col i, a, h, hw, _, ho, _, _ => by
    simp only [coordOk, decide_eq_true_eq] at ho
    simp only [LCoordAt, coordBlocks, off_ofNat]
    exact ⟨⟨word_at hw 0 (by decide : 0 < 4) (show 1 < 2 ^ 64 by decide), word_at hw 1 (by decide : 1 < 4) ho⟩, fun _ h ↦ by cases h⟩
  | .scaled i k, a, h, hw, _, ho, _, _ => by
    simp only [coordOk, decide_eq_true_eq] at ho
    simp only [LCoordAt, coordBlocks, off_ofNat]
    exact ⟨⟨word_at hw 0 (by decide : 0 < 4) (show 2 < 2 ^ 64 by decide), word_at hw 1 (by decide : 1 < 4) ho, bytes_of (word_at hw 2 (by decide : 2 < 4) (UInt64.toNat_lt k.lane))⟩, fun _ h ↦ by cases h⟩
  | .prod i j k, a, h, hw, _, ho, _, _ => by
    simp only [coordOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    simp only [LCoordAt, coordBlocks, off_ofNat]
    exact ⟨⟨word_at hw 0 (by decide : 0 < 4) (show 3 < 2 ^ 64 by decide), word_at hw 1 (by decide : 1 < 4) ho.1, word_at hw 2 (by decide : 2 < 4) ho.2,
      bytes_of (word_at hw 3 (by decide : 3 < 4) (UInt64.toNat_lt k.lane))⟩, fun _ h ↦ by cases h⟩
  | .index, a, h, hw, _, _, _, _ => by
    simp only [LCoordAt, coordBlocks]
    exact ⟨word_at hw 0 (by decide : 0 < 4) (show 4 < 2 ^ 64 by decide), fun _ h ↦ by cases h⟩
  | .pub s, a, h, hw, _, ho, _, _ => by
    simp only [coordOk, decide_eq_true_eq] at ho
    simp only [LCoordAt, coordBlocks, off_ofNat]
    exact ⟨⟨word_at hw 0 (by decide : 0 < 4) (show 5 < 2 ^ 64 by decide), word_at hw 1 (by decide : 1 < 4) ho⟩, fun _ h ↦ by cases h⟩
  | .sum cs, a, h, hw, hb, ho, h16, hN => by
    simp only [coordOk] at ho
    rw [coordN] at hN
    rw [coordH] at hb
    have hw : HoldsAt d (BitVec.ofNat 64 a) (([6] ++ vecW h 32 cs.length).flatMap w) := hw
    obtain ⟨h1, h2⟩ := holds_split hw
    have h2 : HoldsAt d (BitVec.ofNat 64 (a + 8)) ((vecW h 32 cs.length).flatMap w) := h2
    have al := alloc_facts (n := 32 * cs.length) h16
    have hle := (coords_chain cs (alloc h (32 * cs.length))).le
    obtain ⟨v1, v2, v3⟩ := vec_ok (ws := coordsW (alloc h (32 * cs.length)) cs) h2 (by decide) h16 (by omega)
    obtain ⟨c1, c2⟩ := coords_ok cs _ _ (holds_buf hb.left (by rw [coordsW_length]; omega)) hb.right ho al.2 hN
    simp only [LCoordAt, coordBlocks, coordH, off_ofNat]
    rw [v2, v3]
    exact ⟨⟨word_at h1 0 (by decide : 0 < 1) (show 6 < 2 ^ 64 by decide), _, v1, c1⟩, sub_app (fun _ h ↦ h) c2⟩

theorem coords_ok : ∀ (cs : List Coord) (p h : Nat), HoldsAt d (BitVec.ofNat 64 p) ((coordsW h cs).flatMap w) → Holds d (coordsH h cs) → coordsOk cs = true → h % 16 = 0 → coordsN h cs < 2 ^ 63 →
    LCoordsAt d (BitVec.ofNat 64 p) cs ∧ ∀ b ∈ coordsBlocks d (BitVec.ofNat 64 p) cs, b ∈ (coordsH h cs).map toB
  | [], p, h, _, _, _, _, _ => by simp only [LCoordsAt, coordsBlocks, true_and]; exact fun _ h ↦ by cases h
  | c :: cs, p, h, hw, hb, ho, h16, hN => by
    simp only [coordsOk, Bool.and_eq_true] at ho
    rw [coordsW] at hw
    rw [coordsH] at hb
    rw [coordsN] at hN
    obtain ⟨h1, h2⟩ := holds_split hw
    rw [coordW_length] at h2
    obtain ⟨a1, a2⟩ := coord_ok c p h h1 hb.left ho.1 h16 (Nat.lt_of_le_of_lt (coords_chain cs _).le hN)
    obtain ⟨b1, b2⟩ := coords_ok cs (p + 32) _ h2 hb.right ho.2 ((coord_chain c h).mod h16) hN
    simp only [LCoordsAt, coordsBlocks, coordsH, off_ofNat, List.map_append]
    exact ⟨⟨a1, b1⟩, fun v hv ↦ (List.mem_append.1 hv).elim (fun h ↦ List.mem_append_left _ (a2 v h)) fun h ↦ List.mem_append_right _ (b2 v h)⟩

end

theorem blocks_ok : ∀ (l : List Block) (p h : Nat), HoldsAt d (BitVec.ofNat 64 p) ((blocksW h l).flatMap w) → Holds d (blocksH h l) → blocksOk l = true → h % 16 = 0 → blocksN h l < 2 ^ 63 →
    (∀ i (h : i < l.length), (∃ q, VecAt d (off (BitVec.ofNat 64 p) (40 * i)) q l[i].coords.length ∧ LCoordsAt d q l[i].coords) ∧
      UsizeAt d (off (BitVec.ofNat 64 p) (40 * i + 24)) l[i].kappa ∧ UsizeAt d (off (BitVec.ofNat 64 p) (40 * i + 32)) l[i].rows) ∧
      ∀ b ∈ blocksBlocks d (BitVec.ofNat 64 p) l, b ∈ (blocksH h l).map toB
  | [], _, _, _, _, _, _, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ by cases h⟩
  | b :: l, p, h, hw, hb, ho, h16, hN => by
    simp only [blocksOk, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := ho
    rw [blocksW] at hw
    rw [blocksH] at hb
    rw [blocksN] at hN
    obtain ⟨h1, h2⟩ := holds_split hw
    have h2 : HoldsAt d (BitVec.ofNat 64 (p + 40)) ((blocksW (blockN h b) l).flatMap w) := h2
    obtain ⟨h3, h4⟩ := holds_split h1
    have h4 : HoldsAt d (BitVec.ofNat 64 (p + 24)) ([b.kappa, b.rows].flatMap w) := h4
    have al := alloc_facts (n := 32 * b.coords.length) h16
    have hle := (coords_chain b.coords (alloc h (32 * b.coords.length))).le
    have hlt : blockN h b < 2 ^ 63 := Nat.lt_of_le_of_lt (blocks_chain l _).le hN
    unfold blockN at hlt
    obtain ⟨v1, v2, v3⟩ := vec_ok (ws := coordsW (alloc h (32 * b.coords.length)) b.coords) h3 (by decide) h16 (by omega)
    obtain ⟨c1, c2⟩ := coords_ok b.coords _ _ (holds_buf hb.left.left (by rw [coordsW_length]; omega)) hb.left.right o1 al.2 hlt
    obtain ⟨r1, r2⟩ := blocks_ok l (p + 40) _ h2 hb.right o4 ((coords_chain b.coords _).mod al.2) hN
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero =>
        simp only [off_ofNat, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.getElem_cons_zero]
        exact ⟨⟨_, v1, c1⟩, word_at h4 0 (by decide : 0 < 2) o2, word_at h4 1 (by decide : 1 < 2) o3⟩
      | succ i =>
        have := r1 i (Nat.lt_of_succ_lt_succ hi)
        simp only [off_ofNat, List.getElem_cons_succ] at this ⊢
        rw [show p + 40 * (i + 1) = p + 40 + 40 * i by omega, show p + (40 * (i + 1) + 24) = p + 40 + (40 * i + 24) by omega,
          show p + (40 * (i + 1) + 32) = p + 40 + (40 * i + 32) by omega]
        exact this
    · simp only [blocksBlocks, coordsVecBlocks, off_ofNat, blocksH]
      rw [v2, v3, List.map_append]
      exact fun v hv ↦ (List.mem_append.1 hv).elim (fun h ↦ List.mem_append_left _ (sub_app (fun _ h ↦ h) c2 v h)) fun h ↦ List.mem_append_right _ (r2 v h)

theorem bvec_ok {l : List Block} {a h : Nat} (hw : HoldsAt d (BitVec.ofNat 64 a) ((vecW h 40 l.length).flatMap w)) (hb : Holds d (bvecH h l)) (ho : blocksOk l = true) (h16 : h % 16 = 0)
    (hN : bvecN h l < 2 ^ 63) : LBlocksVecAt d (BitVec.ofNat 64 a) l ∧ ∀ b ∈ blocksVecBlocks d (BitVec.ofNat 64 a) l, b ∈ (bvecH h l).map toB := by
  have al := alloc_facts (n := 40 * l.length) h16
  have hle := (blocks_chain l (alloc h (40 * l.length))).le
  unfold bvecN at hN
  unfold bvecH at hb ⊢
  obtain ⟨v1, v2, v3⟩ := vec_ok (ws := blocksW (alloc h (40 * l.length)) l) hw (by decide) h16 (by omega)
  obtain ⟨b1, b2⟩ := blocks_ok l _ _ (holds_buf hb.left (by rw [blocksW_length]; omega)) hb.right ho al.2 hN
  refine ⟨⟨_, v1, b1⟩, ?_⟩
  rw [blocksVecBlocks, v2, v3]
  exact sub_app (fun _ h ↦ h) b2

theorem pls_ok : ∀ (l : List (Option LeanVM.Protocol.Verifier.Placement)) (p : Nat), HoldsAt d (BitVec.ofNat 64 p) ((l.flatMap plW).flatMap w) →
    (l.all fun p ↦ (plW p).all fun x ↦ decide (x < 2 ^ 64)) = true → ∀ i (h : i < l.length), OptPlacementAt d (off (BitVec.ofNat 64 p) (24 * i)) l[i]
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: l, p, hw, ho, i, hi => by
    rw [List.all_cons, Bool.and_eq_true] at ho
    rw [List.flatMap_cons] at hw
    obtain ⟨h1, h2⟩ := holds_split hw
    have h2 : HoldsAt d (BitVec.ofNat 64 (p + 24)) ((l.flatMap plW).flatMap w) := by cases x <;> exact h2
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.getElem_cons_zero, off_ofNat, Nat.add_zero]
      cases x with
      | none => exact word_at h1 0 (by decide : 0 < 3) (show 0 < 2 ^ 64 by decide)
      | some x =>
        simp only [plW, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq] at ho
        simp only [OptPlacementAt, off_ofNat]
        exact ⟨word_at h1 0 (by decide : 0 < 3) (show 1 < 2 ^ 64 by decide), word_at h1 1 (by decide : 1 < 3) ho.1.2.1, word_at h1 2 (by decide : 2 < 3) ho.1.2.2.1⟩
    | succ i =>
      have := pls_ok l (p + 24) h2 ho.2 i (Nat.lt_of_succ_lt_succ hi)
      rw [off_ofNat] at this ⊢
      rw [show p + 24 * (i + 1) = p + 24 + 24 * i by omega]
      exact this

theorem words6_ok {a : Nat} {v : Vector Nat 6} (hw : HoldsAt d (BitVec.ofNat 64 a) (v.toList.flatMap w)) (ho : ∀ x ∈ v.toList, x < 2 ^ 64) : Words6At d (BitVec.ofNat 64 a) v := fun i hi ↦ by
  have hl : i < v.toList.length := by rw [Vector.length_toList]; exact hi
  have := word_at hw i hl (ho _ (List.getElem_mem hl))
  rwa [Vector.getElem_toList, ← off_ofNat] at this

/-- **A memory with the words of `layoutW` and `layoutH` holds the layout**, and the blocks that its drop frees are among `layoutH`'s. -/
theorem layout_ok {L : LayoutRs} {a h : Nat} (hw : HoldsAt d (BitVec.ofNat 64 a) ((layoutW h L).flatMap w)) (hb : Holds d (layoutH h L)) (ho : LayoutSmall L = true) (h16 : h % 16 = 0)
    (hN : layoutN h L < 2 ^ 63) : LayoutAt d (BitVec.ofNat 64 a) L ∧ ∀ b ∈ layoutBlocks L d (BitVec.ofNat 64 a), b ∈ (layoutH h L).map toB := by
  simp only [LayoutSmall, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ho
  have o7 : ∀ x ∈ L.taus.toList ++ L.rows.toList, x < 2 ^ 64 := fun x hx ↦ of_decide_eq_true (List.all_eq_true.1 o7 x hx)
  unfold layoutW at hw
  unfold layoutH at hb ⊢
  unfold layoutN at hN
  have c1 := bvec_chain L.push h
  have c2 := bvec_chain L.pull (bvecN h L.push)
  have c3 := bvec_chain L.count (bvecN (bvecN h L.push) L.pull)
  have m1 := c1.mod h16
  have m2 := c2.mod m1
  have m3 := c3.mod m2
  have l2 := c2.le
  have l3 := c3.le
  have l4 := (alloc_facts (n := 24 * L.placements.length) m3).1
  obtain ⟨w1, hw⟩ := holds_split hw
  obtain ⟨w2, hw⟩ := holds_split hw
  obtain ⟨w3, hw⟩ := holds_split hw
  obtain ⟨w4, hw⟩ := holds_split hw
  obtain ⟨w5, hw⟩ := holds_split hw
  obtain ⟨w6, w7⟩ := holds_split hw
  rw [Vector.length_toList] at w7
  simp only [vecW, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at w2 w3 w4 w5 w6 w7
  obtain ⟨p1, p2⟩ := bvec_ok w1 hb.left o1 h16 (by omega)
  obtain ⟨q1, q2⟩ := bvec_ok w2 hb.right.left o2 m1 (by omega)
  obtain ⟨r1, r2⟩ := bvec_ok w3 hb.right.right.left o3 m2 (by omega)
  obtain ⟨v1, -, v3⟩ := vec_ok (ws := L.placements.flatMap plW) w4 (by decide) m3 hN
  refine ⟨⟨p1, by rw [off_ofNat]; exact q1, by rw [off_ofNat]; exact r1,
    ⟨_, by rw [off_ofNat]; exact v1, pls_ok _ _ (holds_buf hb.right.right.right (by rw [plsW_length]; omega)) o4⟩, by rw [off_ofNat]; exact word_at w5 0 (by decide : 0 < 2) o5,
    by rw [off_ofNat]; exact word_at w5 1 (by decide : 1 < 2) o6, by rw [off_ofNat]; exact words6_ok w6 fun x hx ↦ o7 x (List.mem_append_left _ hx),
    by rw [off_ofNat]; exact words6_ok w7 fun x hx ↦ o7 x (List.mem_append_right _ hx)⟩, fun b hx ↦ ?_⟩
  simp only [layoutBlocks, off_ofNat] at hx
  rw [v3] at hx
  simp only [List.map_append]
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (p2 b hx)
      · exact List.mem_append_right _ (List.mem_append_left _ (q2 b hx))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (r2 b hx)))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx))

end

#guard_axioms layout_ok

end ProverAsm.Witness.LayoutHeap
