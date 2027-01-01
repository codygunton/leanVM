module

public import ProverAsm.Contract.Bus.LayoutDrop
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Witness.LayoutBuild
public import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy

/-!
# A `Layout` in a heap

For a state that holds a layout of the model in memory, with the blocks that its drop frees.

- `heapOf h L`: the heap blocks of the layout `L`, one after the other from the bump value `h` of the witness's library (`bumpNext`), each
  with its words; `headOf h L`: the 26 words of the `Layout` itself.
- `layoutB`: a check that a list of blocks with their words holds `L` at an address, and `blksOf`: the blocks that `layoutBlocks` then names.
- `layoutAt_of_check`, `layoutBlocks_of_check`: what the check gives, in each memory that holds the words.
-/

namespace ProverAsm.Witness.LayoutHeap

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime.LibcWitness (bumpNext)
open ProverAsm.Model.Layout ProverAsm.Model.End ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (usz_ws)
open XmssAsm.Witness (HoldsAt)

@[expose] public section

/-- A block: its address, its bytes' number, its words. -/
abbrev Blk := Nat × Nat × List Nat

/-- The word at `a`. -/
def rd : List Blk → Nat → Option Nat
  | [], _ => none
  | b :: bs, a => if b.1 ≤ a ∧ a < b.1 + b.2.1 then (if (a - b.1) % 8 = 0 then b.2.2[(a - b.1) / 8]? else none) else rd bs a

/-- The word at `a` is `v`. -/
def u (bs : List Blk) (a v : Nat) : Bool := rd bs a == some v

/-- The word at `a`, `0` if there is none. -/
def rd0 (bs : List Blk) (a : Nat) : Nat := (rd bs a).getD 0

/-! ## The check -/

/-- A `Vec` at `a` of `n` elements. -/
def vecB (bs : List Blk) (a n : Nat) : Bool :=
  (rd bs a).isSome && (rd bs (a + 8)).isSome && u bs (a + 16) n && decide (n ≤ rd0 bs a ∧ rd0 bs a < 2 ^ 63 ∧ rd0 bs (a + 8) ≠ 0 ∧ rd0 bs (a + 8) % 8 = 0)

/-- The `Vec`'s buffer at `a`, elements of `size` bytes. -/
def vecBlk (bs : List Blk) (size a : Nat) : List (Nat × Nat) := if rd0 bs a = 0 then [] else [(rd0 bs (a + 8), size * rd0 bs a)]

mutual

/-- The `Coord` at `a` is `c`. -/
def coordB (bs : List Blk) : Nat → Coord → Bool
  | a, .const v => u bs a 0 && u bs (a + 8) v.lane.toNat
  | a, .col i => u bs a 1 && u bs (a + 8) i
  | a, .scaled i k => u bs a 2 && u bs (a + 8) i && u bs (a + 16) k.lane.toNat
  | a, .prod i j k => u bs a 3 && u bs (a + 8) i && u bs (a + 16) j && u bs (a + 24) k.lane.toNat
  | a, .index => u bs a 4
  | a, .pub s => u bs a 5 && u bs (a + 8) s
  | a, .sum cs => u bs a 6 && vecB bs (a + 8) cs.length && coordsB bs (rd0 bs (a + 16)) cs

/-- The `Coord`s from `p` are `cs`. -/
def coordsB (bs : List Blk) : Nat → List Coord → Bool
  | _, [] => true
  | p, c :: cs => coordB bs p c && coordsB bs (p + 32) cs

end

mutual

/-- The heap blocks of the `Coord` at `a`. -/
def coordBlks (bs : List Blk) : Nat → Coord → List (Nat × Nat)
  | a, .sum cs => coordsBlks bs (rd0 bs (a + 16)) cs ++ vecBlk bs 32 (a + 8)
  | _, _ => []

/-- Those of the `Coord`s from `p`. -/
def coordsBlks (bs : List Blk) : Nat → List Coord → List (Nat × Nat)
  | _, [] => []
  | p, c :: cs => coordBlks bs p c ++ coordsBlks bs (p + 32) cs

end

/-- The `Block`s from `p` are `l`. -/
def blocksB (bs : List Blk) : Nat → List Block → Bool
  | _, [] => true
  | p, b :: l => vecB bs p b.coords.length && coordsB bs (rd0 bs (p + 8)) b.coords && u bs (p + 24) b.kappa && u bs (p + 32) b.rows && blocksB bs (p + 40) l

/-- The heap blocks of the `Block`s from `p`. -/
def blocksBlks (bs : List Blk) : Nat → List Block → List (Nat × Nat)
  | _, [] => []
  | p, b :: l => coordsBlks bs (rd0 bs (p + 8)) b.coords ++ vecBlk bs 32 p ++ blocksBlks bs (p + 40) l

/-- The `Vec<Block>` at `a` holds `l`. -/
def blocksVecB (bs : List Blk) (a : Nat) (l : List Block) : Bool := vecB bs a l.length && blocksB bs (rd0 bs (a + 8)) l

/-- The `Option<Placement>`s from `p`. -/
def plsB (bs : List Blk) : Nat → List (Option LeanVM.Protocol.Verifier.Placement) → Bool
  | _, [] => true
  | p, none :: l => u bs p 0 && plsB bs (p + 24) l
  | p, some x :: l => u bs p 1 && u bs (p + 8) x.variableCount && u bs (p + 16) x.index && plsB bs (p + 24) l

/-- **The `Layout` at `a` is `L`.** -/
def layoutB (bs : List Blk) (a : Nat) (L : LayoutRs) : Bool :=
  blocksVecB bs a L.push && blocksVecB bs (a + 24) L.pull && blocksVecB bs (a + 48) L.count && vecB bs (a + 72) L.placements.length &&
    plsB bs (rd0 bs (a + 80)) L.placements && u bs (a + 96) L.shape.mu && u bs (a + 104) L.shape.nLanes &&
    (List.range 6).all (fun i ↦ u bs (a + 112 + 8 * i) (L.taus.toList.getD i 0) && u bs (a + 160 + 8 * i) (L.rows.toList.getD i 0))

/-- **The heap blocks of the `Layout` at `a`**, in the order of its drop. -/
def blksOf (bs : List Blk) (a : Nat) (L : LayoutRs) : List (Nat × Nat) :=
  (blocksBlks bs (rd0 bs (a + 8)) L.push ++ vecBlk bs 40 a) ++ (blocksBlks bs (rd0 bs (a + 32)) L.pull ++ vecBlk bs 40 (a + 24)) ++
    (blocksBlks bs (rd0 bs (a + 56)) L.count ++ vecBlk bs 40 (a + 48)) ++ vecBlk bs 24 (a + 72)

/-! ## The blocks of a layout -/

mutual

/-- The four words of `c` and the blocks of its children, from the bump value `h`. -/
def coordW : Nat → Coord → List Nat × List Blk × Nat
  | h, .const v => ([0, v.lane.toNat, 0, 0], [], h)
  | h, .col i => ([1, i, 0, 0], [], h)
  | h, .scaled i k => ([2, i, k.lane.toNat, 0], [], h)
  | h, .prod i j k => ([3, i, j, k.lane.toNat], [], h)
  | h, .index => ([4, 0, 0, 0], [], h)
  | h, .pub s => ([5, s, 0, 0], [], h)
  | h, .sum cs =>
    let (ws, bl, h') := coordsW (bumpNext h (32 * cs.length)) cs
    ([6, cs.length, h + 16, cs.length], (h + 16, 32 * cs.length, ws) :: bl, h')

/-- The words of `cs` and the blocks of their children. -/
def coordsW : Nat → List Coord → List Nat × List Blk × Nat
  | h, [] => ([], [], h)
  | h, c :: cs => let (w1, b1, h1) := coordW h c; let (w2, b2, h2) := coordsW h1 cs; (w1 ++ w2, b1 ++ b2, h2)

end

/-- The five words of each `Block`, the blocks of its `Coord`s. -/
def blocksW : Nat → List Block → List Nat × List Blk × Nat
  | h, [] => ([], [], h)
  | h, b :: l =>
    let n := b.coords.length
    let (ws, bl, h1) := coordsW (bumpNext h (32 * n)) b.coords
    let (w2, b2, h2) := blocksW h1 l
    ([n, h + 16, n, b.kappa, b.rows] ++ w2, (h + 16, 32 * n, ws) :: bl ++ b2, h2)

/-- A `Vec<Block>`'s three words and its blocks. -/
def blocksVecW (h : Nat) (l : List Block) : List Nat × List Blk × Nat :=
  let (ws, bl, h1) := blocksW (bumpNext h (40 * l.length)) l
  ([l.length, h + 16, l.length], (h + 16, 40 * l.length, ws) :: bl, h1)

/-- The three words of each placement. -/
def plsW (l : List (Option LeanVM.Protocol.Verifier.Placement)) : List Nat := l.flatMap fun
  | none => [0, 0, 0]
  | some x => [1, x.variableCount, x.index]

/-- The layout's 26 words, its heap blocks and the bump value after them. -/
def layoutW (h : Nat) (L : LayoutRs) : List Nat × List Blk × Nat :=
  let (w1, b1, h1) := blocksVecW h L.push
  let (w2, b2, h2) := blocksVecW h1 L.pull
  let (w3, b3, h3) := blocksVecW h2 L.count
  let n := L.placements.length
  (w1 ++ w2 ++ w3 ++ [n, h3 + 16, n, L.shape.mu, L.shape.nLanes] ++ L.taus.toList ++ L.rows.toList, b1 ++ b2 ++ b3 ++ [(h3 + 16, 24 * n, plsW L.placements)], bumpNext h3 (24 * n))

/-- **The layout's heap blocks**, from the bump value `h`. -/
def heapOf (h : Nat) (L : LayoutRs) : List Blk := (layoutW h L).2.1

/-- **The layout's own 26 words**, with the heap blocks from `h`. -/
def headOf (h : Nat) (L : LayoutRs) : List Nat := (layoutW h L).1

/-- The bump value after the layout's heap blocks. -/
def nextOf (h : Nat) (L : LayoutRs) : Nat := (layoutW h L).2.2

/-- **A memory with the words of the blocks.** -/
def Holds (d : DataMem) (bs : List Blk) : Prop := ∀ b ∈ bs, HoldsAt d (BitVec.ofNat 64 b.1) (b.2.2.flatMap w)

/-- Each word is one of 64 bits. -/
def Small (bs : List Blk) : Prop := ∀ b ∈ bs, ∀ x ∈ b.2.2, x < 2 ^ 64

end

public section

variable {d : DataMem} {bs : List Blk}

theorem rd_usz : ∀ {bs : List Blk} {a v : Nat}, Holds d bs → Small bs → rd bs a = some v → UsizeAt d (BitVec.ofNat 64 a) v
  | [], _, _, _, _, h => by cases h
  | b :: bs, a, v, hd, hs, h => by
    unfold rd at h
    split at h
    · rename_i hc
      split at h
      · rename_i hm
        obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.1 h
        refine usz_ws (hd b List.mem_cons_self) ((a - b.1) / 8) v hk ?_ hv (hv ▸ hs b List.mem_cons_self _ (List.getElem_mem hk))
        rw [← BitVec.ofNat_add]
        congr 1
        omega
      · cases h
    · exact rd_usz (fun b hb ↦ hd b (List.mem_cons_of_mem _ hb)) (fun b hb ↦ hs b (List.mem_cons_of_mem _ hb)) h

variable (hd : Holds d bs) (hs : Small bs)
include hd hs

theorem u_usz {a v : Nat} (h : u bs a v = true) : UsizeAt d (BitVec.ofNat 64 a) v := rd_usz hd hs (by simpa [u] using h)

theorem rd0_usz {a : Nat} (h : (rd bs a).isSome = true) : UsizeAt d (BitVec.ofNat 64 a) (rd0 bs a) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  rw [rd0, hv]
  exact rd_usz hd hs hv

omit hd hs in
theorem off_ofNat (a k : Nat) : off (BitVec.ofNat 64 a) k = BitVec.ofNat 64 (a + k) := (BitVec.ofNat_add _ _ _).symm

omit hd hs in
theorem field_usz {a n : Nat} (h : UsizeAt d (BitVec.ofNat 64 a) n) : wordOf d (BitVec.ofNat 64 a) 8 = n := by
  have := (ProverAsm.Statement.Commit.X64.wordAt_usize.2 h).2
  exact this

end

end ProverAsm.Witness.LayoutHeap
