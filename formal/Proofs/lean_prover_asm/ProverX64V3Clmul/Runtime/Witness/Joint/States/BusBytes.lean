module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusHonest
public import ProverAsm.Witness.BusEntry
import ProverAsm.Heavy

/-!
# The bus's inputs in memory

For a witness of the run of `BusHonest.lean`: the bytes of the three sides' blocks, of the columns, of the bytecode, of the owners and of the spans, each in a region of fixed size, with zeros after them (`inB`). `inputs_at`: each
memory with these bytes holds `prove_balance`'s inputs. The bytes are functions of the witness, and no proof evaluates them.

`esB` has besides them the stack arguments and a `ProverState` of zeros; its regions are in the free bytes of the two-thread state (`es_area`).
-/

namespace ProverAsm.Witness.BusTwo

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open ProverAsm.Witness.BusEntry (hdr HdrOk blkBytes coordBytes length_w length_hdr length_coordBytes length_K coordAt_of coordsAt_of blockAt_of vecAt_of holdsAt_append)
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LayoutBuild (usz_ws length_ws)
open ProverAsm.Witness.LayoutHeap (off_ofNat)
open XmssAsm.Witness (HoldsAt)

@[expose] public section

/-! ## The bytes -/

/-- `bs`, then zeros up to `n` bytes. -/
def pad (n : Nat) (bs : List UInt8) : List UInt8 := bs ++ List.replicate (n - bs.length) 0

/-- `f 0`, `f 1`, and so on, `n` of them. -/
def chunks (n : Nat) (f : Nat → List UInt8) : List UInt8 := (List.range n).flatMap f

/-- Where things are: side `s`'s blocks; the coordinates of its block `i`; the terms of that block's coordinate `j`; the owners of side `s`; column `i`. -/
def hdrA (s : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20210000 + 0x1000 * s)
def coordA (s i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x21000000 + 0x1000000 * s + 0x20000 * i)
def atomA (s i j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x21000000 + 0x1000000 * s + 0x20000 * i + 0x10000 + 0x1000 * j)
def ownA (s : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20215000 + 0x1000 * s)
def colA (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x24000000 + 0x40000 * i)

/-- A coordinate's 32 bytes, a sum's terms at `p`. -/
def cBytes (p : BitVec 64) : Coord → List UInt8
  | .sum cs => w 6 ++ hdr cs.length p cs.length
  | c => coordBytes c

/-- A sum's terms. -/
def atoms : Coord → List Coord
  | .sum cs => cs
  | _ => []

/-- Side `s`'s blocks. -/
def sideHdr (s : Nat) (bs : List Block) : List UInt8 := pad 0x1000 (chunks bs.length fun i ↦ blkBytes (coordA s i) (bs.getD i default))

/-- The coordinates of block `i`, then the terms of each. -/
def blockData (s i : Nat) (b : Block) : List UInt8 :=
  pad 0x10000 (chunks b.coords.length fun j ↦ cBytes (atomA s i j) (b.coords.getD j default)) ++
    chunks 16 fun j ↦ pad 0x1000 ((atoms (b.coords.getD j default)).flatMap coordBytes)

/-- Those of all blocks of side `s`. -/
def sideData (s : Nat) (bs : List Block) : List UInt8 := chunks 128 fun i ↦ blockData s i (bs.getD i default)

/-- The columns' slices, and their words. -/
def colsHdr (cols : List (List K)) : List UInt8 := pad 0x1000 (chunks cols.length fun i ↦ w (colA i).toNat ++ w (cols.getD i []).length)
def colsData (cols : List (List K)) : List UInt8 := chunks 256 fun i ↦ pad 0x40000 ((cols.getD i []).flatMap K.toBytes)

/-- An owner's 24 bytes. -/
def optBytes : Option (Nat × Nat) → List UInt8
  | none => w 0 ++ List.replicate 16 0
  | some (x, y) => w 1 ++ w x ++ w y

/-- The owners' three `Vec`s, and one side's. -/
def ownHdr (os : List (List (Option (Nat × Nat)))) : List UInt8 := chunks 3 fun s ↦ hdr (os.getD s []).length (ownA s) (os.getD s []).length
def ownData (l : List (Option (Nat × Nat))) : List UInt8 := pad 0x1000 (chunks l.length fun b ↦ optBytes (l.getD b none))

/-- The spans' words. -/
def spanWs : List Nat := tableSpans.flatMap fun p ↦ [p.1, p.2]

/-- **The inputs of the call**: regions with their bytes. -/
def inB (W : Witness) : List Ent := [
  (0x20210000#64, 0x1000, sideHdr 0 (sidesOf W.layout).1), (0x20211000#64, 0x1000, sideHdr 1 (sidesOf W.layout).2.1), (0x20212000#64, 0x1000, sideHdr 2 (sidesOf W.layout).2.2),
  (0x20214000#64, 72, ownHdr (ownersOfLayout W.layout)), (0x20215000#64, 0x1000, ownData ((ownersOfLayout W.layout).getD 0 [])),
  (0x20216000#64, 0x1000, ownData ((ownersOfLayout W.layout).getD 1 [])), (0x20217000#64, 0x1000, ownData ((ownersOfLayout W.layout).getD 2 [])),
  (0x20218000#64, 96, spanWs.flatMap w), (0x20219000#64, 0x1000, colsHdr (W.cols.toList.map (·.toList))), (0x2021A000#64, 256, W.layout.bytecode.flatMap K.toBytes),
  (0x21000000#64, 0x1000000, sideData 0 (sidesOf W.layout).1), (0x22000000#64, 0x1000000, sideData 1 (sidesOf W.layout).2.1), (0x23000000#64, 0x1000000, sideData 2 (sidesOf W.layout).2.2),
  (0x24000000#64, 0x4000000, colsData (W.cols.toList.map (·.toList)))]

/-- Their places. -/
def inRegs : List (BitVec 64 × Nat) := [
  (0x20210000#64, 0x1000), (0x20211000#64, 0x1000), (0x20212000#64, 0x1000), (0x20214000#64, 72), (0x20215000#64, 0x1000), (0x20216000#64, 0x1000), (0x20217000#64, 0x1000),
  (0x20218000#64, 96), (0x20219000#64, 0x1000), (0x2021A000#64, 256), (0x21000000#64, 0x1000000), (0x22000000#64, 0x1000000), (0x23000000#64, 0x1000000), (0x24000000#64, 0x4000000)]

/-- The return address and the eight stack arguments. -/
def stackWs (W : Witness) : List Nat := [0, (sidesOf W.layout).2.2.length, 0x20219000, 210, 0x2021A000, 32, 0x20214000, 0x20218000, 0x20202000]

/-- **The call's data.** -/
def esB (W : Witness) : List Ent := (0x20200008#64, 72, (stackWs W).flatMap w) :: (0x20202000#64, 288, List.replicate 288 0) :: inB W

end

public section

/-! ## Pieces of bytes -/

variable {d : DataMem} {a p : BitVec 64} {bs : List UInt8} {n s : Nat} {f : Nat → List UInt8}

theorem pad_len (h : bs.length ≤ n) : (pad n bs).length = n := by
  unfold pad
  rw [List.length_append, List.length_replicate]
  omega

theorem pad_at (h : HoldsAt d a (pad n bs)) : HoldsAt d a bs := (holdsAt_append h).1

theorem chunks_succ (n : Nat) (f : Nat → List UInt8) : chunks (n + 1) f = chunks n f ++ f n := by
  unfold chunks
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem chunks_len : ∀ n, (∀ i < n, (f i).length = s) → (chunks n f).length = s * n
  | 0, _ => rfl
  | n + 1, h => by rw [chunks_succ, List.length_append, chunks_len n fun i hi ↦ h i (by omega), h n (by omega), Nat.mul_succ]

theorem chunks_at : ∀ n, (∀ i < n, (f i).length = s) → HoldsAt d a (chunks n f) → ∀ i < n, HoldsAt d (off a (s * i)) (f i)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, hh, i, hi => by
    rw [chunks_succ] at hh
    obtain ⟨h1, h2⟩ := holdsAt_append hh
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact chunks_at n (fun i hi ↦ h i (by omega)) h1 i hi
    · rwa [chunks_len i fun j hj ↦ h j (by omega)] at h2

/-! ## The blocks -/

theorem atom_coord {c : Coord} (h : atomOk c = true) : BusEntry.coordOk c = true := by
  cases c <;> simp_all [atomOk, BusEntry.coordOk]

theorem length_cBytes (p : BitVec 64) (c : Coord) : (cBytes p c).length = 32 := by
  cases c with
  | sum cs => simp only [cBytes, List.length_append, length_w, length_hdr]
  | _ => simp only [cBytes, length_coordBytes]

theorem atoms_len {c : Coord} (h : flatOk c = true) : ((atoms c).flatMap coordBytes).length ≤ 0x1000 := by
  have hl : ∀ cs : List Coord, (cs.flatMap coordBytes).length = 32 * cs.length := fun cs ↦ by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.flatMap_cons, List.length_append, length_coordBytes, ih, List.length_cons]; omega
  rw [hl]
  cases c with
  | sum cs =>
    simp only [flatOk, Bool.and_eq_true, decide_eq_true_eq] at h
    show 32 * cs.length ≤ _
    omega
  | _ => simp only [atoms, List.length_nil, Nat.mul_zero, Nat.zero_le]

/-- A coordinate, its terms at `p`. -/
theorem coord_at {c : Coord} (hc : flatOk c = true) (hp : p ≠ 0 ∧ p.toNat % 8 = 0 ∧ p.toNat + 0x1000 ≤ 2 ^ 64) (h : HoldsAt d a (cBytes p c))
    (h' : HoldsAt d p ((atoms c).flatMap coordBytes)) : CoordAt d a c := by
  cases c with
  | sum cs =>
    simp only [flatOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨g1, g2⟩ := holdsAt_append (show HoldsAt d a (w 6 ++ hdr cs.length p cs.length) from h)
    rw [length_w] at g2
    simp only [CoordAt]
    exact ⟨⟨by decide, g1⟩, p, (vecAt_of g2 ⟨Nat.le_refl _, by omega, hp.1, hp.2.1⟩).1, by unfold NoWrap; omega, coordsAt_of cs (fun c hc' ↦ atom_coord (hc.1 c hc')) h'⟩
  | _ => exact coordAt_of (atom_coord hc) h

theorem coords_of : ∀ (cs : List Coord) (p : BitVec 64), (∀ j (h : j < cs.length), CoordAt d (off p (32 * j)) cs[j]) → CoordsAt d p cs
  | [], _, _ => by simp only [CoordsAt]
  | c :: cs, p, h => by
    simp only [CoordsAt]
    refine ⟨?_, coords_of cs (off p 32) fun j hj ↦ ?_⟩
    · have := h 0 (Nat.succ_pos _)
      rwa [Nat.mul_zero, show off p 0 = p from BitVec.add_zero p] at this
    · have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show off p (32 * (j + 1)) = off (off p 32) (32 * j) by
        unfold off
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]] at this

theorem flat_getD {cs : List Coord} (h : ∀ c ∈ cs, flatOk c = true) (j : Nat) : flatOk (cs.getD j default) = true := by
  rcases Nat.lt_or_ge j cs.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; rfl

/-- A block's conditions, those of the block of no coordinate among them. -/
theorem block_getD {bs : List Block} (h : sideOk bs = true) (i : Nat) :
    (bs.getD i default).coords.length ≤ 16 ∧ (bs.getD i default).kappa ≤ 30 ∧ (bs.getD i default).rows < 2 ^ 64 ∧ ∀ c ∈ (bs.getD i default).coords, flatOk c = true := by
  rcases Nat.lt_or_ge i bs.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact (sideOk_mem h).2 _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by decide, fun c hc ↦ absurd hc List.not_mem_nil⟩

theorem length_blk (p : BitVec 64) (b : Block) : (blkBytes p b).length = 40 := by
  simp [blkBytes, length_w, length_hdr]

theorem sideHdr_len {bs : List Block} (h : sideOk bs = true) : (sideHdr s bs).length = 0x1000 :=
  pad_len (by rw [chunks_len (s := 40) _ fun i _ ↦ length_blk _ _]; have := (sideOk_mem h).1; omega)

theorem coords_len {bs : List Block} (h : sideOk bs = true) (i : Nat) :
    (chunks (bs.getD i default).coords.length fun j ↦ cBytes (atomA s i j) ((bs.getD i default).coords.getD j default)).length ≤ 0x10000 := by
  rw [chunks_len (s := 32) _ fun j _ ↦ length_cBytes _ _]
  have := (block_getD h i).1
  omega

theorem blockData_len {bs : List Block} (h : sideOk bs = true) (i : Nat) : (blockData s i (bs.getD i default)).length = 0x20000 := by
  unfold blockData
  rw [List.length_append, pad_len (coords_len h i), chunks_len (s := 0x1000) _ fun j _ ↦ pad_len (atoms_len (flat_getD (block_getD h i).2.2.2 j))]

theorem sideData_len {bs : List Block} (h : sideOk bs = true) : (sideData s bs).length = 0x1000000 := by
  unfold sideData
  rw [chunks_len (s := 0x20000) _ fun i _ ↦ blockData_len h i]

/-- **A side's blocks are in memory.** -/
theorem blocks_at {bs : List Block} (hs : s < 3) (h : sideOk bs = true) (h1 : HoldsAt d (hdrA s) (sideHdr s bs))
    (h2 : HoldsAt d (BitVec.ofNat 64 (0x21000000 + 0x1000000 * s)) (sideData s bs)) : BlocksAt d (hdrA s) bs := fun i hi ↦ by
  have hn := (sideOk_mem h).1
  obtain ⟨g1, g2, g3, g4⟩ := block_getD h i
  have hb := chunks_at (s := 40) _ (fun i _ ↦ length_blk _ _) (pad_at h1) i hi
  have hd := chunks_at (s := 0x20000) 128 (fun i _ ↦ blockData_len h i) h2 i (by omega)
  rw [off_ofNat] at hd
  obtain ⟨d1, d2⟩ := holdsAt_append (show HoldsAt d _ (pad 0x10000 _ ++ _) from hd)
  rw [pad_len (coords_len h i), ← BitVec.ofNat_add] at d2
  have d1 := chunks_at (s := 32) _ (fun j _ ↦ length_cBytes _ _) (pad_at d1)
  have d2 := chunks_at (s := 0x1000) 16 (fun j _ ↦ pad_len (atoms_len (flat_getD g4 j))) d2
  have e : (coordA s i).toNat = 0x21000000 + 0x1000000 * s + 0x20000 * i := by unfold coordA; rw [BitVec.toNat_ofNat]; omega
  have key := blockAt_of hb ⟨Nat.le_refl _, by omega, fun h0 ↦ by rw [h0] at e; simp at e; omega, by omega⟩ (by unfold NoWrap; omega) (coords_of _ _ fun j hj ↦ ?_) (by omega) g3
  · rwa [List.getD_eq_getElem _ _ hi] at key
  have t := d2 j (by omega)
  rw [off_ofNat] at t
  have e' : (atomA s i j).toNat = 0x21000000 + 0x1000000 * s + 0x20000 * i + 0x10000 + 0x1000 * j := by unfold atomA; rw [BitVec.toNat_ofNat]; omega
  have := coord_at (flat_getD g4 j) ⟨fun h0 ↦ by rw [h0] at e'; simp at e'; omega, by omega, by omega⟩ (d1 j hj) (pad_at t)
  rwa [List.getD_eq_getElem _ _ hj] at this

/-! ## The columns -/

theorem length_ks (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := ProverAsm.Contract.Commit.length_flatMap_toBytes l

theorem col_getD {cols : List (List K)} (h : ∀ c ∈ cols, c.length ≤ 2 ^ 15) (i : Nat) : (cols.getD i []).length ≤ 2 ^ 15 := by
  rcases Nat.lt_or_ge i cols.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; exact Nat.zero_le _

theorem colsHdr_len {cols : List (List K)} (h : cols.length = 210) : (colsHdr cols).length = 0x1000 :=
  pad_len (by rw [chunks_len (s := 16) _ fun i _ ↦ by rw [List.length_append, length_w, length_w]]; omega)

theorem colsData_len {cols : List (List K)} (h : ∀ c ∈ cols, c.length ≤ 2 ^ 15) : (colsData cols).length = 0x4000000 := by
  unfold colsData
  rw [chunks_len (s := 0x40000) _ fun i _ ↦ pad_len (by rw [length_ks]; have := col_getD h i; omega)]

/-- **The columns are in memory.** -/
theorem cols_at {cols : List (List K)} (h : cols.length = 210) (hl : ∀ c ∈ cols, c.length ≤ 2 ^ 15) (h1 : HoldsAt d 0x20219000#64 (colsHdr cols)) (h2 : HoldsAt d 0x24000000#64 (colsData cols)) :
    ColsAt d 0x20219000#64 ((List.range 210).map colA) cols := by
  refine ⟨by rw [h]; unfold NoWrap; decide, by rw [List.length_map, List.length_range, h], fun i hi ↦ ?_⟩
  have hi' : i < 210 := by omega
  have hc := col_getD hl i
  have g1 := chunks_at (s := 16) _ (fun i _ ↦ by rw [List.length_append, length_w, length_w]) (pad_at h1) i hi
  have g2 := chunks_at (s := 0x40000) 256 (fun i _ ↦ pad_len (by rw [length_ks]; have := col_getD hl i; omega)) h2 i (by omega)
  have g2 := pad_at g2
  rw [show off 0x24000000#64 (0x40000 * i) = colA i from (off_ofNat _ _)] at g2
  obtain ⟨k1, k2⟩ := holdsAt_append g1
  have e : (colA i).toNat = 0x24000000 + 0x40000 * i := by unfold colA; rw [BitVec.toNat_ofNat]; omega
  have ec : ((List.range 210).map colA).getD i 0 = colA i := by rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi] at hc g2 k2
  rw [length_w] at k2
  rw [ec]
  refine ⟨⟨(colA i).isLt, k1⟩, ⟨by omega, ?_⟩, fun h0 ↦ by rw [h0] at e; simp at e; omega, by omega, by unfold NoWrap; omega, g2⟩
  have : off 0x20219000#64 (16 * i + 8) = off 0x20219000#64 (16 * i) + BitVec.ofNat 64 8 := by
    unfold off
    rw [BitVec.add_assoc]
    exact congrArg _ (BitVec.ofNat_add _ _)
  rw [this]
  exact k2

/-! ## The owners and the spans -/

theorem length_opt (o : Option (Nat × Nat)) : (optBytes o).length = 24 := by
  rcases o with _ | ⟨x, y⟩ <;> simp [optBytes, length_w]

theorem ownHdr_len (os : List (List (Option (Nat × Nat)))) : (ownHdr os).length = 72 := chunks_len (s := 24) 3 fun _ _ ↦ length_hdr _ _ _

theorem ownData_len {l : List (Option (Nat × Nat))} (h : l.length ≤ 64) : (ownData l).length = 0x1000 :=
  pad_len (by rw [chunks_len (s := 24) _ fun i _ ↦ length_opt _]; omega)

theorem opt_at {o : Option (Nat × Nat)} (ho : ∀ q ∈ o, q.1 < 2 ^ 64 ∧ q.2 < 2 ^ 64) (h : HoldsAt d a (optBytes o)) : OptPairAt d a o := by
  rcases o with _ | ⟨x, y⟩
  · exact ⟨by decide, (holdsAt_append (show HoldsAt d a (w 0 ++ _) from h)).1⟩
  · obtain ⟨h1, h2⟩ := ho (x, y) rfl
    obtain ⟨g12, g3⟩ := holdsAt_append (show HoldsAt d a (w 1 ++ w x ++ w y) from h)
    obtain ⟨g1, g2⟩ := holdsAt_append g12
    rw [length_w] at g2
    rw [List.length_append, length_w, length_w] at g3
    exact ⟨⟨by decide, g1⟩, ⟨h1, g2⟩, ⟨h2, g3⟩⟩

/-- **The owners are in memory.** -/
theorem owners_at {os : List (List (Option (Nat × Nat)))} (h3 : os.length = 3) (hn : ∀ s < 3, (os.getD s []).length ≤ 64)
    (hv : ∀ s < 3, ∀ o ∈ os.getD s [], ∀ q ∈ o, q.1 < 2 ^ 64 ∧ q.2 < 2 ^ 64) (h1 : HoldsAt d 0x20214000#64 (ownHdr os)) (h2 : ∀ s < 3, HoldsAt d (ownA s) (ownData (os.getD s []))) :
    OwnersAt d 0x20214000#64 os := by
  refine ⟨h3, fun s hs ↦ ⟨ownA s, ?_, fun b hb ↦ ?_⟩⟩
  · have g := chunks_at (s := 24) 3 (fun _ _ ↦ length_hdr _ _ _) h1 s hs
    have e : (ownA s).toNat = 0x20215000 + 0x1000 * s := by unfold ownA; rw [BitVec.toNat_ofNat]; omega
    have := hn s hs
    exact (vecAt_of g ⟨Nat.le_refl _, by omega, fun h0 ↦ by rw [h0] at e; simp at e; omega, by omega⟩).1
  · have g := chunks_at (s := 24) _ (fun i _ ↦ length_opt _) (pad_at (h2 s hs)) b hb
    rw [List.getD_eq_getElem _ _ hb] at g
    exact opt_at (hv s hs _ (List.getElem_mem hb)) g

theorem span_facts : tableSpans.length = 6 ∧ spanWs.length = 12 ∧ (∀ x ∈ spanWs, x < 2 ^ 64) ∧ ∀ i < 6, spanWs[2 * i]? = (tableSpans[i]?).map (·.1) ∧ spanWs[2 * i + 1]? = (tableSpans[i]?).map (·.2) := by
  decide +kernel

/-- **The spans are in memory.** -/
theorem spans_at (h : HoldsAt d 0x20218000#64 (spanWs.flatMap w)) : PairsAt d 0x20218000#64 tableSpans := fun i hi ↦ by
  obtain ⟨n6, n12, hw, hg⟩ := span_facts
  have hi6 : i < 6 := by omega
  obtain ⟨g1, g2⟩ := hg i hi6
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at g1 g2
  have e1 : spanWs[2 * i] = tableSpans[i].1 := Option.some.inj g1
  have e2 : spanWs[2 * i + 1] = tableSpans[i].2 := Option.some.inj g2
  have w1 : tableSpans[i].1 < 2 ^ 64 := by rw [← e1]; exact hw _ (List.getElem_mem _)
  have w2 : tableSpans[i].2 < 2 ^ 64 := by rw [← e2]; exact hw _ (List.getElem_mem _)
  exact ⟨usz_ws h (2 * i) _ (by omega) (by unfold off; congr 2; omega) e1 w1,
    usz_ws h (2 * i + 1) _ (by omega) (by unfold off; congr 2; omega) e2 w2⟩

/-! ## The witness's inputs -/

variable {W : Witness}

theorem Honest.side_ok (h : Honest W) : sideOk (sidesOf W.layout).1 = true ∧ sideOk (sidesOf W.layout).2.1 = true ∧ sideOk (sidesOf W.layout).2.2 = true := by rw [h.sides]; exact sides0_ok

theorem Honest.colsL (h : Honest W) : (W.cols.toList.map (·.toList)).length = 210 ∧ ∀ c ∈ W.cols.toList.map (·.toList), c.length ≤ 2 ^ 15 := by
  refine ⟨by rw [List.length_map, Array.length_toList, h.cols_size], fun c hc ↦ ?_⟩
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
  rw [Array.length_toList, Array.getElem_toList]
  exact h.col_size _

theorem bases_small : ∀ o < 6, LeanVM.Protocol.Verifier.globalColumnBases.getD o 0 < 2 ^ 64 := by decide +kernel

/-- The owners are few and small. -/
theorem Honest.owners (h : Honest W) : (ownersOfLayout W.layout).length = 3 ∧ (∀ s < 3, ((ownersOfLayout W.layout).getD s []).length ≤ 64) ∧
    ∀ s < 3, ∀ o ∈ (ownersOfLayout W.layout).getD s [], ∀ q ∈ o, q.1 < 2 ^ 64 ∧ q.2 < 2 ^ 64 := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  obtain ⟨s1, -⟩ := ProverAsm.Bus.X64.Balance.buildLayout_shape h.layout
  have len : ∀ n bs, (ownersOf n bs).length = n + bs.length := fun n bs ↦ by simp [ownersOf]
  have val : ∀ n bs, (∀ b ∈ bs, b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count) → ∀ o ∈ ownersOf n bs, ∀ q ∈ o, q.1 < 2 ^ 64 ∧ q.2 < 2 ^ 64 := fun n bs hs o ho q hq ↦ by
    rcases List.mem_append.mp ho with ho | ho
    · rw [List.eq_of_mem_replicate ho] at hq; exact absurd hq (by simp)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho
      obtain rfl := Option.mem_some_iff.mp hq
      have := s1 b (hs b hb)
      rw [span_facts.1] at this
      exact ⟨by dsimp only; omega, bases_small _ this⟩
  refine ⟨rfl, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · show (ownersOf 3 _).length ≤ 64; rw [len]; omega
    · show (ownersOf 3 _).length ≤ 64; rw [len]; omega
    · show (ownersOf 0 _).length ≤ 64; rw [len]; omega
  · obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · exact val _ _ fun b hb ↦ by simp [hb]
    · exact val _ _ fun b hb ↦ by simp [hb]
    · exact val _ _ fun b hb ↦ by simp [hb]

theorem in_regs (W : Witness) : (inB W).map (fun e ↦ (e.1, e.2.1)) = inRegs := rfl

/-- Each region has its bytes' number. -/
theorem Honest.in_len (h : Honest W) : ∀ e ∈ inB W, e.2.2.length = e.2.1 := by
  obtain ⟨k1, k2, k3⟩ := h.side_ok
  obtain ⟨c1, c2⟩ := h.colsL
  obtain ⟨-, o2, -⟩ := h.owners
  intro e he
  simp only [inB, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sideHdr_len k1
  · exact sideHdr_len k2
  · exact sideHdr_len k3
  · exact ownHdr_len _
  · exact ownData_len (o2 0 (by decide))
  · exact ownData_len (o2 1 (by decide))
  · exact ownData_len (o2 2 (by decide))
  · exact (length_ws _).trans (by rw [span_facts.2.1])
  · exact colsHdr_len c1
  · exact (length_ks _).trans (by rw [h.code_length])
  · exact sideData_len k1
  · exact sideData_len k2
  · exact sideData_len k3
  · exact colsData_len c2

theorem regs_lay : LayOk ((0x20200008#64, 72) :: (0x20202000#64, 288) :: inRegs) := by decide

theorem regs_area : ∀ r ∈ (0x20200008#64, 72) :: (0x20202000#64, 288) :: inRegs, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide

theorem Honest.es_len (h : Honest W) : ∀ e ∈ esB W, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_cons.mp he with rfl | he
  · exact length_ws _
  rcases List.mem_cons.mp he with rfl | he
  · exact List.length_replicate
  · exact h.in_len e he

theorem es_lay (W : Witness) : LayOk ((esB W).map fun e ↦ (e.1, e.2.1)) := regs_lay

theorem es_area (W : Witness) : ∀ e ∈ esB W, 0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000 := fun e he ↦
  regs_area (e.1, e.2.1) (List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he)

end

#guard_axioms blocks_at
#guard_axioms cols_at
#guard_axioms owners_at
#guard_axioms Honest.es_len

end ProverAsm.Witness.BusTwo
