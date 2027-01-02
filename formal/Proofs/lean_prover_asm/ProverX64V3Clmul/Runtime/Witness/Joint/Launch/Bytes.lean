import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Values
import ProverX64V3Clmul.Runtime.Witness.Joint.Cells1216
import ProverX64V3Clmul.Execute.ExecOnce.MemFull
import ProverAsm.Heavy

/-!
# The objects of `segments::run` as words

- `Has d e`: the memory `d` has the bytes `e`; `has_word`, `has_part`: a word of them;
- `gW`, `gpow_of`: the g-power table, for each table that is sound (`GPow.Inv`) and whose slots are short (`ShortG`);
- `maW`: the words of the interpreter's memory of two pages, with no link and no unwritten read; **`cells_of`**: its cells.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (MemFullAt MemHdrs)
open Cells1216 (wf pageW)

/-- The memory `d` has the bytes `e`. -/
def Has (d : DataMem) (e : Put) : Prop := ∀ i < e.2.1, d.get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)

section
variable {d : DataMem} {a : BitVec 64} {n : Nat} {w : Nat → BitVec 64}

/-- The word at the byte `o`. -/
theorem has_word (h : Has d (a, n, wf w)) (o v : Nat) (h8 : o % 8 = 0) (hn : o + 8 ≤ n) (hv : (w (o / 8)).toNat = v) : WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  hv ▸ Cells1216.word_off h h8 hn rfl

/-- The word `j`. -/
theorem has_at (h : Has d (a, n, wf w)) (j : Nat) (hn : 8 * j + 8 ≤ n) : WordAt d (a + BitVec.ofNat 64 (8 * j)) 8 (w j).toNat := Cells1216.word_at h hn

/-- The first word. -/
theorem has_word0 (h : Has d (a, n, wf w)) (hn : 8 ≤ n) {v : Nat} (hv : (w 0).toNat = v) : WordAt d a 8 v := by
  have := has_word h 0 v rfl hn hv
  rwa [BitVec.add_zero] at this

/-- A part of the word `j`. -/
theorem has_part (h : Has d (a, n, wf w)) (j o m : Nat) {v : Nat} (h8 : o + m ≤ 8) (hn : 8 * j + 8 ≤ n) (hv : (w j).toNat / 256 ^ o % 256 ^ m = v) :
    WordAt d (a + BitVec.ofNat 64 (8 * j + o)) m v := Cells1216.part_at h h8 hn hv

/-- The header of a `Vec` at the byte `o`. -/
theorem has_vec (h : Has d (a, n, wf w)) (o : Nat) (v : VecHdr) (len : Nat) (h8 : o % 8 = 0) (hn : o + 24 ≤ n) (h0 : w (o / 8) = v.cap) (h1 : w (o / 8 + 1) = v.ptr)
    (h2 : w (o / 8 + 2) = BitVec.ofNat 64 len) (hl : len ≤ v.cap.toNat) : VecHdrAt d (a + BitVec.ofNat 64 o) v len := by
  have hc := v.cap.isLt
  have k1 := has_word h (o + 8) v.ptr.toNat (by omega) (by omega) (by rw [show (o + 8) / 8 = o / 8 + 1 by omega, h1])
  have k2 := has_word h (o + 16) len (by omega) (by omega) (by rw [show (o + 16) / 8 = o / 8 + 2 by omega, h2, BitVec.toNat_ofNat]; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at k1 k2
  exact ⟨has_word h o _ h8 (by omega) (by rw [h0]), k1, k2, hl⟩

end

/-! ## The g-power table -/

/-- The words of a g-power table with the blocks `h`. -/
def gW (h : GPowHdr) (t : GPow) (j : Nat) : BitVec 64 :=
  if 17 ≤ j then (t.first.getD (j - 17) 0).lane.toBitVec else
  match j with
  | 0 => h.cap | 1 => h.strides | 2 => BitVec.ofNat 64 t.strides.size
  | 3 => BitVec.ofNat 64 t.index.slots.size | 4 => h.index.slots | 5 => BitVec.ofNat 64 t.index.slots.size
  | 6 => BitVec.ofNat 64 t.index.slots.size | 7 => h.index.tags | 8 => BitVec.ofNat 64 t.index.slots.size | 9 => BitVec.ofNat 64 t.index.len
  | 10 => BitVec.ofNat 64 t.coarse.slots.size | 11 => h.coarse.slots | 12 => BitVec.ofNat 64 t.coarse.slots.size
  | 13 => BitVec.ofNat 64 t.coarse.slots.size | 14 => h.coarse.tags | 15 => BitVec.ofNat 64 t.coarse.slots.size | _ => BitVec.ofNat 64 t.coarse.len

/-- The bytes of its blocks. -/
def gPuts (h : GPowHdr) (t : GPow) : List Put :=
  [(h.strides, 8 * h.cap.toNat, wf fun j ↦ (t.strides.getD j 0).lane.toBitVec), (h.index.slots, 16 * t.index.slots.size, wf (Cells1216.slotW t.index)), (h.index.tags, t.index.slots.size, fun i ↦ t.index.tags.getD i 0),
    (h.coarse.slots, 16 * t.coarse.slots.size, wf (Cells1216.slotW t.coarse)), (h.coarse.tags, t.coarse.slots.size, fun i ↦ t.coarse.tags.getD i 0)]

theorem gPuts_blocks (h : GPowHdr) (t : GPow) : (gPuts h t).map (fun e ↦ (e.1, e.2.1)) = h.blocks t := rfl

/-- An index. -/
theorem index_of {d : DataMem} {a : BitVec 64} {h : IndexHdr} {t : ProverAsm.Model.Hints.Index} (_ : t.slots.size < 2 ^ 60) (ht : t.tags.size = t.slots.size) (_ : t.len < 2 ^ 64) (hs : Short t)
    (h1 : Has d (h.slots, 16 * t.slots.size, wf (Cells1216.slotW t))) (h2 : Has d (h.tags, t.slots.size, fun i ↦ t.tags.getD i 0))
    (v0 : VecHdrAt d a ⟨BitVec.ofNat 64 t.slots.size, h.slots⟩ t.slots.size) (v1 : VecHdrAt d (a + 24#64) ⟨BitVec.ofNat 64 t.slots.size, h.tags⟩ t.slots.size) (v2 : WordAt d (a + 48#64) 8 t.len) :
    IndexAt d a h t := by
  refine ⟨v0, v1, v2, fun i hi ↦ ⟨?_, ?_⟩, ht, fun i hi ↦ ?_⟩
  · have he : t.slots.getD i (0, 0) = t.slots[i] := Cells1216.getD_at hi
    have := Cells1216.word_at h1 (j := 2 * i) (by dsimp only; omega)
    rwa [show 8 * (2 * i) = 16 * i by omega, Cells1216.slotW, ite_eq_left (by omega), show 2 * i / 2 = i by omega, he] at this
  · have he : t.slots.getD i (0, 0) = t.slots[i] := Cells1216.getD_at hi
    have := has_part h1 (2 * i + 1) 0 4 (v := t.slots[i].2) (by decide) (by omega) (by
      have := hs _ (Array.getElem_mem hi)
      rw [Cells1216.slotW, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega, he, BitVec.toNat_ofNat]
      omega)
    rwa [show 8 * (2 * i + 1) + 0 = 16 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have hi' : i < t.tags.size := by simpa using hi
    have := h2 i (by dsimp only; omega)
    dsimp only at this
    rw [this]
    simp [Array.getD_eq_getD_getElem?, hi']

/-- **A g-power table**, its words from the word `j0` of the region `a`. -/
theorem gpow_of {d : DataMem} {a : BitVec 64} {n j0 : Nat} {w : Nat → BitVec 64} {h : GPowHdr} {t : GPow} (hw : Has d (a, n, wf w)) (hn : 8 * j0 + 648 ≤ n) (hj : ∀ j < 81, w (j0 + j) = gW h t j)
    (hb : ∀ e ∈ gPuts h t, Has d e) (ht : t.Inv) (hs : ShortG t) (hc : h.cap ≠ 0) (hcap : t.strides.size ≤ h.cap.toNat) (_ : h.cap.toNat < 2 ^ 60) : GPowAt d (a + BitVec.ofNat 64 (8 * j0)) h t := by
  have add : ∀ o, a + BitVec.ofNat 64 (8 * j0) + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (8 * j0 + o) := fun o ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have i1 := ht.index_size
  have i2 := ht.coarse_size
  have l1 := ht.index_wf.load
  have l2 := ht.coarse_wf.load
  have vec : ∀ (o : Nat) (v : VecHdr) (len : Nat), o % 8 = 0 → o + 24 ≤ 648 → gW h t (o / 8) = v.cap → gW h t (o / 8 + 1) = v.ptr → gW h t (o / 8 + 2) = BitVec.ofNat 64 len → len ≤ v.cap.toNat →
      VecHdrAt d (a + BitVec.ofNat 64 (8 * j0) + BitVec.ofNat 64 o) v len := fun o v len h8 ho h0 h1 h2 hl ↦ by
    rw [add]
    have e : (8 * j0 + o) / 8 = j0 + o / 8 := by omega
    refine has_vec hw _ v len (by omega) (by omega) ?_ ?_ ?_ hl
    · rw [e, hj _ (by omega), h0]
    · rw [e, Nat.add_assoc, hj _ (by omega), h1]
    · rw [e, Nat.add_assoc, hj _ (by omega), h2]
  have word : ∀ (o v : Nat), o % 8 = 0 → o + 8 ≤ 648 → (gW h t (o / 8)).toNat = v → WordAt d (a + BitVec.ofNat 64 (8 * j0) + BitVec.ofNat 64 o) 8 v := fun o v h8 ho hv ↦ by
    rw [add]
    exact has_word hw _ v (by omega) (by omega) (by rw [show (8 * j0 + o) / 8 = j0 + o / 8 by omega, hj _ (by omega), hv])
  have cap : ∀ {m : Nat}, m ≤ 2 ^ 32 → m ≤ (BitVec.ofNat 64 m).toNat := fun hm ↦ by rw [BitVec.toNat_ofNat]; omega
  have nat : ∀ {m : Nat}, m ≤ 2 ^ 32 → (BitVec.ofNat 64 m).toNat = m := fun hm ↦ by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, hc, fun j hj' ↦ ?_, ?_, ?_, ht.first_size, fun i hi ↦ ?_⟩
  · have := vec 0 ⟨h.cap, h.strides⟩ t.strides.size rfl (by decide) rfl rfl rfl hcap
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have h0 : Has d (h.strides, 8 * h.cap.toNat, wf fun j ↦ (t.strides.getD j 0).lane.toBitVec) := hb _ (List.mem_cons_self ..)
    have := has_at h0 j (by omega)
    rwa [Cells1216.getD_at hj'] at this
  · refine index_of (by omega) ht.index_wf.tags (by omega) hs.1 (hb _ (by simp [gPuts])) (hb _ (by simp [gPuts])) (vec 24 _ _ rfl (by decide) rfl rfl rfl (cap i1)) ?_ ?_
    · have := vec 48 ⟨BitVec.ofNat 64 t.index.slots.size, h.index.tags⟩ t.index.slots.size rfl (by decide) rfl rfl rfl (cap i1)
      rwa [show (48 : Nat) = 24 + 24 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have := word 72 t.index.len rfl (by decide) (nat (by omega))
      rwa [show (72 : Nat) = 24 + 48 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · refine index_of (by omega) ht.coarse_wf.tags (by omega) hs.2 (hb _ (by simp [gPuts])) (hb _ (by simp [gPuts])) (vec 80 _ _ rfl (by decide) rfl rfl rfl (cap i2)) ?_ ?_
    · have := vec 104 ⟨BitVec.ofNat 64 t.coarse.slots.size, h.coarse.tags⟩ t.coarse.slots.size rfl (by decide) rfl rfl rfl (cap i2)
      rwa [show (104 : Nat) = 80 + 24 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · have := word 128 t.coarse.len rfl (by decide) (nat (by omega))
      rwa [show (128 : Nat) = 80 + 48 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have h64 := ht.first_size
    refine word _ _ (by show (136 + 8 * i) % 8 = 0; omega) (by show 136 + 8 * i + 8 ≤ 648; omega) ?_
    rw [show (firstOff + 8 * i) / 8 = 17 + i by show (136 + 8 * i) / 8 = _; omega]
    unfold gW
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Cells1216.getD_at hi]
    rfl

/-! ## The interpreter's memory -/

/-- The `Mem`'s words: its page table at `pt`, the table in the blocks `h`, the links' table `gr` (the static empty group), the program at `pr`, `used` cells, the greatest count `cnt`. -/
def maW (pt gr pr : BitVec 64) (h : GPowHdr) (t : GPow) (used cnt : Nat) (j : Nat) : BitVec 64 :=
  if 6 ≤ j ∧ j < 87 then gW h t (j - 6) else
  match j with
  | 0 => 2 | 1 => pt | 2 => 2 | 4 => 4 | 87 => gr | 91 => pr | 92 => BitVec.ofNat 64 used | 95 => BitVec.ofNat 64 cnt | _ => 0

/-- The page table's words, and the pages' bytes. -/
def pPuts (pt : BitVec 64) (pg : Nat → BitVec 64) (cells : Nat → Cell) : List Put :=
  [(pt, 16, wf pg), (pg 0, 2097152, wf (pageW cells)), (pg 1, 2097152, wf (pageW fun i ↦ cells (65536 + i)))]

/-- The headers of such a `Mem`. -/
def mHdr (pt gr : BitVec 64) (pg : Nat → BitVec 64) (h : GPowHdr) : MemHdrs := ⟨⟨2, pt⟩, pg, gr, Execute.ExecOnce.noLink, [], ⟨0, 4⟩, h⟩

section
variable {d : DataMem} {pt gr pr a : BitVec 64} {pg : Nat → BitVec 64} {cells : Nat → Cell}

/-- A cell of a page. -/
theorem cell_of {a : BitVec 64} {cells : Nat → Cell} (hp : Has d (a, 2097152, wf (pageW cells))) {i : Nat} (hi : i < 65536) (hc : (cells i).count < 2 ^ 32) : CellAt d (a + BitVec.ofNat 64 (32 * i)) (cells i) := by
  have e : ∀ o, a + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o = a + BitVec.ofNat 64 (32 * i + o) := fun o ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst : stateCode (cells i).state ≤ 2 := by cases (cells i).state <;> decide
  have w3 : (pageW cells (4 * i + 3)).toNat = (cells i).count + stateCode (cells i).state * 2 ^ 32 := by
    unfold pageW
    rw [show (4 * i + 3) / 4 = i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact has_word hp _ _ (by omega) (by omega) (by rw [show 32 * i / 8 = 4 * i by omega]; unfold pageW; rw [show 4 * i / 4 = i by omega, ite_eq_left (by omega)]; rfl)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
    exact has_word hp _ _ (by omega) (by omega) (by
      rw [show (32 * i + 8) / 8 = 4 * i + 1 by omega]; unfold pageW; rw [show (4 * i + 1) / 4 = i by omega, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
    exact has_word hp _ _ (by omega) (by omega) (by
      rw [show (32 * i + 16) / 8 = 4 * i + 2 by omega]; unfold pageW; rw [show (4 * i + 2) / 4 = i by omega, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl)
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, e]
    have := has_part hp (4 * i + 3) 0 4 (v := (cells i).count) (by decide) (by omega) (by rw [w3]; omega)
    rwa [show 8 * (4 * i + 3) + 0 = 32 * i + 24 by omega] at this
  · rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, e]
    have := has_part hp (4 * i + 3) 4 1 (v := stateCode (cells i).state) (by decide) (by omega) (by rw [w3]; omega)
    rwa [show 8 * (4 * i + 3) + 4 = 32 * i + 28 by omega] at this

/-- **The two pages.** -/
theorem cells_of (hp : ∀ e ∈ pPuts pt pg cells, Has d e) (hc : ∀ i, (cells i).count < 2 ^ 32) : ∀ c < 131072, CellAt d (cellAddr pg c) (cells c) := fun c hlt ↦ by
  by_cases h : c < 65536
  · have := cell_of (hp _ (List.mem_of_getElem? (i := 1) rfl)) h (hc c)
    unfold cellAddr pageCells cellBytes
    rwa [show c / 65536 = 0 by omega, show c % 65536 = c by omega]
  · have := cell_of (i := c - 65536) (hp _ (List.mem_of_getElem? (i := 2) rfl)) (by omega) (hc _)
    rw [show 65536 + (c - 65536) = c by omega] at this
    unfold cellAddr pageCells cellBytes
    rwa [show c / 65536 = 1 by omega, show c % 65536 = c - 65536 by omega]

end

#guard_axioms gpow_of
#guard_axioms cells_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
