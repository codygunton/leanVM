import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Bytes
import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh
import ProverAsm.Heavy

/-!
# The interpreter's memory and the run of the loop, in memory

- **`mem_of`**: `MemFullAt` from the words `maW` and the bytes of the blocks;
- `raW`, **`run_of`**: the run `runK` with one stream and one bytecode count.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecOnce (noLink)
open ProverX64V3Clmul.Execute.WalkMem (MemFullAt MemHdrs)
open Cells1216 (wf)

section
variable {d : DataMem} {pt gr pr a : BitVec 64} {pg : Nat → BitVec 64} {cells : Nat → Cell}

private theorem no_link (i : Nat) : ¬ (noLink.ctrl i).toNat < 0x80 := by
  show ¬ HashTable.ctrlEmpty.toNat < 0x80
  decide

private theorem add_add (a : BitVec 64) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The interpreter's memory** of two pages with the cells `cells`, with no link and no unwritten read. -/
theorem mem_of_cells {h : GPowHdr} {t : GPow} {used cnt : Nat} (hw : Has d (a, 768, wf (maW pt gr pr h t used cnt))) (hpt' : Has d (pt, 16, wf pg)) (hC : ∀ c < 131072, CellAt d (cellAddr pg c) (cells c))
    (hb : ∀ e ∈ gPuts h t, Has d e) (ht : t.Inv) (hs : ShortG t) (hc : h.cap ≠ 0) (hcap : t.strides.size ≤ h.cap.toNat) (h61 : h.cap.toNat < 2 ^ 60)
    (hf : ∀ i, 131072 ≤ i → cells i = Cell.unwritten) (hu : used ≤ 131072) (hcnt : cnt < 2 ^ 32) (hpt : pt ≠ 0 ∧ pt.toNat % 8 = 0)
    (hg : BytesAt d gr (List.replicate 16 HashTable.ctrlEmpty)) (hal : gr.toNat % 16 = 0) :
    MemFullAt d a (mHdr pt gr pg h) ⟨cells, 2, used, cnt, fun _ ↦ [], #[], t⟩ := by
  have k0 := has_word hw 696 gr.toNat rfl (by decide) rfl
  have k1 := has_word hw 704 0 rfl (by decide) rfl
  have k2 := has_word hw 712 0 rfl (by decide) rfl
  have k3 := has_word hw 720 0 rfl (by decide) rfl
  have hv := has_vec hw 0 ⟨2, pt⟩ 2 rfl (by decide) rfl rfl rfl (Nat.le_refl 2)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  exact {
    mem := {
      pages := {
        hdr := ⟨hv.1, hv.2.1⟩
        len := hv.2.2.1
        le := hv.2.2.2
        ptr := fun i hi ↦ has_at hpt' i (by have hi : i < 2 := hi; omega)
        cell := fun c hc ↦ hC c hc }
      links := {
        hdr := {
          ptr := k0
          mask := by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, add_add]; exact k1
          items := by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, add_add]; exact k3
          ctrlBytes := fun j hj ↦ by
            have hj' : j < 16 := by simpa [noLink, mHdr] using hj
            refine (hg j (by simpa using hj')).trans ?_
            rw [List.getElem_replicate]
            rfl }
        full := fun i _ hf ↦ absurd hf (no_link i)
        rep := ⟨fun _ ↦ none, { full := fun i _ h ↦ absurd h (no_link i), reach := fun _ _ h ↦ (by cases h), items := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
        nonempty := fun i _ hf ↦ absurd hf (no_link i) }
      used := has_word hw 736 used rfl (by decide) (by show (BitVec.ofNat 64 used).toNat = used; rw [BitVec.toNat_ofNat]; omega)
      usedLe := hu
      counts := has_part hw 95 0 4 (by decide) (by decide) (by show (BitVec.ofNat 64 cnt).toNat / 256 ^ 0 % 256 ^ 4 = cnt; rw [BitVec.toNat_ofNat]; omega) }
    gpow := gpow_of (j0 := 6) hw (by decide) (fun j hj ↦ by
      unfold maW
      exact (ite_eq_left ⟨by omega, by omega⟩).trans (by rw [Nat.add_sub_cancel_left]; rfl)) hb ht hs hc hcap h61
    inv := ht
    reads := ⟨has_vec hw 24 ⟨0, 4⟩ 0 rfl (by decide) rfl rfl rfl (Nat.le_refl _), fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    fresh := hf
    linksLt := fun _ _ hp ↦ by cases hp
    linksGen := by
      refine Execute.SegWalk.Kit.genTable_empty k0 ?_ ?_ ?_ hal hg rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ rfl) (Vector.replicate 28 0)
      · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, add_add]; exact k1
      · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, add_add]; exact k2
      · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, add_add]; exact k3
    ptCap := by show 8 * 2 < 2 ^ 63; decide
    linkVecs := ⟨fun _ ↦ ⟨0, 0⟩, by
      show [] = _
      simp [ProverX64V3Clmul.Execute.linkBlocks, mHdr, noLink, HashTable.ctrlEmpty], fun i _ hf ↦ absurd hf (no_link i)⟩
    ptForm := hpt }

/-- The same, from the pages' bytes. -/
theorem mem_of {h : GPowHdr} {t : GPow} {used cnt : Nat} (hw : Has d (a, 768, wf (maW pt gr pr h t used cnt))) (hp : ∀ e ∈ pPuts pt pg cells, Has d e) (hb : ∀ e ∈ gPuts h t, Has d e)
    (ht : t.Inv) (hs : ShortG t) (hc : h.cap ≠ 0) (hcap : t.strides.size ≤ h.cap.toNat) (h61 : h.cap.toNat < 2 ^ 60) (hcells : ∀ i, (cells i).count < 2 ^ 32)
    (hf : ∀ i, 131072 ≤ i → cells i = Cell.unwritten) (hu : used ≤ 131072) (hcnt : cnt < 2 ^ 32) (hpt : pt ≠ 0 ∧ pt.toNat % 8 = 0)
    (hg : BytesAt d gr (List.replicate 16 HashTable.ctrlEmpty)) (hal : gr.toNat % 16 = 0) :
    MemFullAt d a (mHdr pt gr pg h) ⟨cells, 2, used, cnt, fun _ ↦ [], #[], t⟩ :=
  mem_of_cells hw (hp _ (List.mem_cons_self ..)) (cells_of hp hcells) hb ht hs hc hcap h61 hf hu hcnt hpt hg hal

/-- Its blocks. -/
theorem mHdr_blocks {h : GPowHdr} {t : GPow} {used cnt : Nat} : (mHdr pt gr pg h).blocks ⟨cells, 2, used, cnt, fun _ ↦ [], #[], t⟩ = [(pt, 16), (pg 0, 2097152), (pg 1, 2097152)] ++ h.blocks t := by
  show VecHdr.block ⟨2, pt⟩ 8 ++ Execute.WalkMem.pageRegs pg 2 ++ HashTable.block 32 gr 0 ++ [] ++ (⟨0, 4⟩ : VecHdr).block 4 ++ h.blocks t = _
  have h1 : HashTable.block 32 gr 0 = [] := by simp [HashTable.block]
  have h2 : (⟨0, 4⟩ : VecHdr).block 4 = [] := by simp [VecHdr.block]
  rw [h1, h2]
  simp only [List.append_nil]
  rfl

/-! ## The run -/

/-- The run's words: the stream at `st`, the bytecode counts at `cn`; the jumps' rows: the chunks' `Vec` with the capacity `rc` at `ro`, `nc` chunks, `nr` rows; `k`: the iteration, `s`: the steps. -/
def raW (st cn ro : BitVec 64) (rc nc nr k s : Nat) (j : Nat) : BitVec 64 :=
  match j with
  | 0 => 1 | 1 => st | 2 => 1 | 3 => 1 | 4 => cn | 5 => 1
  | 7 => 8 | 11 => 8 | 15 => 8 | 19 => 8 | 22 => BitVec.ofNat 64 rc | 23 => ro | 24 => BitVec.ofNat 64 nc | 25 => BitVec.ofNat 64 nr | 27 => 8
  | 30 => BitVec.ofNat 64 (2 ^ 64 - 1) | 33 => BitVec.ofNat 64 s | 34 => BitVec.ofNat 64 (F k * 2 ^ 32) | 35 => BitVec.ofNat 64 N0 | _ => 0

/-- The stream's words: no name, the entries at `en`, `k` taken. -/
def stW (en : BitVec 64) (k : Nat) (j : Nat) : BitVec 64 := match j with | 0 => 1 | 2 => en | 3 => 22 | 4 => BitVec.ofNat 64 k | _ => 0

/-- **The run** at the iteration `k`, after `s` steps, with the bytecode count `b`. -/
theorem run_of {st cn ro en : BitVec 64} {rc nc nr k s b : Nat} (hw : Has d (a, 288, wf (raW st cn ro rc nc nr k s))) (h1 : Has d (st, 40, wf (stW en k))) (h2 : Has d (cn, 4, wf fun _ ↦ BitVec.ofNat 64 b))
    (hen : en ≠ 0) (hk : k < 30) (hs : s < 2 ^ 32) (hb : b < 2 ^ 32) : RunAt d a ⟨1, st⟩ (fun _ ↦ (en, 22)) ⟨1, cn⟩ 1 (runK k s b) := by
  have hF : F k = 65536 + 2 * k := rfl
  have hv := has_vec hw 0 ⟨1, st⟩ 1 rfl (by decide) rfl rfl rfl (Nat.le_refl _)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have hsz : ents.size = 22 := by unfold ents; rw [Array.size_ofFn]
  have e34 : (BitVec.ofNat 64 (F k * 2 ^ 32)).toNat = F k * 2 ^ 32 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, hv, fun i hi ↦ ?_, has_vec hw 24 ⟨1, cn⟩ 1 rfl (by decide) rfl rfl rfl (Nat.le_refl _), fun i hi ↦ ?_⟩
  · exact has_part hw 34 0 4 (v := 0) (by decide) (by decide) (by show (BitVec.ofNat 64 (F k * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = 0; rw [e34]; omega)
  · exact has_part hw 34 4 4 (v := F k) (by decide) (by decide) (by show (BitVec.ofNat 64 (F k * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = F k; rw [e34]; omega)
  · exact has_part hw 35 0 4 (v := N0) (by decide) (by decide) (by show (BitVec.ofNat 64 N0).toNat / 256 ^ 0 % 256 ^ 4 = N0; decide)
  · exact has_word hw 264 s rfl (by decide) (by show (BitVec.ofNat 64 s).toNat = s; rw [BitVec.toNat_ofNat]; omega)
  · obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rw [show BitVec.ofNat 64 (40 * 0) = 0#64 from rfl, BitVec.add_zero]
    have e : (runK k s b).streams[0] = ⟨some ents, k⟩ := rfl
    rw [e]
    exact ⟨has_word h1 16 en.toNat rfl (by decide) rfl, has_word h1 24 22 rfl (by decide) rfl, by simpa using hen, fun es he ↦ by cases he; exact hsz,
      has_word h1 32 k rfl (by decide) (by show (BitVec.ofNat 64 k).toNat = k; rw [BitVec.toNat_ofNat]; omega)⟩
  · obtain rfl : i = 0 := by omega
    refine ProverAsm.Runtime.wordAt_of_digits (show b < 256 ^ 4 by omega) fun j hj ↦ ?_
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero, h2 j hj]
    show some (UInt8.ofNat ((BitVec.ofNat 64 b).toNat / 256 ^ (j % 8))) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 8 by omega)]
    rfl

end

#guard_axioms mem_of
#guard_axioms run_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
