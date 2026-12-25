module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Erase
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Regions
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Probe

/-!
# `Mem::spread` (x86-64): the links' table off the frame and the `Mem`

The links' control bytes and buckets, which the probe and the erase read and write, are walk
regions: data memory, not wrapping, apart from the frame and the `Mem` (`Off`). A table with
buckets is a block the `Mem` holds (`tableBlk`, `SInv.table_off`: a part of it; `SInv.bucket_off`:
a bucket); the empty table's group is the static one (`SInv.empty_off`). `SInv.grp_off`: a group of
the probe.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ctrlOff_of_dvd sub_eq_base_add eq_base_add)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

omit [Kraken.Labels] in
/-- A table with buckets: its block, one of the `Mem`'s. -/
theorem tableBlk_mem (hm0 : s.hm.t.mask ≠ 0) : tableBlk s.hm ∈ s.hm.blocks s.x := by
  have hblk : HashTable.block 32 s.hm.ctrl s.hm.t.mask = [tableBlk s.hm] := by
    simp [HashTable.block, hm0, ctrlOff_of_dvd (show (32 : Nat) % 16 = 0 by decide), tableBlk]
  unfold MemHdrs.blocks
  rw [hblk]
  simp

/-- **A part of the table's block** from its control bytes, `o` bytes on. -/
theorem SInv.table_off (h : SInv c s tmp m) (hP : c.Pre) (hm0 : s.hm.t.mask ≠ 0) {o k : Nat}
    (hk : o + k ≤ s.hm.t.mask + 17) (hk0 : 0 < k) :
    Off c.F c.ma m.dmem (s.hm.ctrl + BitVec.ofNat 64 o) k := by
  have hO := h.off_held hP (List.mem_append_left _ (tableBlk_mem hm0))
  have := Off.sub hO (o := 32 * (s.hm.t.mask + 1) + o) (k := k) (by simp only [tableBlk]; omega) hk0
  simp only [tableBlk] at this
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_base_add] at this

/-- **A bucket** of a table with buckets. -/
theorem SInv.bucket_off (h : SInv c s tmp m) (hP : c.Pre) (hm0 : s.hm.t.mask ≠ 0) {I : Nat}
    (hI : I ≤ s.hm.t.mask) : Off c.F c.ma m.dmem (bucketA s.hm.ctrl I) 32 := by
  have hO := h.off_held hP (List.mem_append_left _ (tableBlk_mem hm0))
  have := Off.sub hO (o := 32 * (s.hm.t.mask + 1) - 32 * (I + 1)) (k := 32)
    (by simp only [tableBlk]; omega) (by decide)
  simp only [tableBlk] at this
  rw [← sub_eq_base_add s.hm.ctrl (by omega)] at this
  exact this

/-- **The empty table's group**: the static one, of `EMPTY` bytes. -/
theorem SInv.empty_off (h : SInv c s tmp m) (hP : c.Pre) (h0 : s.hm.t.mask = 0) :
    Off c.F c.ma m.dmem s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) := by
  obtain ⟨hw1, hw2⟩ := links_words h.held.full
  rw [h0] at hw2
  obtain ⟨hnw, hbytes, -, -, hap⟩ := h.held.empty.1 _ hw1 hw2
  obtain ⟨hm00, hctrl⟩ := h.mask h0
  refine ⟨⟨fun i hi ↦ by rw [hbytes i (by simpa using hi)]; rfl, hnw, ?_,
    apart_symm' (hap _ List.mem_cons_self)⟩, hbytes⟩
  rw [hctrl]
  exact hP.apart_frame' (by decide) (hctrl ▸ hnw) (hP.1.emptyStack hm00)

/-- **A group of the probe**, at a bucket. -/
theorem SInv.grp_off (h : SInv c s tmp m) (hP : c.Pre) {pos : Nat} (hpos : pos ≤ s.hm.t.mask) :
    Off c.F c.ma m.dmem (s.hm.ctrl + BitVec.ofNat 64 pos) 16 := by
  by_cases h0 : s.hm.t.mask = 0
  · rw [show pos = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (h.empty_off hP h0).1
  · exact h.table_off hP h0 (by omega) (by decide)

/-- A full bucket's table has buckets. -/
theorem SInv.mask_ne_of_full (h : SInv c s tmp m) {I : Nat} (hI : I ≤ s.hm.t.mask)
    (hf : (s.hm.t.ctrl I).toNat < 0x80) : s.hm.t.mask ≠ 0 := by
  intro h0
  obtain ⟨g, -, hm, -, hc, -, -, mp, hr, -⟩ := h.held.full.linksGen
  have he := (hr.empty (by rw [hm]; exact h0)).2.2 I (by omega)
  rw [hc] at he
  rw [he] at hf
  exact absurd hf (by decide)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
