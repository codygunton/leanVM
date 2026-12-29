module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.RegionsDef

/-!
# The `Mem` with a new g-power table (x86-64)

`MemFullAt.withG`: after a call that changed only the `Mem`'s g-power table (its 648 bytes at `48`
and its blocks), memory that agrees on the rest of the `Mem`'s representation and holds a sound
table `g'` at `ma + 48` in the blocks `h'` holds the `Mem` with that table.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree0 wAgreeLit CellAt.agree RawVecAt.agree
  VecHdrAt.agree vec_elem_agree)

open ProverX64V3Clmul.Execute.SegRun (pageCells)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

public section

variable {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}

theorem mem_base_pt {r : Region} (hr : r ∈ hm.pt.block 8) : r ∈ hm.base x := by
  simp [MemHdrs.base, hr]

theorem mem_base_page {i : Nat} (hi : i < x.pages) : (hm.pg i, pageBytes) ∈ hm.base x := by
  simp only [MemHdrs.base, List.mem_append]
  exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩))))

theorem mem_base_table {r : Region}
    (hr : r ∈ ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask) : r ∈ hm.base x := by
  simp [MemHdrs.base, hr]

theorem mem_base_lv {r : Region} (hr : r ∈ hm.lv) : r ∈ hm.base x := by
  simp [MemHdrs.base, hr]

theorem mem_base_rd {r : Region} (hr : r ∈ hm.rd.block 4) : r ∈ hm.base x := by
  simp [MemHdrs.base, hr]

/-- `n` bytes at offset `o` of the `Mem`, off the table's 648. -/
theorem agree_off (hM : ∀ i < memBytes, (i < 48 ∨ 696 ≤ i) →
      d'.get? (ma + BitVec.ofNat 64 i) = d.get? (ma + BitVec.ofNat 64 i))
    (o k : Nat) (hk : o + k ≤ memBytes) (ho : o + k ≤ 48 ∨ 696 ≤ o) :
    AgreeAt d d' (ma + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hM (o + i) (by omega) (by omega)

/-- **The `Mem` with a new g-power table**: memory that agrees on the `Mem`'s bytes off the
table's 648, on its blocks but the table's and on the links' empty table's static group, and holds
the sound table `g'` at `ma + 48` in the blocks `h'`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemFullAt.withG (h : MemFullAt d ma hm x)
    (hE : hm.t.mask = 0 → BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hM : ∀ i < memBytes, (i < 48 ∨ 696 ≤ i) →
      d'.get? (ma + BitVec.ofNat 64 i) = d.get? (ma + BitVec.ofNat 64 i))
    (hB : ∀ r ∈ hm.base x, AgreeAt d d' r.1 r.2) (hS : hm.t.mask = 0 → AgreeAt d d' hm.ctrl 16)
    {h' : GPowHdr} {g' : GPow} (hg : GPowAt d' (ma + 48#64) h' g') (hi : g'.Inv) :
    MemFullAt d' ma { hm with gh := h' } { x with g := g' } := by
  have hM0 : AgreeAt d d' ma 48 := fun i hi ↦ hM i (by unfold memBytes; omega) (.inl hi)
  have hlk := links_agree h hE (agree_off hM 696 32 (by decide) (.inr le_rfl))
    (fun r hr ↦ by
      unfold ProverAsm.Runtime.HashTable.regions at hr
      split at hr
      · rename_i hm0; rw [List.mem_singleton] at hr; subst hr; exact hS hm0
      · exact hB r (mem_base_table hr))
    fun r hr ↦ hB r (mem_base_lv hr)
  obtain ⟨⟨⟨hhdr, hlen, hle, hptr, hcell⟩, -, hused, husedLe, hcounts⟩, -, -,
    ⟨hrd, hrde⟩, hfresh, hlinksLt, -, hptc, -, hform⟩ := h
  obtain ⟨hl1, hl2, hl3⟩ := hlk
  refine ⟨⟨⟨RawVecAt.agree hhdr (hM0.sub0 (by decide)), wAgreeLit 16 hlen hM0 (by decide), hle,
      fun i hi ↦ wAgree0 (hptr i hi) (vec_elem_agree (fun r hr ↦ hB r (mem_base_pt hr)) hle hi)
        (by decide), fun c hc ↦ CellAt.agree (hcell c hc) (cell_sub (hB _ (mem_base_page ?_)))⟩,
      hl1, wAgree0 hused (agree_off hM 736 8 (by decide) (.inr (by decide))) le_rfl, husedLe,
      wAgree0 hcounts (agree_off hM 760 4 (by decide) (.inr (by decide))) le_rfl⟩,
    hg, hi,
    ⟨VecHdrAt.agree hrd (agree_off hM 24 24 (by decide) (.inl le_rfl)), fun i hi ↦ wAgree0 (hrde i hi)
      (vec_elem_agree (fun r hr ↦ hB r (mem_base_rd hr)) hrd.2.2.2 hi) (by decide)⟩,
    hfresh, hlinksLt, hl2, hptc, hl3, hform⟩
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hc

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
