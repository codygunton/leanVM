module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.MemOps

/-!
# B-E3's handlers: a cell's walk regions (x86-64)

`Mem::store` and `Machine::bump`, inlined, read the page table's entry of cell `a`'s page (8
bytes, read-only) and the cell (32 bytes): the walk's extra regions `5` and `6` (`cellEx`).

- `On.cell_wf`: the environment with them is well formed, for a cell of the pages.
- `cellEx_base5`, `cellEx_base6`: their bases.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)

@[expose] public section

/-- Page `a / pageCells`'s entry in the page table, and cell `a`: a cell access's regions `5`, `6`. -/
def cellEx (hm : MemHdrs) (a : Nat) : List Region :=
  [(hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)), 8), (cellAddr hm.pg a, 32)]

/-! ## Sub-ranges of a block -/

section
variable {b : BitVec 64} {N o n : Nat}

/-- A sub-range's base, in numbers. -/
theorem sub_toNat (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at hnw; exact toNat_add_of_lt (by omega)

theorem sub_noWrap (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) :
    NoWrap (b + BitVec.ofNat 64 o) n := by
  have := sub_toNat hnw hle hn
  unfold NoWrap at hnw ⊢; omega

theorem sub_apart (hnw : NoWrap b N) (hle : o + n ≤ N) (hn : 0 < n) {a : BitVec 64} {k : Nat}
    (hap : Apart b N a k) : Apart (b + BitVec.ofNat 64 o) n a k := by
  have := sub_toNat hnw hle hn
  unfold Apart at hap ⊢; omega

theorem sub_mapped {d : DataMem} (hm : Mapped d b N) (hle : o + n ≤ N) :
    Mapped d (b + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm (o + i) (by omega)

end

/-! ## The environment -/

variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- The page table's block, its entries' `8 · cap` bytes. -/
theorem pt_block {a : Nat} (H : Held c s m.dmem) (ha : a < pageCells * s.mem.pages) :
    (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.blocks ∧ a / pageCells < s.hm.pt.cap.toNat := by
  have hle := H.mem.mem.pages.le
  have hpg : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha
  have hcap : s.hm.pt.cap ≠ 0 := fun h0 ↦ by rw [h0] at hle; simp at hle; omega
  refine ⟨LS.mem_blocks.1 (mem_blocks_pt (x := s.mem) ?_), by omega⟩
  simp [VecHdr.block, hcap]

/-- Cell `a`'s page's block. -/
theorem page_block {a : Nat} (ha : a < pageCells * s.mem.pages) :
    (s.hm.pg (a / pageCells), pageBytes) ∈ s.blocks :=
  LS.mem_blocks.1 (mem_blocks_page (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha))

/-- The cell's bytes in its page. -/
theorem cell_off (a : Nat) : cellAddr s.hm.pg a =
    s.hm.pg (a / pageCells) + BitVec.ofNat 64 (cellBytes * (a % pageCells)) := rfl

theorem cell_le (a : Nat) : cellBytes * (a % pageCells) + 32 ≤ pageBytes := by
  have := Nat.mod_lt a (show 0 < pageCells by decide)
  unfold cellBytes pageCells pageBytes at *; omega

/-- **A cell access's environment is well formed**: the page table's entry and the cell, of a
cell of the pages, are mapped, apart from the loop's fixed regions and from each other. -/
theorem On.cell_wf (h : On c s L m) {a : Nat} (ha : a < pageCells * s.mem.pages)
    (ret : BitVec 64) : (c.env m (cellEx s.hm a) [5] ret).WFRo := by
  have H := h.held
  obtain ⟨hpt, hcap⟩ := pt_block H ha
  have hpg := page_block (s := s) ha
  have hlivePt := H.live _ hpt
  have hlivePg := H.live _ hpg
  have hle8 : 8 * (a / pageCells) + 8 ≤ 8 * s.hm.pt.cap.toNat := by omega
  have hleC := cell_le (s := s) a
  -- Each region is in a block apart from the fixed regions.
  have hfixB : ∀ {bl : Region}, bl ∈ s.blocks → ∀ r ∈ c.fixedRegs, Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl hbl).symm
  refine h.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hj hro he he' ↦ ?_)
  · simp only [cellEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨sub_mapped hlivePt.2.1 hle8, sub_noWrap hlivePt.2.2 hle8 (by decide)⟩
    · rw [cell_off]
      exact ⟨sub_mapped hlivePg.2.1 hleC, sub_noWrap hlivePg.2.2 hleC (by decide)⟩
  · simp only [cellEx, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact sub_apart hlivePt.2.2 hle8 (by decide) (hfixB hpt r hr)
    · rw [cell_off]; exact sub_apart hlivePg.2.2 hleC (by decide) (hfixB hpg r hr)
  · -- The entry (`5`, read-only) and the cell (`6`): in the page table's and the page's blocks.
    have hD := H.memHeld.disj
    have hptM : (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.hm.blocks s.mem :=
      mem_blocks_pt (by
        have hc : s.hm.pt.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
        simp [VecHdr.block, hc])
    have hpgM : (s.hm.pg (a / pageCells), pageBytes) ∈ s.hm.blocks s.mem :=
      mem_blocks_page (by rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha)
    have hap : Apart s.hm.pt.ptr (8 * s.hm.pt.cap.toNat) (s.hm.pg (a / pageCells)) pageBytes := by
      have hP := (s.hm.blocks_perm s.mem).pairwise (List.pairwise_cons.mp hD.2).2
        fun hab ↦ KeccakGkr.apart_symm hab
      have hpgR : (s.hm.pg (a / pageCells), pageBytes) ∈ pageRegs s.hm.pg s.mem.pages :=
        List.mem_map.mpr ⟨_, List.mem_range.mpr (by
          rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact ha), rfl⟩
      have hptR : (s.hm.pt.ptr, 8 * s.hm.pt.cap.toNat) ∈ s.hm.rest s.mem := by
        have hc : s.hm.pt.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcap; simp at hcap
        simp [MemHdrs.rest, VecHdr.block, hc]
      exact ((List.pairwise_append.mp hP).2.2 _ hpgR _ hptR).symm
    have hcellAp : Apart (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))) 8
        (cellAddr s.hm.pg a) 32 := by
      rw [cell_off]
      exact (sub_apart hlivePg.2.2 hleC (by decide)
        (sub_apart hlivePt.2.2 hle8 (by decide) hap).symm).symm
    simp only [cellEx] at he he'
    rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
    · subst he; subst he'; exact hcellAp
    · subst he; subst he'; exact hcellAp.symm

theorem cellEx_base5 (m : MachineData) (a : Nat) (ro : List Nat) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) ro ret).base 5 = s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)) :=
  Env.base_eq (show (c.fixedRegs ++ cellEx s.hm a)[5]? = some _ from rfl)

theorem cellEx_base6 (m : MachineData) (a : Nat) (ro : List Nat) (ret : BitVec 64) :
    (c.env m (cellEx s.hm a) ro ret).base 6 = cellAddr s.hm.pg a :=
  Env.base_eq (show (c.fixedRegs ++ cellEx s.hm a)[6]? = some _ from rfl)

end

end ProverX64V3Clmul.Execute.WalkMem.E3
