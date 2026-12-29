module

public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public import ProverX64V3Clmul.Execute.SegRun.Launch.SofarT
import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.WalkMem.BridgeMore

/-!
# Part of `CellStore` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.CellStore`:
`inRange_nw_iff`, `page_not_mem`, `cell_inPages`, `inRange_off_iff`, `wordOf_eight_mod`, `cells_apart`, `pages_disjoint`, `cellAddr_noWrap`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt not_inRange_of_apart')

open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)

open ProverX64V3Clmul.Hints

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

public section

/-- A range at offset `o` inside `M` bytes from `a`, which do not wrap, as an interval. -/
theorem inRange_off_iff {a p : BitVec 64} {M o N : Nat} (hnw : NoWrap a M) (h : o + N ≤ M)
    (hN : 0 < N := by decide) :
    InRange (a + BitVec.ofNat 64 o) N p ↔ a.toNat + o ≤ p.toNat ∧ p.toNat < a.toNat + o + N := by
  unfold NoWrap at hnw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]

/-- A range that does not wrap, as an interval. -/
theorem inRange_nw_iff {a p : BitVec 64} {M : Nat} (hnw : NoWrap a M) :
    InRange a M p ↔ a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + M :=
  ProverX64V3Clmul.Runtime.inRange_iff hnw

section

variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- A byte of cell `c`'s 32 is in its page. -/
theorem cell_inPages (hD : Disjoint ((ma, memBytes) :: h.blocks x)) {c : Nat}
    (hc : c < pageCells * x.pages) {p : BitVec 64} (hp : InRange (cellAddr h.pg c) 32 p) :
    InRegions (pageRegs h.pg x.pages) p :=
  ⟨_, page_mem hc, cell_in_page (hD.1 _ (List.mem_cons_of_mem _
    ((h.blocks_perm x).mem_iff.mpr (List.mem_append_left _ (page_mem hc))))) hp⟩

/-- A byte of a page is not one of the `Mem`'s own bytes. -/
theorem page_not_mem (hD : Disjoint ((ma, memBytes) :: h.blocks x)) {p : BitVec 64}
    (hp : InRegions (pageRegs h.pg x.pages) p) : ¬ InRange ma memBytes p := by
  obtain ⟨q, hq, hpq⟩ := hp
  have hqb : q ∈ (ma, memBytes) :: h.blocks x :=
    List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))
  exact fun hm ↦ KeccakGkr.not_inRange_of_apart' (hD.1 q hqb) (hD.1 _ List.mem_cons_self)
    (pages_apart hD hq List.mem_cons_self) hpq hm

/-- The pages, apart from each other. -/
theorem pages_disjoint (hD : Disjoint ((ma, memBytes) :: h.blocks x)) :
    Disjoint (pageRegs h.pg x.pages) := by
  have hP : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      (pageRegs h.pg x.pages ++ h.rest x) :=
    (h.blocks_perm x).pairwise (List.pairwise_cons.mp hD.2).2 fun hab ↦ apart_symm hab
  exact ⟨fun q hq ↦ hD.1 q (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
    (List.mem_append_left _ hq))), hP.sublist (List.sublist_append_left _ _)⟩

/-- A cell's 32 bytes do not wrap: its page does not. -/
theorem cellAddr_noWrap {k : Nat} (hnw : NoWrap (h.pg (k / pageCells)) pageBytes)
    (_hk : k < pageCells * x.pages) : NoWrap (cellAddr h.pg k) 32 := by
  have hm := Nat.mod_lt k (show 0 < pageCells by decide)
  unfold NoWrap at hnw ⊢
  unfold cellAddr
  rw [KeccakGkr.toNat_add_of_lt (by simp only [pageBytes, cellBytes, pageCells] at hnw hm ⊢; omega)]
  simp only [pageBytes, cellBytes, pageCells] at hnw hm ⊢
  omega

/-- **Two cells' 32 bytes are apart**, the pages pairwise apart. -/
theorem cells_apart (hd : Disjoint (pageRegs h.pg x.pages)) {c c' : Nat}
    (hc : c < pageCells * x.pages) (hc' : c' < pageCells * x.pages) (hne : c ≠ c') :
    Apart (cellAddr h.pg c) cellBytes (cellAddr h.pg c') cellBytes := by
  have hp : ∀ {e : Nat}, e < pageCells * x.pages → e / pageCells < x.pages := fun he ↦ by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact he
  have hnw : ∀ {i : Nat}, i < x.pages → (h.pg i).toNat + pageBytes ≤ 2 ^ 64 := fun hi ↦
    hd.1 _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)
  have hoff : ∀ {e : Nat}, e < pageCells * x.pages →
      (cellAddr h.pg e).toNat = (h.pg (e / pageCells)).toNat + cellBytes * (e % pageCells) := by
    intro e he
    have h1 := hnw (hp he)
    have h2 : e % pageCells < pageCells := Nat.mod_lt _ (by decide)
    unfold cellAddr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [pageBytes, cellBytes, pageCells] at h1 h2 ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm1 := Nat.mod_lt c (show 0 < pageCells by decide)
  have hm2 := Nat.mod_lt c' (show 0 < pageCells by decide)
  unfold Apart
  rw [hoff hc, hoff hc']
  by_cases hq : c / pageCells = c' / pageCells
  · rw [hq]
    have : c % pageCells ≠ c' % pageCells := fun h ↦ hne (by
      rw [← Nat.div_add_mod c pageCells, ← Nat.div_add_mod c' pageCells, hq, h])
    simp only [cellBytes] at this ⊢
    omega
  · have hpw := hd.2
    unfold pageRegs at hpw
    rw [List.pairwise_map, List.pairwise_iff_getElem] at hpw
    have hl : ∀ {i : Nat}, i < x.pages → i < (List.range x.pages).length := by simp
    rcases Nat.lt_or_gt_of_ne hq with hlt | hlt
    · have := hpw _ _ (hl (hp hc)) (hl (hp hc')) hlt
      simp only [List.getElem_range, Apart] at this
      simp only [pageBytes, cellBytes, pageCells] at this hm1 hm2 ⊢
      omega
    · have := hpw _ _ (hl (hp hc')) (hl (hp hc)) hlt
      simp only [List.getElem_range, Apart] at this
      simp only [pageBytes, cellBytes, pageCells] at this hm1 hm2 ⊢
      omega

end

/-- A word's low four bytes. -/
theorem wordOf_eight_mod (d : DataMem) (a : BitVec 64) : wordOf d a 8 % 2 ^ 32 = wordOf d a 4 := by
  have h : wordOf d a (4 + 4) = wordOf d a 4 + 256 ^ 4 * wordOf d (a + BitVec.ofNat 64 4) 4 := by
    unfold wordOf
    rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc, pow_add]
    ring
  rw [show (8 : Nat) = 4 + 4 from rfl, h, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _)]

end

end ProverX64V3Clmul.Execute.WalkMem
