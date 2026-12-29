module

public import ProverX64V3Clmul.Hints.Words
public import ProverAsm.Runtime.OnceCell
public import ProverAsm.Heavy

/-!
# `bounded_dlog`'s `TABLE` as an `Once` cell

`tableCell`: the word at `656`, the value's bytes (the rest of `TABLE`), the blocks that the value's own words name (`hdrOf`), and the fact that the baby table and the giant
step are built, in blocks as the allocator hands them out (`BlockOk`). `tableCell_built` and `tableCell_table` go between the cell's published value and the contracts' `DlogTableAt`.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints

@[expose] public section

/-- The word at `a`. -/
abbrev wordBv (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordOf d a 8)

/-- The blocks of the `GPow` at `a`, from its own words. -/
def hdrOf (d : DataMem) (a : BitVec 64) : GPowHdr where
  cap := wordBv d a
  strides := wordBv d (a + 8#64)
  index := ⟨wordBv d (a + BitVec.ofNat 64 indexOff + 8#64), wordBv d (a + BitVec.ofNat 64 indexOff + 24#64 + 8#64)⟩
  coarse := ⟨wordBv d (a + BitVec.ofNat 64 coarseOff + 8#64), wordBv d (a + BitVec.ofNat 64 coarseOff + 24#64 + 8#64)⟩

/-- What the allocator says of each block that it hands out (`LiveMapped`), without its bytes. -/
def BlockOk (b : Region) : Prop := b.1 ≠ 0 ∧ 0 < b.2 ∧ b.2 < 2 ^ 62 ∧ b.1.toNat + b.2 < 2 ^ 64

/-- **`TABLE` as a cell**: its 664 bytes are the word's and the value's; the last 4, padding that nobody reads or writes, count as the value's. -/
def tableCell [Kraken.Labels] : OnceCell where
  a := addrOf tableLabel + BitVec.ofNat 64 onceOff
  V q := InRange (addrOf tableLabel) onceOff q ∨ InRange (addrOf tableLabel + BitVec.ofNat 64 (onceOff + 4)) 4 q
  H d := (hdrOf d (addrOf tableLabel)).blocks babyTable
  I d := let h := hdrOf d (addrOf tableLabel)
    GPowAt d (addrOf tableLabel) h babyTable ∧ WordAt d (addrOf tableLabel + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat ∧
      (Disjoint ((addrOf tableLabel, tableBytes) :: h.blocks babyTable) ∧ ConstsOff (h.blocks babyTable)) ∧ ∀ b ∈ h.blocks babyTable, BlockOk b

/-- `TABLE` in a job whose bytes `Z` are no claim's to use but its own: the segments' pages (`OnceCell.Z`). -/
abbrev tableCellZ [Kraken.Labels] (Z : BitVec 64 → Prop) : OnceCell := { tableCell with Z := Z }

end

public section

theorem wordBv_of {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) : wordBv d a = x := by
  rw [wordBv, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The words of a `GPow` name its blocks. -/
theorem hdrOf_eq {d : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} (hg : GPowAt d a h t) : hdrOf d a = h := by
  obtain ⟨⟨h1, h2, -⟩, -, -, ⟨⟨-, i1, -⟩, ⟨-, i2, -⟩, -⟩, ⟨⟨-, c1, -⟩, ⟨-, c2, -⟩, -⟩, -⟩ := hg
  obtain ⟨cap, str, ⟨s, g⟩, ⟨s', g'⟩⟩ := h
  simp only [hdrOf, wordBv_of h1, wordBv_of h2, wordBv_of i1, wordBv_of i2, wordBv_of c1, wordBv_of c2]

/-- The blocks name the headers. -/
theorem GPowHdr.blocks_inj {h h' : GPowHdr} {t : GPow} (e : h.blocks t = h'.blocks t) : h = h' := by
  obtain ⟨c, s, ⟨i, j⟩, ⟨k, l⟩⟩ := h
  obtain ⟨c', s', ⟨i', j'⟩, ⟨k', l'⟩⟩ := h'
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, and_true] at e
  obtain ⟨⟨rfl, hc⟩, ⟨rfl, -⟩, rfl, ⟨rfl, -⟩, rfl⟩ := e
  obtain rfl : c = c' := BitVec.eq_of_toNat_eq (by omega)
  rfl

theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.1 hi)]

theorem addr_add' (a : BitVec 64) (i j : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem inRange_lt' {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 32) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; bv_omega

variable [Kraken.Labels]

/-- **The cell's word and value are `TABLE`'s bytes.** -/
theorem tableCell_all {q : BitVec 64} : InRange (tableCell.a) 4 q ∨ tableCell.V q ↔ InRange (addrOf tableLabel) tableBytes q := by
  simp only [tableCell, InRange, onceOff, tableBytes]
  bv_omega

theorem tableCell_word (q : BitVec 64) (hq : InRange (tableCell.a) 4 q) : ¬ tableCell.V q := by
  simp only [tableCell, InRange, onceOff] at *
  bv_omega

theorem tableCell_noWrap (h : NoWrap (addrOf tableLabel) tableBytes) : NoWrap (tableCell.a) 4 := by
  simp only [tableCell, NoWrap, onceOff, tableBytes] at *
  bv_omega

theorem tableCell_align (h : (addrOf tableLabel).toNat % 8 = 0) : (tableCell.a).toNat % 4 = 0 := by
  simp only [tableCell, onceOff] at *
  bv_omega

/-- **The value is read from its own bytes and blocks.** -/
theorem tableCell_read (d d' : DataMem) (he : ∀ q, tableCell.V q ∨ InWords (tableCell.H d) q → d'.get? q = d.get? q) :
    tableCell.H d' = tableCell.H d ∧ (tableCell.I d → tableCell.I d') := by
  have hV : ∀ o < onceOff, d'.get? (addrOf tableLabel + BitVec.ofNat 64 o) = d.get? (addrOf tableLabel + BitVec.ofNat 64 o) := fun o ho ↦
    he _ (.inl (.inl (inRange_lt' ho (by decide))))
  have w : ∀ o, o + 8 ≤ onceOff → wordBv d' (addrOf tableLabel + BitVec.ofNat 64 o) = wordBv d (addrOf tableLabel + BitVec.ofNat 64 o) := fun o ho ↦ by
    refine congrArg (BitVec.ofNat 64) (wordOf_congr fun i hi ↦ ?_)
    rw [addr_add']
    exact hV _ (by omega)
  have e : hdrOf d' (addrOf tableLabel) = hdrOf d (addrOf tableLabel) := by
    have w0 := w 0 (by decide)
    rw [show addrOf tableLabel + BitVec.ofNat 64 0 = addrOf tableLabel from BitVec.add_zero _] at w0
    unfold hdrOf
    rw [w0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    simp only [addr_add']
    rw [w _ (by decide), w _ (by decide), w _ (by decide), w _ (by decide), w _ (by decide)]
  refine ⟨congrArg (GPowHdr.blocks · babyTable) e, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  show GPowAt d' _ (hdrOf d' _) _ ∧ _
  rw [e]
  refine ⟨h1.of_agree fun p hp ↦ he p (hp.imp (fun hp ↦ ?_) id), h2.of_agree fun i hi ↦ ?_, h3, h4⟩
  · refine .inl ?_
    show InRange _ onceOff p
    unfold InRange gpowBytes onceOff at *
    omega
  · rw [addr_add']
    exact hV _ (by unfold giantOff onceOff; omega)

/-- A built `TABLE`'s word is COMPLETE and its words name the table's blocks. -/
theorem tableCell_named {σ : RtState} {d : DataMem} {h : GPowHdr} (ht : DlogTableAt σ d (some h)) :
    WordAt d tableCell.a 4 0 ∧ tableCell.H d = h.blocks babyTable := by
  obtain ⟨-, -, -, -, h0, h1, -⟩ := ht
  exact ⟨h0, congrArg (GPowHdr.blocks · babyTable) (hdrOf_eq h1)⟩

/-- **A built `TABLE` is the cell's published value**, with the table's blocks. -/
theorem tableCell_built {σ : RtState} {d : DataMem} {h : GPowHdr} (ht : DlogTableAt σ d (some h)) (hl : LiveApart σ d) (hsm : ∀ b ∈ σ.live, b.2 < 2 ^ 62) :
    tableCell.Built (h.blocks babyTable) d := by
  obtain ⟨-, -, -, -, h0, h1, h2, h3, h4, h5⟩ := ht
  have e := hdrOf_eq h1
  refine ⟨h0, congrArg (GPowHdr.blocks · babyTable) e, ?_⟩
  show GPowAt d _ (hdrOf d _) _ ∧ _
  rw [e]
  exact ⟨h1, h2, ⟨h4, h5⟩, fun b hb ↦ have h := (hl.2.2 b (h3 b hb).1).2.2; ⟨h.1, h.2.2.1, hsm b (h3 b hb).1, h.2.2.2⟩⟩

/-- **A published value is a built `TABLE`**, where its blocks are live and `TABLE` is the prover's. -/
theorem tableCell_table {σ : RtState} {d : DataMem} {hs : List Region} (hb : tableCell.Built hs d) (hl : LiveApart σ d) (hlive : ∀ b ∈ hs, b ∈ σ.live)
    (hm : Mapped d (addrOf tableLabel) tableBytes) (hnw : NoWrap (addrOf tableLabel) tableBytes) (ho : NotOwned σ [(addrOf tableLabel, tableBytes)])
    (hg : GotApart (addrOf tableLabel) tableBytes) :
    hs = (hdrOf d (addrOf tableLabel)).blocks babyTable ∧ DlogTableAt σ d (some (hdrOf d (addrOf tableLabel))) := by
  obtain ⟨h0, rfl, h1, h2, ⟨h3, h4⟩, -⟩ := hb
  exact ⟨rfl, hm, hnw, ho, hg, h0, h1, h2, fun b hb ↦ ⟨hlive b hb, (hl.2.2 b (hlive b hb)).1, (hl.2.2 b (hlive b hb)).2.1⟩, h3, h4⟩

#guard_axioms tableCell_read
#guard_axioms tableCell_built
#guard_axioms tableCell_table

end

end ProverX64V3Clmul.Hints
