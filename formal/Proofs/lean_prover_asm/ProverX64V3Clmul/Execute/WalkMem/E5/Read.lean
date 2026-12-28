module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Hints.Words

/-!
# `walk::<Mem>`'s `Mem` in memory: where it reads, and a cell's read (x86-64)

`MemFullAt d ma hm x` (`WalkMem/Contract.lean`) reads the `Mem`'s 768 bytes, its blocks
(`MemHdrs.blocks`) and, for the links' empty table, hashbrown's static group (`memReads`).

- `MemFullAt.of_agree`: it holds in every memory that agrees on those bytes.
- `MemFullAt.read`: `Machine::read` for `Mem` (`execute.rs:674`), as `walk::<Mem>` inlines it for
  an instruction's read of a covered cell `c` (`c < used`): the cell's count (`u32` at `24`) one
  more, its state byte (`28`) `2`, the `Mem`'s `counts` (`u32` at `760`) their maximum, and, for a
  cell not written, `c` pushed on the unwritten reads (the `Vec<u32>` at `24`). The model is
  `Mem.read`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem Cell CellState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowAt.of_agree)

open ProverX64V3Clmul.Execute.SegRun (MemAt PagesAt LinksAt TableHdrAt CellAt cellAddr cellBytes
  pageCells linkBucket stateCode)

@[expose] public section

section

variable {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree0 wAgreeLit wAgreeOff CellAt.agree
  RawVecAt.agree VecHdrAt.agree LinksAt.agree GenTableAt.agree table_agree static_ctrl vec_agree
  vec_elem_agree vecHdr_unique ctrlOff_of_dvd AgreeAt.get)

/-- A block of the `Mem`'s page table, pages, links' table or links' `Vec`s is one of its blocks. -/
theorem mem_blocks_pt {r : Region} (hr : r ∈ hm.pt.block 8) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

theorem mem_blocks_page {i : Nat} (hi : i < x.pages) : (hm.pg i, pageBytes) ∈ hm.blocks x := by
  simp only [MemHdrs.blocks, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)))))

theorem mem_blocks_table {r : Region}
    (hr : r ∈ ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

theorem mem_blocks_lv {r : Region} (hr : r ∈ hm.lv) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

theorem mem_blocks_rd {r : Region} (hr : r ∈ hm.rd.block 4) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

theorem mem_blocks_gh {r : Region} (hr : r ∈ hm.gh.blocks x.g) : r ∈ hm.blocks x := by
  simp [MemHdrs.blocks, hr]

/-- Cell `c` of page `c / PAGE`, its 32 bytes in the page's. -/
theorem cell_sub {c : Nat} (ha : AgreeAt d d' (hm.pg (c / pageCells)) pageBytes) :
    AgreeAt d d' (cellAddr hm.pg c) cellBytes := by
  unfold cellAddr
  refine ha.sub ?_
  have : c % pageCells < pageCells := Nat.mod_lt _ (by decide)
  simp only [pageBytes, cellBytes, pageCells] at this ⊢
  omega

/-- **The links `links` in memory, where memory agrees**: the table's header (`696`), its block or
static group, the links' `Vec`s' blocks. -/
theorem links_agree_of {links : Nat → List Nat}
    (hlinks : LinksAt d (ma + 696#64) hm.ctrl hm.t links)
    (hgen : SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
      ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d (ma + 696#64) hm.ctrl hm.t)
    (hlvs : ∃ lvh : Nat → VecHdr, hm.lv = linkBlocks hm.t lvh ∧
      ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
        VecHdrAt d (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length ∧
          4 * (lvh i).cap.toNat < 2 ^ 63)
    (hE : hm.t.mask = 0 → BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hH : AgreeAt d d' (ma + 696#64) 32)
    (hT : ∀ r ∈ ProverAsm.Runtime.HashTable.regions 32 hm.ctrl hm.t.mask, AgreeAt d d' r.1 r.2)
    (hL : ∀ r ∈ hm.lv, AgreeAt d d' r.1 r.2) :
    LinksAt d' (ma + 696#64) hm.ctrl hm.t links ∧
      SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
        ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d' (ma + 696#64) hm.ctrl hm.t ∧
      ∃ lvh : Nat → VecHdr, hm.lv = linkBlocks hm.t lvh ∧
        ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
          VecHdrAt d' (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length ∧
            4 * (lvh i).cap.toNat < 2 ^ 63 := by
  obtain ⟨lvh, hlv, hlvv⟩ := hlvs
  obtain ⟨hc, hb⟩ := table_agree (d := d) (d' := d') (size := 32) (ctrl := hm.ctrl)
    (mask := hm.t.mask) (ctrlB := hm.t.ctrl)
    (fun hm0 ↦ by
      have := hT (hm.ctrl - BitVec.ofNat 64 (32 * (hm.t.mask + 1)),
        32 * (hm.t.mask + 1) + hm.t.mask + 1 + 16) (by
        simp only [ProverAsm.Runtime.HashTable.regions, ProverAsm.Runtime.HashTable.block, hm0,
          ↓reduceIte, List.mem_singleton, ctrlOff_of_dvd (size := 32) (by decide)])
      exact this)
    (fun hm0 ↦ ⟨by
        exact hT (hm.ctrl, 16) (by
          simp only [ProverAsm.Runtime.HashTable.regions, hm0, ↓reduceIte, List.mem_singleton]),
      static_ctrl (hE hm0) hlinks.hdr.ctrlBytes⟩)
  have hvecs : ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 → ∀ b ∈ (lvh i).block 4,
      AgreeAt d d' b.1 b.2 := fun i hi hf b hb ↦ hL b (by
    rw [hlv, linkBlocks]
    exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simpa using hf⟩, hb⟩)
  refine ⟨LinksAt.agree hlinks hH hc hb fun i hi hf hv hvh ↦ ?_, GenTableAt.agree hgen
    (fun k v ↦ by simp [ProverAsm.Runtime.HashTable.enc32, ProverAsm.Runtime.HashTable.u32Bytes])
    hH hc fun i hi hf ↦ hb i hi hf, lvh, hlv, fun i hi hf ↦ ⟨VecHdrAt.agree (hlvv i hi hf).1
      ((hb i hi hf).sub (o := 8) (by decide)), (hlvv i hi hf).2⟩⟩
  have := vecHdr_unique hvh (hlvv i hi hf).1
  subst this
  exact vec_agree (hvecs i hi hf) hvh.2.2.2

/-- **The links' part of `MemFullAt` where memory agrees** (`links_agree_of`). -/
theorem links_agree (h : MemFullAt d ma hm x)
    (hE : hm.t.mask = 0 → BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hH : AgreeAt d d' (ma + 696#64) 32)
    (hT : ∀ r ∈ ProverAsm.Runtime.HashTable.regions 32 hm.ctrl hm.t.mask, AgreeAt d d' r.1 r.2)
    (hL : ∀ r ∈ hm.lv, AgreeAt d d' r.1 r.2) :
    LinksAt d' (ma + 696#64) hm.ctrl hm.t x.links ∧
      SegWalk.GenTableAt 32 ProverAsm.Runtime.HashTable.enc32
        ProverAsm.Runtime.HashTable.foldHash32 UInt32.toNat d' (ma + 696#64) hm.ctrl hm.t ∧
      ∃ lvh : Nat → VecHdr, hm.lv = linkBlocks hm.t lvh ∧
        ∀ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 →
          VecHdrAt d' (linkBucket hm.ctrl i + 8#64) (lvh i) (hm.t.val i).length ∧
            4 * (lvh i).cap.toNat < 2 ^ 63 :=
  links_agree_of h.mem.links h.linksGen h.linkVecs hE hH hT hL

/-- **`MemFullAt` where memory agrees** on the `Mem`'s bytes, its blocks and the links' empty
table's static group (whose sixteen bytes are `EMPTY`). -/
theorem MemFullAt.of_agree (h : MemFullAt d ma hm x)
    (hE : hm.t.mask = 0 → BytesAt d hm.ctrl (List.replicate 16 0xFF))
    (hM : AgreeAt d d' ma memBytes) (hB : ∀ r ∈ hm.blocks x, AgreeAt d d' r.1 r.2)
    (hS : hm.t.mask = 0 → AgreeAt d d' hm.ctrl 16) : MemFullAt d' ma hm x := by
  have hlk := links_agree h hE (hM.sub (o := 696) (by decide))
    (fun r hr ↦ by
      unfold ProverAsm.Runtime.HashTable.regions at hr
      split at hr
      · rename_i hm0; rw [List.mem_singleton] at hr; subst hr; exact hS hm0
      · exact hB r (mem_blocks_table hr))
    fun r hr ↦ hB r (mem_blocks_lv hr)
  obtain ⟨⟨⟨hhdr, hlen, hle, hptr, hcell⟩, -, hused, husedLe, hcounts⟩, hgp, hinv,
    ⟨hrd, hrde⟩, hfresh, hlinksLt, -, hptc, -, hform⟩ := h
  obtain ⟨hl1, hl2, hl3⟩ := hlk
  refine ⟨⟨⟨RawVecAt.agree hhdr (hM.sub0 (by decide)), wAgreeLit 16 hlen hM (by decide), hle,
      fun i hi ↦ wAgree0 (hptr i hi) (vec_elem_agree (fun r hr ↦ hB r (mem_blocks_pt hr)) hle hi)
        (by decide), fun c hc ↦ CellAt.agree (hcell c hc) (cell_sub (hB _ (mem_blocks_page ?_)))⟩,
      hl1, wAgreeLit 736 hused hM (by decide), husedLe, wAgreeLit 760 hcounts hM (by decide)⟩,
    GPowAt.of_agree hgp fun p hp ↦ ?_, hinv,
    ⟨VecHdrAt.agree hrd (hM.sub (o := 24) (by decide)), fun i hi ↦ wAgree0 (hrde i hi)
      (vec_elem_agree (fun r hr ↦ hB r (mem_blocks_rd hr)) hrd.2.2.2 hi) (by decide)⟩,
    hfresh, hlinksLt, hl2, hptc, hl3, hform⟩
  · rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hc
  · rcases hp with hp | ⟨r, hr, hp⟩
    · exact (hM.sub (o := 48) (by decide)).get hp
    · exact (hB r (mem_blocks_gh hr)).get hp

end

section

variable {d d' : DataMem} {hm : MemHdrs} {x : Mem GPow}

end

end

end ProverX64V3Clmul.Execute.WalkMem
