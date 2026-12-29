module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgreePart
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh

/-!
# Part of `Read` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.E5.Read`:
`links_agree_of`, `cell_sub`, `links_agree`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (LinksAt cellAddr cellBytes pageCells linkBucket)

@[expose] public section

section
variable {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs} {x : Mem GPow}

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt CellAt.agree RawVecAt.agree VecHdrAt.agree LinksAt.agree GenTableAt.agree table_agree static_ctrl vec_agree vecHdr_unique ctrlOff_of_dvd)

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

end

end

end ProverX64V3Clmul.Execute.WalkMem
