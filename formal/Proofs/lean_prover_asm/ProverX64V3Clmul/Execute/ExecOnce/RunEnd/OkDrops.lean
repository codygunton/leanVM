module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OkBlocks
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the drops' facts at the run's end

- `endMemW`, `endRunW`: a word of the `Mem` and of the `Run`;
- `lkH_of`, `LkH.move`, `gpowBlk_of`, `ctH_of`: the drops' facts on the links' table, the g-power table and the counts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (OkMoved MemHdrs MemFullAt RowsHdr RowSetForm RowSetHolds okBlocks runExec runAt_of pageRegs
  pageBytes stepRows)
open ProverX64V3Clmul.Execute.SegRun (linkBucket pageCells cellBytes)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview lb tblk shape_of block_eq)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove (runBlocks)

public section

section
variable {c : Call} {g0 : Nat → BitVec 64} {d : DataMem} {hm : MemHdrs} {y : Mem GPow}

/-- A word of the `Mem`, at `o` in it. -/
theorem endMemW (hW : RunWds c g0 d) {o j : Nat} (h : (1496 + o, j) ∈ memRes) :
    HasW d (memA c + BitVec.ofNat 64 o) (g0 j) := by
  have := hW _ (List.mem_append_right _ h)
  rwa [show memA c + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (1496 + o) from addr_add _ _ _]

/-- A word of the `Run`, at `o` in it. -/
theorem endRunW (hW : RunWds c g0 d) {o j : Nat} (h : (808 + o, j) ∈ runRes) :
    HasW d (runA c + BitVec.ofNat 64 o) (g0 j) := by
  have := hW _ (List.mem_append_left _ h)
  rwa [show runA c + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (808 + o) from addr_add _ _ _]

/-- **The links' table for its drop.** -/
theorem lkH_of (hF : MemFullAt d (memA c) hm y) (hW : RunWds c g0 d) (hlt : hm.t.mask < 2 ^ 64) :
    ∃ lvh, LkH hm lvh g0 d := by
  obtain ⟨g, hRT, hgm, hgi, hgc, -, -, mp, hrep, -⟩ := hF.linksGen
  obtain ⟨lvh, hlv, hvec⟩ := hF.linkVecs
  have hs : (lview hm.t).Shape := shape_of (t := g) hgm.symm (fun j ↦ (hgc j).symm) hrep.shape
  have hcnt : g.count none = (lview hm.t).fullList.length := by
    simp only [HashTable.RawTable.count, HashTable.RawTable.fullList, HashTable.RawTable.Full, lview, hgm, hgc]
    congr 1
  have hmask := hRT.mask
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hgm] at hmask
  have hit := hRT.items
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hrep.items, hcnt] at hit
  refine ⟨lvh, {
    g228 := (endMemW hW (o := 696) (j := 228) (by decide)).eqv hRT.ptr
    g229 := (endMemW hW (o := 704) (j := 229) (by decide)).eq hmask
    g230 := (endMemW hW (o := 720) (j := 230) (by decide)).eq hit
    maskLt := hlt
    lenLt := hit.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
    align := hRT.align
    bytes := fun _ j hj ↦ by rw [hRT.ctrlBytes j (by simp only [HashTable.ctrlLen, hgm]; exact hj), hgc]
    shape := hs
    empty := fun h0 ↦ ?_
    lv := hlv
    vec := fun _ i hi hf ↦ (hvec i hi hf).1 }⟩
  have he := (hrep.empty (by rw [hgm]; exact h0)).2.2
  refine List.eq_nil_iff_forall_not_mem.mpr fun i hi ↦ ?_
  simp only [HashTable.RawTable.fullList, HashTable.RawTable.Full, lview, List.mem_filter, List.mem_range, h0,
    decide_eq_true_eq] at hi
  rw [← hgc, he i (by omega)] at hi
  exact absurd hi.2 (by decide)

/-- **The links' table in another memory**, its block and its `Vec`s' headers kept. -/
theorem LkH.move {lvh : Nat → VecHdr} {d' : DataMem} (h : LkH hm lvh g0 d)
    (hb : ∀ a, InRegions (ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask) a → d'.get? a = d.get? a) :
    LkH hm lvh g0 d' where
  g228 := h.g228
  g229 := h.g229
  g230 := h.g230
  maskLt := h.maskLt
  lenLt := h.lenLt
  align := h.align
  bytes h0 j hj := by
    refine (hb _ ⟨_, by rw [block_eq h0]; exact List.mem_singleton_self _, ?_⟩).trans (h.bytes h0 j hj)
    have := inRange_off0 (b := (tblk hm.ctrl hm.t.mask).1) (i := 32 * (hm.t.mask + 1) + j) (show _ < (tblk hm.ctrl hm.t.mask).2 by
      simp only [tblk]; omega)
    simp only [tblk] at this ⊢
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  shape := h.shape
  empty := h.empty
  lv := h.lv
  vec h0 i hi hf := by
    have hv := h.vec h0 i hi hf
    have e : ∀ o < 24, d'.get? (linkBucket hm.ctrl i + 8#64 + BitVec.ofNat 64 o) =
        d.get? (linkBucket hm.ctrl i + 8#64 + BitVec.ofNat 64 o) := fun o ho ↦ by
      refine hb _ ⟨_, by rw [block_eq h0]; exact List.mem_singleton_self _, ?_⟩
      have := inRange_off0 (b := (tblk hm.ctrl hm.t.mask).1) (i := 32 * (hm.t.mask - i) + 8 + o) (show _ < (tblk hm.ctrl hm.t.mask).2 by
        simp only [tblk]; omega)
      simp only [tblk] at this ⊢
      have ea : hm.ctrl - BitVec.ofNat 64 (32 * (hm.t.mask + 1)) + BitVec.ofNat 64 (32 * (hm.t.mask - i) + 8 + o) =
          linkBucket hm.ctrl i + 8#64 + BitVec.ofNat 64 o := by
        unfold linkBucket
        rw [show 32 * (hm.t.mask + 1) = 32 * (i + 1) + 32 * (hm.t.mask - i) by omega, BitVec.ofNat_add, BitVec.ofNat_add,
          BitVec.ofNat_add]
        generalize BitVec.ofNat 64 (32 * (i + 1)) = p
        generalize BitVec.ofNat 64 (32 * (hm.t.mask - i)) = q
        generalize BitVec.ofNat 64 o = s
        bv_omega
      rwa [ea] at this
    refine ⟨WalkMem.WordAt.of_shift hv.1 fun o ho ↦ ?_, WalkMem.WordAt.of_shift hv.2.1 fun o ho ↦ ?_,
      WalkMem.WordAt.of_shift hv.2.2.1 fun o ho ↦ ?_, hv.2.2.2⟩
    · exact e o (by omega)
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc (_ + _), ← BitVec.ofNat_add]
      exact e _ (by omega)
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc (_ + _), ← BitVec.ofNat_add]
      exact e _ (by omega)

/-- **The g-power table's blocks**, in the drops' form. -/
theorem gpowBlk_of (hF : MemFullAt d (memA c) hm y) (hW : RunWds c g0 d) (hpos : ∀ b ∈ hm.gh.blocks y.g, 0 < b.2)
    (rest : List Region) :
    hm.gh.blocks y.g ++ rest = gpowBlk g0 0 (8 * hm.gh.cap.toNat) (16 * y.g.index.slots.size) y.g.index.slots.size
      (16 * y.g.coarse.slots.size) y.g.coarse.slots.size rest := by
  obtain ⟨hS, hcap, -, hI, hC, -⟩ := hF.gpow
  obtain ⟨i1, i2, -⟩ := hI
  obtain ⟨c1, c2, -⟩ := hC
  have p1 := hpos (hm.gh.index.tags, y.g.index.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  have p2 := hpos (hm.gh.coarse.tags, y.g.coarse.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  simp only at p1 p2
  have nz : ∀ {a : BitVec 64} {n : Nat}, WordAt d a 8 (BitVec.ofNat 64 n).toNat → n ≤ (BitVec.ofNat 64 n).toNat → 0 < n →
      BitVec.ofNat 64 n ≠ 0 := fun _ hl hp e ↦ by
    rw [e] at hl
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have ma : ∀ (x z : Nat), memA c + BitVec.ofNat 64 x + BitVec.ofNat 64 z = memA c + BitVec.ofNat 64 (x + z) :=
    fun x z ↦ addr_add _ _ _
  have w : ∀ {o j : Nat} {v : BitVec 64} {a : BitVec 64}, (1496 + o, j) ∈ memRes → a = memA c + BitVec.ofNat 64 o →
      WordAt d a 8 v.toNat → g0 j = v := fun h e hw ↦ (endMemW hW h).eqv (e ▸ hw)
  have g218 := w (o := 48) (j := 218) (by decide) rfl hS.1
  have g219 := w (o := 56) (j := 219) (by decide) (ma 48 8) hS.2.1
  have g220 := w (o := 72) (j := 220) (by decide) (ma 48 24) i1.1
  have g221 := w (o := 80) (j := 221) (by decide) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; simp only [ma]; rfl) i1.2.1
  have g222 := w (o := 96) (j := 222) (by decide) (by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]; simp only [ma]) i2.1
  have g223 := w (o := 104) (j := 223) (by decide) (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    simp only [ma]) i2.2.1
  have g224 := w (o := 128) (j := 224) (by decide) (ma 48 80) c1.1
  have g225 := w (o := 136) (j := 225) (by decide) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; simp only [ma]; rfl) c1.2.1
  have g226 := w (o := 152) (j := 226) (by decide) (by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]; simp only [ma]; rfl) c2.1
  have g227 := w (o := 160) (j := 227) (by decide) (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    simp only [ma]
    rfl) c2.2.1
  simp only [gpowBlk, g218, g219, g220, g221, g222, g223, g224, g225, g226, g227]
  rw [capBlock_pos hcap, capBlock_pos (nz i1.1 i1.2.2.2 p1), capBlock_pos (nz i2.1 i2.2.2.2 p1),
    capBlock_pos (nz c1.1 c1.2.2.2 p2), capBlock_pos (nz c2.1 c2.2.2.2 p2)]
  simp [GPowHdr.blocks, IndexHdr.blocks]

/-- **The bytecode counts for the maximum.** -/
theorem ctH_of {hs hc : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {r : ProverAsm.Model.Execute.Run} {bl : List Region}
    (hR : SegRun.RunAt d (runA c) hs ent hc pcs r) (hW : RunWds c g0 d) (hb : ∀ b ∈ hc.block 4, b ∈ bl ∧ b.2 < 2 ^ 63) :
    CtH g0 d bl pcs r.bytecodeCount := by
  have h3 := (endRunW hW (o := 32) (j := 183) (by decide)).eqv (by
    rw [show runA c + BitVec.ofNat 64 32 = runA c + 24#64 + 8#64 from (addr_add _ 24 8).symm]; exact hR.counts.2.1)
  have h4 := (endRunW hW (o := 40) (j := 184) (by decide)).eq (by
    rw [show runA c + BitVec.ofNat 64 40 = runA c + 24#64 + 16#64 from (addr_add _ 24 16).symm]; exact hR.counts.2.2.1)
  have hle := hR.counts.2.2.2
  have hmem : 0 < pcs → (hc.ptr, 4 * hc.cap.toNat) ∈ hc.block 4 := fun h ↦ by
    have : hc.cap ≠ 0 := fun e ↦ by
      rw [e] at hle
      have : (0 : BitVec 64).toNat = 0 := rfl
      omega
    unfold VecHdr.block
    rw [ite_eq_right this]
    exact List.mem_singleton_self _
  refine ⟨h4, ?_, fun i hi ↦ by rw [h3]; exact hR.count i hi, fun h ↦ ⟨_, hle, by rw [h3]; exact (hb _ (hmem h)).1⟩⟩
  rcases Nat.eq_zero_or_pos pcs with h | h
  · rw [h]; decide
  · have := (hb _ (hmem h)).2
    simp only at this
    omega

end

end

end ProverX64V3Clmul.Execute.ExecOnce
