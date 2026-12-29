module

public import ProverX64V3Clmul.Execute.SegRun.Top.CutsPart
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap

/-!
# The blocks of an output's seeds' and overlay's tables

`heap_tabBlk`: an output's seeds' and overlay's tables, when allocated, have their blocks (`tabBlk`)
among the blocks its heap owns (`KS.Heap`). So a freshness fact of the outputs' blocks (none is the
outputs' block) gives `TabOff` for both, `StreamsOff`'s second and third parts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open LeanVM.Semantics (KeccakState)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Run)

open ProverAsm.Model.Segments (Segment)

public section

/-- **An output's seeds' and overlay's tables' blocks are its heap's**: the output at `o`, the
control bytes' pointers at its bytes `376` and `408`, the masks 8 bytes after. -/
theorem heap_tabBlk [Host] {c : Ctx} {d : DataMem} {o : BitVec 64} {r : Run} {g : Segment}
    {ks : Array KeccakState} {bl : List Region}
    (h : c.KS.Heap d o (o + 288#64) (o + 560#64) r g ks bl) :
    (∀ (ctrl : BitVec 64) (mask : Nat), WordAt d (o + BitVec.ofNat 64 376) 8 ctrl.toNat →
      WordAt d (o + BitVec.ofNat 64 384) 8 mask → mask ≠ 0 → tabBlk 40 ctrl mask ∈ bl) ∧
    ∀ (ctrl : BitVec 64) (mask : Nat), WordAt d (o + BitVec.ofNat 64 408) 8 ctrl.toNat →
      WordAt d (o + BitVec.ofNat 64 416) 8 mask → mask ≠ 0 → tabBlk 48 ctrl mask ∈ bl := by
  have h' : SegWalk.Kit.HeapAt SegRun.walkConsts d o (o + 288#64) (o + 560#64) r g ks bl := h
  obtain ⟨hs, _, hc, _, x, sh, rs, lb, -, hseg, hP, hbl, -⟩ := h'
  have hsub : ∀ b ∈ sh.blocks, b ∈ bl := fun b hb ↦ by
    rw [hbl]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  constructor
  · intro ctrl mask h1 h2 h0
    have w1 := hseg.seeds.hdr.ptr
    have w2 := hseg.seeds.hdr.mask
    rw [BitVec.add_assoc, show (288#64 : BitVec 64) + 88#64 = BitVec.ofNat 64 376 from rfl] at w1
    rw [BitVec.add_assoc, BitVec.add_assoc,
      show (288#64 : BitVec 64) + (88#64 + 8#64) = BitVec.ofNat 64 384 from rfl] at w2
    obtain rfl : ctrl = x.seedCtrl := BitVec.eq_of_toNat_eq (h1.2.symm.trans w1.2)
    obtain rfl : mask = x.seeds.mask := h2.2.symm.trans w2.2
    have hb : tabBlk 40 x.seedCtrl x.seeds.mask ∈ seedBlock sh.x := by
      rw [hP.hx, seedBlock, ite_eq_right h0]
      exact List.mem_singleton.mpr rfl
    exact hsub _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hb)))))
  · intro ctrl mask h1 h2 h0
    have w1 := hseg.overlay.hdr.ptr
    have w2 := hseg.overlay.hdr.mask
    rw [BitVec.add_assoc, show (288#64 : BitVec 64) + 120#64 = BitVec.ofNat 64 408 from rfl] at w1
    rw [BitVec.add_assoc, BitVec.add_assoc,
      show (288#64 : BitVec 64) + (120#64 + 8#64) = BitVec.ofNat 64 416 from rfl] at w2
    obtain rfl : ctrl = x.overCtrl := BitVec.eq_of_toNat_eq (h1.2.symm.trans w1.2)
    obtain rfl : mask = x.over.mask := h2.2.symm.trans w2.2
    have hb : tabBlk 48 x.overCtrl x.over.mask ∈
        HashTable.block 48 sh.x.overCtrl sh.x.over.mask := by
      rw [hP.hx, SegWalk.Kit.block_of_dvd (by decide) h0]
      exact List.mem_singleton.mpr rfl
    exact hsub _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hb))))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
