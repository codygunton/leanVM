module

public import ProverAsm.Contract.Commit.MerkleStepFoot

/-!
# Rev 7.1's (D') for the Merkle sink

For the Merkle sink, (D') holds for every set `X` of bytes off `Arena` (the Merkle job's `Fresh`):
- `merkleHeap_of_outside`: a change off the scratch cells keeps the Merkle heap.
- `merkle_D`: its two lines, line 1 by `MerkleSame.heapOff` (lane B's `ptrKept`), line 2 because the heap reads
  only header words, which are off the scratch cells.

They refer to no `Call`, so the hand-over's guard (`ValHoGuard`) and the deep pass's guard both import this file.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle (merkleHeap)

@[expose] public section

section
variable {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena Free : BitVec 64 → Prop}

/-- **A change off the scratch cells keeps the Merkle heap**: the heap reads only the header's words (`Once`, the
flags' pointer and count), and the header is off the cells `Free` (`Layout.hdr`). -/
theorem merkleHeap_of_outside (hL : ProverAsm.Runtime.MerkleInst.Layout p base uptr N cut Arena Free)
    {C : BitVec 64 → Prop} (hC : ∀ q, C q → Free q) {d d' : DataMem} (hs : SameOutside d d' C) :
    merkleHeap p d' = merkleHeap p d := by
  have hw : ∀ o n, o + n ≤ mbBytes → wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
    fun o n ho ↦ wordOf_congr fun i hi ↦ by
      rw [add_ofNat_add]
      exact hs _ fun h ↦ (hL.hdr (o + i) (by omega)).2.2 (hC _ h)
  unfold merkleHeap flagsPtr flagsLen
  rw [hw mbOnce 4 (by decide), hw mbFlagsPtr 8 (by decide), hw mbFlagsLen 8 (by decide)]

/-- **Rev 7.1's (D') for the Merkle sink**, for any bytes `X` off `Arena` (the job's `Fresh`) and scratch cells `C`
in `Free`: (1) the renaming keeps the heap off `X` (`MerkleSame.heapOff`, from `ptrKept`); (2) a change of the
cells keeps the heap (`merkleHeap_of_outside`). -/
theorem merkle_D (hL : ProverAsm.Runtime.MerkleInst.Layout p base uptr N cut Arena Free) {C : BitVec 64 → Prop}
    (hC : ∀ q, C q → Free q) {X : BitVec 64 → Prop} (hX : ∀ q, Arena q → ¬ X q) :
    (∀ d d', MerkleSame p Arena Free d d' → (∀ q, HeapAt (merkleHeap p) d q → ¬ X q) →
      ∀ q, HeapAt (merkleHeap p) d' q → ¬ X q) ∧
    (∀ d d', (∀ q, HeapAt (merkleHeap p) d q → ¬ X q) → Kept d d' → SameOutside d d' C →
      ∀ q, HeapAt (merkleHeap p) d' q → ¬ X q) := by
  refine ⟨fun d d' h hoff ↦ ProverAsm.Contract.Commit.Merkle.MerkleSame.heapOff h hX hoff,
    fun d d' hoff _ hs q hq ↦ ?_⟩
  obtain ⟨b, hb, hin⟩ := hq
  rw [merkleHeap_of_outside hL hC hs] at hb
  exact hoff q ⟨b, hb, hin⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
