module

public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverX64V3Clmul.Whir.Chunks.Contract

/-!
# The table of a reduction, as the words of a region

- `wordAt_of`: a word of a job's data, as a region's known word. `tab_words`: the two words of the table `shuffle`.
-/

namespace ProverX64V3Clmul.Whir.ChunkWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks
open ProverAsm.Field.Lanes (tab0 tab1)

public section

/-- A word of the job's data, as a region's known word. -/
theorem wordAt_of {d : DataMem} {b b' : BitVec 64} {o n : Nat} {v : BitVec 64} (h : WordAt d b 8 n) (hb : b' + BitVec.ofNat 64 o = b) (hv : v.toNat = n) :
    WordAt d (b' + BitVec.ofNat 64 o) 8 v.toNat := by rw [hb, hv]; exact h

/-- **The table's two words.** -/
theorem tab_words [Kraken.Labels] {d : DataMem} {l : Label} (t : TabAt d l shuffle) :
    ∀ w ∈ [0, 1], WordAt d (addrOf l + BitVec.ofNat 64 (8 * w)) 8 (([tab0, tab1].getD w 0)) := fun w hw ↦ by
  have hb : ∀ i < 16, d.get? (addrOf l + BitVec.ofNat 64 i) = some (shuffle.getD i 0) := fun i hi ↦ by
    rw [t.1 i hi, List.getD_eq_getElem _ _ (show i < shuffle.length from hi)]; rfl
  have hv : ∀ w ∈ [0, 1], ∀ i < 8, shuffle.getD (8 * w + i) 0 = byteOf (BitVec.ofNat 64 ([tab0, tab1].getD w 0)) i := by decide +kernel
  have hv' : ∀ w ∈ [0, 1], (BitVec.ofNat 64 ([tab0, tab1].getD w 0)).toNat = [tab0, tab1].getD w 0 := by decide +kernel
  have h2 : w < 2 := by simp at hw; omega
  rw [← hv' w hw]
  refine wordAt_of_bytes fun i hi ↦ ?_
  rw [add_ofNat_add, hb _ (by omega), hv w hw i hi]

end

end ProverX64V3Clmul.Whir.ChunkWalk
