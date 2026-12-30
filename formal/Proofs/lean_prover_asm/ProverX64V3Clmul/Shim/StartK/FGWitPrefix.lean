module

public import ProverX64V3Clmul.Shim.StartK.FGKitG

/-!
# `start`'s phase G: the witness's elements in other memory

- `witVec_prefix`: the witness's first `len` elements in memory that agrees on their slots and
  blocks: the same elements, their shape, their blocks read alike.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

section
variable {d d' : DataMem}

/-- **The witness's elements in memory that agrees on their blocks and their slots** (the
buffer's first `len` elements): the same elements, their shape, their blocks read alike. -/
theorem witVec_prefix {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w)
    (hag : ∀ b ∈ elemsBlocks d (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat, AgreeAt d d' b.1 b.2)
    (hbuf : AgreeAt d d' (BitVec.ofNat 64 (g 53).toNat) (48 * (g 54).toNat)) :
    SliceAt 48 8 shimRepr.witnessElem d' (g 53).toNat w ∧ WitnessShape d' (g 53).toNat (g 54).toNat ∧
      elemsBlocks d' (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat =
        elemsBlocks d (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat := by
  obtain ⟨⟨hp0, hpal, hbnd, hel⟩, hlen, -, -, hsh⟩ := h
  set p := (g 53).toNat
  set n := (g 54).toNat
  have h48 : ∀ j < n, AgreeAt d d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)) 48 :=
    fun j hj i hi ↦ by rw [addr2]; exact hbuf _ (by omega)
  have hblk : ∀ j < n, ∀ b ∈ elemBlocks d (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)),
      AgreeAt d d' b.1 b.2 := fun j hj b hb ↦
    hag b (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, hb⟩)
  refine ⟨⟨hp0, hpal, hbnd, fun j hj ↦ ?_⟩, fun j hj ↦ ?_, ?_⟩
  · rw [elem_addr]
    have := hel j hj
    rw [elem_addr] at this
    exact shimRepr.witnessElem_frame this (h48 j (by omega)) (hblk j (by omega))
  · rw [(h48 j hj).field (k := 5) (by omega), (h48 j hj).field (k := 3) (by omega)]
    exact hsh j hj
  · unfold elemsBlocks
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj' : j < n := by have := List.mem_range'.mp hj; omega
    have := hel j (by omega)
    rw [elem_addr] at this
    exact elemBlocks_congr this fun b hb i hi ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h48 j hj' i hi
      · exact hblk j hj' b hb i hi

end

end

end ProverX64V3Clmul.Shim.StartK
