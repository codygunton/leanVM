module

public import ProverX64V3Clmul.Runtime.RealRun.ProveAtOf
public import ProverX64V3Clmul.Runtime.RealRun.StageInAt
import ProverAsm.Heavy

/-!
# `StageInAt.lean`'s checks give `StageIn`

`stageIn_of`. The words of the weights and of the block are ghosts read from memory, so that they are data memory (`wM`, `blkM`) gives `StageIn.w` and `StageIn.block`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Skip
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

section
variable {s : Stop}

/-- A word of mapped memory is the value read there. -/
theorem wordBV_of {a : BitVec 64} (hf : fits s.dataRegions = true) (hm : Mapped s.data.dmem a 8) : WordAt s.data.dmem a 8 (BitVec.ofNat 64 (wordVal s a 8)).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordVal_lt hf _)]
  exact wordAt_val hf hm

theorem three_of {p : Nat → Bool} (h : (List.range 3).all p = true) (c : Nat) (hc : c < 3) : p c = true := List.all_eq_true.mp h c (List.mem_range.mpr hc)

theorem bytes0_of {a : BitVec 64} {n : Nat} (h : bytesB s a (List.replicate n 0) = true) (i : Nat) (hi : i < n) : s.data.dmem.get? (a + BitVec.ofNat 64 i) = some 0 := by
  have := bytes_of h i (by rw [List.length_replicate]; exact hi)
  rwa [List.getElem_replicate] at this

/-- **`StageIn`** from `stageParts`. -/
theorem stageIn_of [Kraken.Labels] (h : (stageParts s).all (·.2 ()) = true) : StageIn s.data (s.reg .rsp) (s.reg .r15) (skipBlk s) (skipWb s) (skipSb s) (skipBlock s) := by
  simp only [stageParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, ⟨⟨b6, b7⟩, b8⟩, c1, c2, c3, c4, c5, c6, c7⟩ := h
  have hf := fits_of_mapped a2
  have wm : ∀ c < 3, Mapped s.data.dmem (skipWb s c) 12800 ∧ NoWrap (skipWb s c) 12800 := fun c hc ↦ by
    have := three_of b1 c hc
    rw [Bool.and_eq_true] at this
    exact ⟨mappedAt_of this.1, noWrap_of this.2⟩
  exact {
    rsp := Stop.rsp_data ..
    frAl := of_decide_eq_true a1
    frM := mappedAt_of a2
    frN := noWrap_of a3
    r15 := Stop.reg_data ..
    r14 := (Stop.reg_data ..).trans (of_decide_eq_true a4)
    boxAl := of_decide_eq_true a5
    boxM := mappedAt_of a6
    boxN := noWrap_of a7
    acc0 := bytes0_of a8
    hdr := fun c hc ↦ by
      have := three_of a9 c hc
      rw [Bool.and_eq_true] at this
      exact ⟨wordBV_of hf (mappedAt_of this.1), wordAt_of this.2⟩
    w := fun c hc j hj ↦ by
      have e : ((skipSb s).weights c).getD j 0 = BitVec.ofNat 64 (wordVal s (skipWb s c + BitVec.ofNat 64 (8 * j)) 8) := by
        rw [skipSb, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hj), Option.getD_some, Array.getElem_ofFn]
      rw [e]
      exact wordBV_of hf (mapped_at (wm c hc).1 (by omega))
    wM := wm
    masks := bytes_of b2
    blkW := wordBV_of hf (mappedAt_of b3)
    block := fun i hi ↦ wordBV_of hf (mapped_at (mappedAt_of b4) (by omega))
    blkM := mappedAt_of b4
    blkN := noWrap_of b5
    consts := by
      refine ⟨fun n hn ↦ ?_, fun t ht j hj ↦ ?_, fun t ht ↦ ?_⟩
      · have := List.all_eq_true.mp b6 n hn
        rw [Bool.and_eq_true, Bool.and_eq_true] at this
        exact ⟨bytes_of this.1.1, noWrap_of this.1.2, of_decide_eq_true this.2⟩
      · have := List.all_eq_true.mp (List.all_eq_true.mp b7 t (List.mem_range.mpr ht)) j (List.mem_range.mpr hj)
        rw [Bool.and_eq_true] at this
        exact ⟨_, wordAt_of this.1, of_decide_eq_true this.2⟩
      · have := List.all_eq_true.mp b8 t (List.mem_range.mpr ht)
        rw [Bool.and_eq_true] at this
        exact ⟨mappedAt_of this.1, noWrap_of this.2⟩
    frBox := apart_of c1
    frBlk := apart_of c2
    frW := fun c hc ↦ apart_of (three_of c3 c hc)
    boxBlk := apart_of c4
    boxW := fun c hc ↦ apart_of (three_of c5 c hc)
    constFr := fun p hp ↦ by
      have hin : InRegions skipConstR p := by
        rw [skipConstR, inRegions_append]
        exact hp.imp (fun ⟨n, hn, h⟩ ↦ ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, h⟩) fun ⟨t, ht, h⟩ ↦ ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, h⟩
      have h := regionsApart_of c6 p hin
      exact ⟨fun h1 ↦ h ⟨_, List.mem_cons_self, h1⟩, fun h1 ↦ h ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h1⟩⟩
    df := df_of c7 }

end

end

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.stageIn_of
