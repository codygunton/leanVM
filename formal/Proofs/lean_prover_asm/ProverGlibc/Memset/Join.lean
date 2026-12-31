module

public import ProverGlibc.Memset.Whole
public import ProverGlibc.Fixed
import ProverAsm.Heavy

/-!
# glibc's `memset` meets the prover's contract for `memset`

`memset_avx2`: the text placed anywhere, with its name at its entry, and `endbr64` after it or not, meets `MemsetSpec` for each stack budget, for a runtime whose fixed bytes include the two tuning words (`Tuned`).
-/

namespace ProverGlibc.Memset

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverGlibc.Text.Memset

@[expose] public section

/-- **What `memset` reads of the process**: glibc's tuning words. -/
structure Tuned [Kraken.Labels] (rt : Runtime) : Prop where
  stosb : ∃ v < 2 ^ 64, WordFixed rt "__x86_rep_stosb_threshold" 8 v
  /-- `sysdeps/x86/dl-cacheinfo.h`, glibc 2.41: `TUNABLE_SET_WITH_BOUNDS` keeps `x86_memset_non_temporal_threshold` at `minimum_non_temporal_threshold`, `0x4040`, or above. -/
  nt : ∃ v, 0x4040 ≤ v ∧ v < 2 ^ 64 ∧ WordFixed rt "__x86_memset_non_temporal_threshold" 8 v

end

public section

variable [Host] {k : Nat} {rt : Runtime}

/-- **glibc's `memset` meets `memset`'s contract**, for each stack budget. -/
theorem memset_avx2 {pre : List Directive} (hpre : IsEntry ["memset"] pre) (hp : Placed (pre ++ code) k) (ht : Tuned rt) (S : Nat) : MemsetSpec rt S := by
  obtain ⟨hp, hl, hrun⟩ := enter hpre hp
  rintro m ⟨⟨-, h2, h3, h4⟩, h1, hr⟩
  have he : Entry m :=
    { stk := stackOk_zero h1
      ok := ⟨h2, h2, h3, h3⟩
      d0 := rfl
      apart := h4
      df := hr.1.2
      stosb := let ⟨v, h, hw⟩ := ht.stosb; ⟨v, h, hw.word h hr.2⟩
      nt := let ⟨v, h0, h, hw⟩ := ht.nt; ⟨v, h0, h, hw.word h hr.2⟩ }
  rw [hl "memset" (by simp)]
  refine Eventually.mono (hrun (memset_run hp he)) fun st p ↦
    ⟨p.1, p.2.1, ⟨⟨st.data.dmem, ⟨p.2.2.1, fun i hi ↦ ?_, p.2.2.2.2.1, p.2.2.2.2.2.1⟩, fun _ _ ↦ rfl⟩, p.2.2.2.2.2.1.2⟩, p.2.2.2.2.2.2.trans hr.1.2⟩
  rw [List.length_replicate] at hi
  rw [List.getElem_replicate]
  exact (p.2.2.2.1 i hi).trans (congrArg some (Frame.byte_fill (fill m) _))

end

end ProverGlibc.Memset
