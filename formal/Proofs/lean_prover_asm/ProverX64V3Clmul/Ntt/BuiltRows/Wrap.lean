module

public import ProverX64V3Clmul.Ntt.BuiltRows.Site
import ProverAsm.Heavy

/-!
# `built_rows`' first closure: the source fits after the wrap

`rows` reads sub-block `b` of the kept words at `b * words % srcLen`. The kept words are `2 ^ m` rows of the codeword,
`lb ≤ m`, so a sub-block divides them and it does not cross their end. The caller gives `lb ≤ m`: the encode keeps a
codeword before its deep layers with at least one sub-block.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

public section

/-- A block of `w` words that divides the length `L` fits after the wrap. -/
theorem wrap_fits {b w L : Nat} (hd : w ∣ L) (hL : 0 < L) : b * w % L + w ≤ L := by
  obtain ⟨n, rfl⟩ := hd
  rw [Nat.mul_comm b w, Nat.mul_mod_mul_left, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left hL))

/-- **`TaskOk.src` for `.stage`**, where the source is `2 ^ m` rows with at least a sub-block. -/
theorem BrArgs.stage_src {x : BrArgs} (hv : x.v = .stage) {m : Nat} (hm : x.lb ≤ m) (h0 : 0 < x.lanes)
    (hs : x.srcLen = x.lanes * 2 ^ m) (i : Nat) : x.at_ i + x.words ≤ x.srcLen := by
  have e : x.at_ i = (x.part i).blk * x.words % x.srcLen := by rw [BrArgs.at_, hv]; rfl
  rw [e]
  refine wrap_fits ?_ (hs ▸ Nat.mul_pos h0 (Nat.two_pow_pos _))
  rw [hs]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 hm)

end

#guard_axioms BrArgs.stage_src

end ProverX64V3Clmul.Ntt.BuiltRows
