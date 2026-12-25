module

public import ProverAsm.Runtime.HashTable

/-!
# A full control byte of hashbrown's trailing group names a full bucket

`HashTable.RawTable.Rep` mirrors the first group after the buckets (`trail`): control byte `mask + 1 + t`
(`t < 16`) is the byte of bucket `t` when there are `16` buckets or more, `EMPTY` up to byte `16` when there are
fewer, then the buckets' bytes again. So a full byte `j < mask + 16` names bucket `j &&& mask`, and that
bucket's own byte is full. `SegFixupsAt`'s key and delta words are stated for the buckets full bytes name
(`FixupsTable.RawTableAt`); `OverTableAt` gives them for the full buckets `i ≤ mask`; this is the step between
(WorkerSite-10c, `KitFixups workerKit`). Producer of `Rep`: `GenTableAt` (`HeapParts.overGen`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open ProverAsm.Runtime.HashTable

public section

/-- `j &&& mask` is `j % 2 ^ n` for `mask + 1 = 2 ^ n`. -/
theorem and_mask_eq_mod {mask n : Nat} (hn : mask + 1 = 2 ^ n) (x : Nat) : x &&& mask = x % 2 ^ n := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have : mask = 2 ^ n - 1 := by omega
  rw [this]
  exact Nat.and_two_pow_sub_one_eq_mod x n

/-- **A full control byte names a full bucket**: byte `j` below `mask + 16`, full, and the byte of bucket
`j &&& mask`. -/
theorem full_and_mask {K V : Type} [DecidableEq K] {hash : K → Nat} {g : RawTable K V}
    {m : K → Option V} (hr : g.Rep hash m) {j : Nat} (hj : j < g.mask + 16) (hf : g.Full j) :
    g.Full (j &&& g.mask) := by
  obtain ⟨n, hn⟩ := hr.pow2
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [and_mask_eq_mod hn]
  by_cases hle : j ≤ g.mask
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact hf
  · obtain ⟨t, ht⟩ : ∃ t, j = g.mask + 1 + t := ⟨j - (g.mask + 1), by omega⟩
    have htl : t < 16 := by omega
    have hmir := hr.mirror t htl
    subst ht
    unfold RawTable.Full at hf ⊢
    rw [hmir] at hf
    unfold RawTable.trail at hf
    split_ifs at hf with h16 h2'
    · -- sixteen buckets or more: byte `t` of the first group
      have e : (g.mask + 1 + t) % 2 ^ n = t := by
        rw [hn, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [e]
      exact hf
    · exact absurd hf (by decide)
    · -- fewer than sixteen buckets: the buckets' bytes again
      have hn4 : n < 4 := by
        by_contra hc
        have h4 : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have h16' : (2 : Nat) ^ 4 = 16 := by norm_num
        omega
      have hv : g.mask + 1 = 1 ∨ g.mask + 1 = 2 ∨ g.mask + 1 = 4 ∨ g.mask + 1 = 8 := by
        have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [hn]
      have e : (g.mask + 1 + t) % 2 ^ n = g.mask + 1 + t - 16 := by
        rw [← hn]
        rcases hv with hv | hv | hv | hv <;> rw [hv] <;> omega
      rw [e]
      exact hf

end

end ProverX64V3Clmul.Execute.SegRun.Worker
