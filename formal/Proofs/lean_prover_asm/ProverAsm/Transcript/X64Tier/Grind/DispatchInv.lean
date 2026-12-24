module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchJob
public import ProverAsm.Runtime.DrainInv
public import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The grind job's invariant across a returning claim (untrusted)

`grind_inv_return`: after a claim of the grind job returns (`ClaimPost`, from the claim's own runtime states and
lines), the job's invariant `GrindInv` still holds, from the claim's entry facts alone (`JobPre`: the invariant,
the job's bytes off the runtime's state and off the stack), with no `Kept` beyond `ClaimPost`'s own. `GrindInv`
reads only what the closure reads and the tables (`grindInv_of_agree`), which are mapped where it holds
(`grindRead_mapped`), so off the claim's `RtFrame` (`DrainInv.notRtFrame_of_off`), and apart from `best`, the
claim's only write (`GrindInv`'s last clause): `DrainInv.frame_reads_return`. The grind job's readiness is
`True`, so its readiness obligations hold trivially; that proves nothing for a job with another readiness, which
`frame_reads_return` covers only from its own hypotheses.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

public section

variable [Kraken.Labels]

/-- **What the closure reads and the tables are mapped** where the grind job's invariant holds. -/
theorem grindRead_mapped {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat}
    {d : DataMem} (h : GrindInv data e tmpl pos bits w d) :
    ∀ r ∈ e.reads data ++ tableRegions firstNonceTables, ∀ i < r.2,
      (d.get? (r.1 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, -, ht, -⟩ := h
  have W0 : ∀ {a : BitVec 64} {k v i : Nat}, WordAt d a k v → i < k →
      (d.get? (a + BitVec.ofNat 64 i)).isSome := fun hw hi ↦ hw.1 _ hi
  have W8 : ∀ {a : BitVec 64} {o k v i : Nat}, WordAt d (a + BitVec.ofNat 64 o) k v → o ≤ i → i < o + k →
      (d.get? (a + BitVec.ofNat 64 i)).isSome := fun {a o k v i} hw h1 h2 ↦ by
    have := hw.1 (i - o) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o) = i by omega] at this
  have hl : (lanesBytes tmpl).length = 200 := by simp [lanesBytes, wordBytes]
  intro r hr i hi
  rcases List.mem_append.mp hr with hr | hr
  · simp only [GrindEnv.reads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · by_cases hi8 : i < 8
      · exact W0 h1 hi8
      · exact W8 h2 (by omega) (by omega)
    · by_cases hi8 : i < 8
      · exact W0 h3 hi8
      · exact W8 h4 (by omega) (by omega)
    · by_cases hi8 : i < 8
      · exact W0 h6 hi8
      · by_cases hi16 : i < 16
        · exact W8 h7 (by omega) (by omega)
        · exact W8 h8 (by omega) (by omega)
    · exact W0 h5 hi
    · rw [h9 i (by rw [hl]; exact hi)]
      rfl
    · exact W0 h10 hi
    · exact W0 h11 hi
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.mp hr
    dsimp only at hi ⊢
    rw [(ht t htt).1 i hi]
    rfl

/-- **The grind job's invariant survives a returning claim**, from the claim's entry `m` (the invariant, the
job's bytes off the runtime's state and off the stack) to its return `m'` (`ClaimPost`, with the claim's own
runtime states and lines): no `Kept` beyond `ClaimPost`'s own is assumed. -/
theorem grind_inv_return {S T : Nat} {pred : Nat → Bool} {data : BitVec 64} {e : GrindEnv}
    {tmpl : KeccakState} {pos bits w : Nat} {σ σ' : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {c : Claim} {m m' : MachineData}
    (hP : ClaimPost S (grindEff pred e.best) Eq σ σ' T lines lines' c m m')
    (hinv : GrindInv data e tmpl pos bits w m.dmem)
    (hoff : ∀ p, GrindJ e data p → OffRt σ T tbs off lines p)
    (hscr : ∀ p, scratchRet m S p → ¬ GrindJ e data p) :
    GrindInv data e tmpl pos bits w m'.dmem := by
  have hJ : ∀ r ∈ e.reads data ++ tableRegions firstNonceTables, ∀ q, InRange r.1 r.2 q → GrindJ e data q :=
    fun r hr q hq ↦ ⟨r, by
      unfold grindJobRegions
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
      · exact List.mem_append_right _ hr, hq⟩
  refine DrainInv.frame_reads_return (W := grindW e.best)
    (Rd := fun p ↦ ∃ r ∈ e.reads data ++ tableRegions firstNonceTables, InRange r.1 r.2 p)
    (upToBlocks_eq _) (sameOutside_grindEff _ _ c _) hP
    (fun d d' hi hk hag ↦ grindInv_of_agree hi hk fun r hr i hi' ↦ hag _ ⟨r, hr, by
      show (r.1 + BitVec.ofNat 64 i - r.1).toNat < r.2
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi'⟩)
    (fun p ⟨r, hr, hq⟩ ↦ ?_) hinv
  have hj := hJ r hr p hq
  have e' : r.1 + BitVec.ofNat 64 (p - r.1).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hm : (m.dmem.get? p).isSome := by
    have := grindRead_mapped hinv r hr _ hq
    rwa [e'] at this
  have hd := hinv.2.2.2.2.2.2 r hr
  have hap : Apart e.best 8 r.1 r.2 :=
    (List.pairwise_pair (R := fun a b : BitVec 64 × Nat ↦ Apart a.1 a.2 b.1 b.2)).mp hd.2
  refine ⟨DrainInv.notRtFrame_of_off (hoff p hj)
      (fun hs ↦ hscr p (Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)) hj) hm,
    fun hw ↦ ProverAsm.Runtime.not_inRange_both hap
      (hd.1 _ (List.mem_cons_self ..)) (hd.1 _ (by simp)) hw hq, fun _ h ↦ h, id⟩

end

#guard_axioms grind_inv_return

end ProverAsm.Transcript.X64Tier.Grind
