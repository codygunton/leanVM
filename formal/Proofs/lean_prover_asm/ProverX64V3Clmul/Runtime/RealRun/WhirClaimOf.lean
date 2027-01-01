module

public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaimOf
public import ProverX64V3Clmul.Runtime.RealRun.WhirClaim

/-!
# The checks of a claim of a `chunks_mut` job give the premises of its contract

`foldLsbPre_of` and `gluePre_of`: at a stop where the checks of `WhirClaim.lean` hold, the premises that `FoldLsbRun` and `GlueRun` have for that claim hold (`ClaimOf`, `ClaimPre` with `ChunkInv`, `GotSeen`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks

public section

variable [Kraken.Labels] {s : Stop} {J : ChunkJob} {rd : List (BitVec 64 × Nat)} {S : Nat} {entry : Int64} {vt : BitVec 64}

/-- What `ChunksRun` asks of the state at a claim's entry. -/
@[expose] def ChunkEntry (S : Nat) (J : ChunkJob) (vt : BitVec 64) (entry : Int64) (s : Stop) : Prop :=
  ClaimOf s.threadCount (J.job vt entry).tasks (claimOf s) ∧
    ClaimPre S (J.job vt entry) (ownCell s) J.ChunkInv J.Bytes (fun _ _ ↦ True) (claimOf s) s.data ∧ GotSeen s.data S

omit [Kraken.Labels] in
theorem reads_in (hRd : ∀ p, J.Rd p → InRegions rd p) {p : BitVec 64} (h : J.Reads p) : InRegions (chunkReads J rd) p := by
  simp only [chunkReads, inRegions_cons]
  rcases h with (h | h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (hRd p h)))

omit [Kraken.Labels] in
theorem chunkInv_of (h : (chunkParts J rd s).all (·.2 ()) = true) (hRd : ∀ p, J.Rd p → InRegions rd p) (hs : J.Src s.data.dmem) : J.ChunkInv s.data.dmem := by
  simp only [chunkParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨wordAt_of h1, wordAt_of h2, wordAt_of h3, wordAt_of h4, wordAt_of h5, wordAt_of h6, h7, ⟨noWrap_of h8.1.1, noWrap_of h8.1.2, noWrap_of h8.2⟩, mappedAt_of h9, h10,
    fun p hp hr ↦ regionsApart_of h11 p ⟨_, List.mem_singleton_self _, hp⟩ (reads_in hRd hr), hs⟩

theorem chunkEntry_of (h : (chunkParts J rd s).all (·.2 ()) = true) (h' : (chunkClaimParts J rd S s).all (·.2 ()) = true) (hRd : ∀ p, J.Rd p → InRegions rd p) (hs : J.Src s.data.dmem) :
    ChunkEntry S J vt entry s := by
  simp only [chunkClaimParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h'
  refine ⟨⟨h9, h10, h11⟩, ⟨h1, rfl, rfl, stack_of h2, by rw [Stop.rsp_data]; exact h3, fun p hp hb ↦ offStack_of h4 p (inRegions_cons.mpr (hb.symm.imp id (reads_in hRd))) hp, wordAt_of h5,
    chunkInv_of h hRd hs, trivial, df_of h6⟩, fun l hl ↦ ?_, fun q hq ↦ ?_⟩
  · have := List.all_eq_true.mp h7 l hl
    rw [Bool.and_eq_true] at this
    exact ⟨wordAt_of this.1, noWrap_of this.2⟩
  · by_contra hg
    exact offStack_of h8 q (gotNot_in hg) hq

/-- **The premises of `FoldLsbRun`'s claim.** -/
theorem foldLsbPre_of (h : (chunkParts (foldLsbOf s) (foldLsbRd s) s).all (·.2 ()) = true) (h' : (chunkClaimParts (foldLsbOf s) (foldLsbRd s) S s).all (·.2 ()) = true)
    (h'' : (foldLsbParts s).all (·.2 ()) = true) : ChunkEntry S (foldLsbOf s) vt entry s := by
  refine chunkEntry_of h h' (fun p hp ↦ ?_) ?_
  · simp only [foldLsbRd, inRegions_cons]
    rcases hp with h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · simp only [foldLsbParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h''
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h''
    exact ⟨wordAt_of a1, wordAt_of a2, wordAt_of a3, wordAt_of a4, bytes_of a5, ⟨noWrap_of a6.1, esAt_of a6.2⟩, a7, noWrap_of a8.1.1, noWrap_of a8.1.2, noWrap_of a8.2, ⟨bytes_of a9.1, a9.2⟩, ⟨bytes_of a10.1, a10.2⟩⟩

/-- **The premises of `GlueRun`'s claim.** -/
theorem gluePre_of (h : (chunkParts (glueOf s) (glueRd s) s).all (·.2 ()) = true) (h' : (chunkClaimParts (glueOf s) (glueRd s) S s).all (·.2 ()) = true)
    (h'' : (glueParts s).all (·.2 ()) = true) : ChunkEntry S (glueOf s) vt entry s := by
  refine chunkEntry_of h h' (fun p hp ↦ ?_) ?_
  · simp only [glueRd, inRegions_cons]
    rcases hp with h | h | h | h | h | h | ⟨i, h⟩ | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · match i with
      | 0 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
      | 1 => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · rw [glueParts, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true, List.all_map] at h''
    obtain ⟨⟨b, hw⟩, c⟩ := h''
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at b c
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := b
    obtain ⟨c1, c2, c3⟩ := c
    refine ⟨wordAt_of a1, wordAt_of a2, wordAt_of a3, wordAt_of a4, wordAt_of a5, wordAt_of a6, wordAt_of a7, ⟨noWrap_of a8.1, esAt_of a8.2⟩, fun i ↦ ?_, noWrap_of c1.1.1.1.1, noWrap_of c1.1.1.1.2, noWrap_of c1.1.1.2,
      noWrap_of c1.1.2, noWrap_of c1.2, ⟨bytes_of c2.1, c2.2⟩, ⟨bytes_of c3.1, c3.2⟩⟩
    have := List.all_eq_true.mp hw i (by match i with | 0 => exact List.mem_cons_self | 1 => exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨wordAt_of this.1.1.1, wordAt_of this.1.1.2, ⟨noWrap_of this.1.2.1, esAt_of this.1.2.2⟩, this.2⟩

#guard_axioms foldLsbPre_of
#guard_axioms gluePre_of

end

end ProverX64V3Clmul.Runtime.RealRun
