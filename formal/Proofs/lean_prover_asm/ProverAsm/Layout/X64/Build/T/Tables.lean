module

public import ProverAsm.Layout.X64.Build.PastL

/-!
# The read-only data along the build (x86-64)

- `PastLAt.back`: a vtable's, the `tls_index`'s or a table's byte is as at the start.
- `PastLAt.blTables`: `block_lanes_into`'s tables at a call from the frame's base.
-/

namespace ProverAsm.Layout.X64.Build.T

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement ProverAsm.Statement.Build.X64

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {q : BitVec 64}

/-- **The read-only data stays**, and the runtime owns none of it. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.back (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc
    a
    m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    (hq : InRange r.1 r.2 q)
    (hm : (m0.dmem.get? q).isSome) : d.dmem.get? q = m0.dmem.get? q ∧ ¬ σ.own q := by
  have hb := back_byte h hS8 hr hq
  have hsc := back_scratch h hr hq
  have htk := back_taken h hr hq
  have hx : ¬ TabB q := fun hin ↦
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_cons_self, hin⟩ ⟨_, List.mem_cons_of_mem _
        (List.mem_append_right _ hr), hq⟩
  constructor
  · refine P.same q ?_
    rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | h1 | ⟨b, hb', h1⟩ | h1)
    · refine hb.1.2.1 ?_
      unfold scratch at h1
      unfold scratchRet
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · exact hb.1.1 h1
    · exact unm_none h1 hm
    · exact hb.2 (.inl (.inl h1))
    · exact hb.2 (lateMem_bytes h1.1 h1.2)
    · exact hsc ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
    · exact hsc ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact hb.1.1 h1
    · exact unm_none h1 hm
    · exact hb.1.2.2.1 h1
    · exact hb.1.2.2.2 h1
    · exact htk ⟨b, P.sub b hb', h1⟩
    · exact hx (P.tab q h1)
  · intro ho
    rcases loose_mono P.sub (P.own q ho) with (h1 | h1 | ⟨i, hi, h1⟩) | h1
    · exact hb.1.1 h1
    · exact unm_none h1 hm
    · exact hsc ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact htk h1

/-- A table of `BuildPre`'s or the round constants: a region of `buildRod`. -/
theorem rod_table {t : Label × List UInt8} (ht : t ∈ buildTables ++ blockLanesTables ++ runRodata ++
    ProverAsm.Statement.Keccak.linearTables ++
    tableFillTables ++ keccakPaddingTables ++ ProverAsm.Statement.Keccak.keccakFTables) :
        ((Kraken.label! t.1).toBitVec, t.2.length) ∈ buildRod := by
  rcases List.mem_append.1 ht with ht | ht
  · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
      ((Kraken.label! t.1).toBitVec, t.2.length)) ht)
  · rw [List.mem_singleton.1 ht]
    exact List.mem_append_right _ (List.mem_cons_self (a := (TranscriptTier.rcAddr, 192)))

omit [Kraken.Labels] in
theorem blT_mem {t : Label × List UInt8} (ht : t ∈ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
    ProverAsm.Statement.Keccak.keccakFTables) :
    t ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++
        keccakPaddingTables ++
      ProverAsm.Statement.Keccak.keccakFTables := by
  simp only [List.mem_append] at ht ⊢
  tauto

/-- **`block_lanes_into`'s tables** at a call from the frame's base. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.blTables (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (hSr : Sr + 8 ≤ S)
    (hrsp : rspOf d = Fragment.fragBase m0) :
    TablesAt d Sr (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
        ProverAsm.Statement.Keccak.keccakFTables) ∧ TranscriptTier.RcAt d.dmem ∧
      ∀ r ∈ tableRegions (blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables) ++
          [(TranscriptTier.rcAddr, TranscriptTier.rcSize)],
        ∀ i < r.2, ¬ σ.own (off r.1 i) := by
  have hrc : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈
      blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++ ProverAsm.Statement.Keccak.keccakFTables :=
          List.mem_append_right _ List.mem_cons_self
  have rd : ∀ {t}, t ∈ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
      ProverAsm.Statement.Keccak.keccakFTables → ∀ i < t.2.length,
      d.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) = m0.dmem.get? ((Kraken.label! t.1).toBitVec +
          BitVec.ofNat 64 i) ∧
        ¬ σ.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun {t} ht i hi ↦
    P.back h hS8 (List.mem_append_right _ (rod_table (blT_mem ht))) (inR _ hi) ((h.tables t (blT_mem ht)).2.1 i hi)
  refine ⟨fun t ht ↦ ?_, fun i hi ↦ ?_, fun r hr i hi ↦ ?_⟩
  · obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := h.tables t (blT_mem ht)
    refine ⟨⟨fun i hi ↦ ?_, hal⟩, fun i hi ↦ ?_, hnw, (OffStack.callee h.rtPre.1 hSr hrsp ⟨hnw, hap⟩).2⟩
    · rw [(rd ht i hi).1]
      exact hby i hi
    · rw [(rd ht i hi).1]
      exact hmap i hi
  · refine (rd hrc i hi).1.trans ?_
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
  · have hr2 : ∃ t ∈ blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
      ProverAsm.Statement.Keccak.keccakFTables,
        r = ((Kraken.label! t.1).toBitVec, t.2.length) := by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        exact ⟨t, List.mem_append_left _ ht, rfl⟩
      · rw [List.mem_singleton.1 hr]
        exact ⟨_, hrc, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hr2
    exact (rd ht i hi).2

end

end

#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.blTables

end ProverAsm.Layout.X64.Build.T
