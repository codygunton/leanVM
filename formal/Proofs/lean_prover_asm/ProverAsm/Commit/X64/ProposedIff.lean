module

public import ProverAsm.Commit.X64.ProposedPre
public import ProverAsm.Commit.X64.RegionsRoTables
import ProverAsm.Heavy

/-! CHECK ONLY: each old precondition is the proposed one and that its tables are pairwise apart. So the old one gives the proposed one. -/

namespace ProverAsm.Statement.Commit.X64.Proposed

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

public section

variable [Kraken.Labels]

/-- The tables `T` are pairwise apart. -/
@[expose] def TablesApart (T : List (Label × List UInt8)) : Prop := (tableRegions T).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2

private theorem end_iff {σ : RtState} {m : MachineData} {S : Nat} {A ts : List (BitVec 64 × Nat)} :
    Regions σ m S (A ++ ts) ↔ RegionsRo σ m S A ts ∧ ts.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  simpa only [List.append_nil] using regions_iff_ro (σ := σ) (m := m) (S := S) (A := A) (B := []) (ts := ts)

theorem standardPre_iff {rt : Runtime} {S : Nat} {σ : RtState} {dim : Nat} {m : MachineData} :
    X64.StandardPre rt S σ dim m ↔ StandardPre rt S σ dim m ∧ TablesApart standardTables := by
  have e := end_iff (σ := σ) (m := m) (S := S) (A := [(reg m .rdi, nttBytes)]) (ts := tableRegions standardTables)
  rw [List.singleton_append] at e
  unfold X64.StandardPre StandardPre TablesApart
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, ⟨h6, ht⟩, h7⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ht⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ht⟩
    exact ⟨h1, h2, h3, h4, h5, ⟨h6, ht⟩, h7⟩

theorem transformPre_iff {exe : Kraken.Executable Instr ConstExpr} {rt : Runtime} {S Ss : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : TransformArgs}
    {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData} :
    X64.TransformPre exe rt S Ss σ T pool wp cell sc a j J H m ↔ TransformPre exe rt S Ss σ T pool wp cell sc a j J H m ∧ TablesApart transformTables := by
  unfold X64.TransformPre TransformPre TablesApart
  simp only [end_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ev, tb, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
      h31, h32, h33, h34, h35, ⟨h36, ht⟩, h37⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ev, tb, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
      h31, h32, h33, h34, h35, h36, h37⟩, ht⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ev, tb, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
      h31, h32, h33, h34, h35, h36, h37⟩, ht⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ev, tb, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
      h31, h32, h33, h34, h35, ⟨h36, ht⟩, h37⟩

theorem rowsPre_iff {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {N start numNtts : Nat} {lane : Nat → Array K}
    {msg : List K} {positions : List Nat} {m : MachineData} :
    X64.RowsPre rt S σ T pool wp cell sc N start numNtts lane msg positions m ↔
      RowsPre rt S σ T pool wp cell sc N start numNtts lane msg positions m ∧ TablesApart runLayersTables := by
  unfold X64.RowsPre RowsPre TablesApart
  simp only [end_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, ev, tb, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ⟨h21, ht⟩, h22⟩
    exact ⟨⟨h1, h2, h3, h4, ev, tb, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩, ht⟩
  · rintro ⟨⟨h1, h2, h3, h4, ev, tb, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩, ht⟩
    exact ⟨h1, h2, h3, h4, ev, tb, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, ⟨h21, ht⟩, h22⟩

theorem commitPre_iff {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {loc : CommitLoc} {msg : List K} {m : MachineData} :
    X64.CommitPre rt S σ T pool wp cell sc loc msg m ↔ CommitPre rt S σ T pool wp cell sc loc msg m ∧ TablesApart commitTables := by
  have e := regions_iff_ro (σ := σ) (m := m) (S := S) (A := (loc.msg m, 8 * msg.length) :: loc.results m) (ts := tableRegions commitTables)
    (B := vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
  simp only [← List.append_assoc] at e
  unfold X64.CommitPre CommitPre TablesApart
  dsimp only
  rw [e]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ⟨h17, ht⟩, h18⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩, ht⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩, ht⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ⟨h17, ht⟩, h18⟩

end

end ProverAsm.Statement.Commit.X64.Proposed

#guard_axioms ProverAsm.Statement.Commit.X64.Proposed.standardPre_iff
#guard_axioms ProverAsm.Statement.Commit.X64.Proposed.transformPre_iff
#guard_axioms ProverAsm.Statement.Commit.X64.Proposed.rowsPre_iff
#guard_axioms ProverAsm.Statement.Commit.X64.Proposed.commitPre_iff
