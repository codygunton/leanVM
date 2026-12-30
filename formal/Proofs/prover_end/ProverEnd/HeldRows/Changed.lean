import ProverAsm.FrozenTry.Old

/-! The three constants that changed since `eb503720c489`: their old text against their text on main. -/

namespace ProverAsm.Wave0.Changed
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.X64
open ProverAsm.Statement.Commit ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement (tableRegions)
open ProverX64V3Clmul

/-- `TraceAt` at `eb503720c489`. -/
def TraceAtOld (d : DataMem) (a : BitVec 64) (tr : ProverAsm.Model.Witness.Tables.Trace) (bytecodeCount : Array Nat) (counts : Nat) : Prop :=
  RowsAt 24 XrowAt d a tr.xor ∧ RowsAt 24 XrowAt d (off a 32) tr.mul ∧ RowsAt 16 SrowAt d (off a 64) tr.set ∧
    RowsAt 24 DrowAt d (off a 96) tr.deref ∧ RowsAt 24 JrowAt d (off a 128) tr.jump ∧ RowsAt 176 KrowAt d (off a 160) tr.keccak ∧
    (∃ p, VecAt d (off a 192) p bytecodeCount.size ∧ ∀ i (h : i < bytecodeCount.size), U32At d (off p (4 * i)) bytecodeCount[i]) ∧
    UsizeAt d (off a 216) counts

/-- Main's `TraceAt` says less: `8` divides the address in the old text, `4` in the new one. -/
theorem trace_old_new {d : DataMem} {a : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat} (h : TraceAtOld d a tr bc n) :
    TraceAt d a tr bc n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨p, ⟨cap, a1, a2, a3, a4, a5, a6, a7⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨p, ⟨cap, a1, a2, a3, a4, a5, a6, by omega⟩, h7⟩, h8⟩

/-- `LinkOk.groups` for one group at `eb503720c489`. -/
def GroupOld [Kraken.Labels] (g : List (Label × List UInt8) × List (Label × Nat)) : Prop :=
  (tableRegions g.1 ++ g.2.map fun s : Label × Nat ↦ (addrOf s.1 + BitVec.ofNat 64 s.2, 8)).Pairwise fun r r' : BitVec 64 × Nat ↦ Apart r.1 r.2 r'.1 r'.2

/-- Main's clause says less: two tables of equal bytes need not be apart. -/
theorem group_old_new [Kraken.Labels] {g : List (Label × List UInt8) × List (Label × Nat)} (h : GroupOld g) : GroupApart g := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 h
  exact ⟨(List.pairwise_map.1 h1).imp (by intro _ _ h _; exact h), List.pairwise_map.1 h2,
    fun t ht s hs ↦ h3 (addrOf t.1, t.2.length) (List.mem_map_of_mem ht) (addrOf s.1 + BitVec.ofNat 64 s.2, 8) (List.mem_map.2 ⟨s, hs, rfl⟩)⟩

/-- `PoolPlaces` at `eb503720c489`. -/
structure PoolPlacesOld [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (d : DataMem) : Prop where
  start : StartApart σ T sc.tbs
  lines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
    ¬ PoolMem pool wp T d q ∧ ∀ j, 0 < j → j < T → ¬ InRange (σ.thr j) threadBytes q
  cells : ∀ i, 0 < i → i < T → ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ PoolProg (sc.tbs 0) cell q

/-- Main's `PoolPlaces` is the old one and `WordsOff`. -/
theorem places_iff [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem} :
    PoolPlaces σ T pool wp cell sc d ↔ PoolPlacesOld σ T pool wp cell sc d ∧ WordsOff T sc.tbs sc.off :=
  ⟨fun h ↦ ⟨⟨h.start, h.lines, h.cells⟩, h.words⟩, fun h ↦ ⟨h.1.start, h.1.lines, h.1.cells, h.2⟩⟩

example : (1 : Nat) = 2 := rfl

#print axioms trace_old_new
#print axioms group_old_new
#print axioms places_iff
end ProverAsm.Wave0.Changed
