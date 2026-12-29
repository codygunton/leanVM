module

public import ProverAsm.Runtime.HashTable

/-!
# `TablePostRel`: a table's postcondition with a runtime that may unmap the old block, and a live list up to order

`HashTable.TablePost` against `TablePostRel`: the runtime's step is `RtPostRel` (what it writes, and the old block, which may be unmapped), and the live list of the new state is the old one with the table's block replaced, up to their order (`List.Perm`). `TablePost.rel`: `TablePost` gives it. Nothing here gives the reverse.
-/

namespace ProverAsm.Runtime.HashTable

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

variable {K V : Type} [DecidableEq K]

/-- **The table at RDI, regrown or rehashed, holds `mp'`** from `m` to `m'`, with at least `add` entries to grow into: the runtime goes to some `σ'`,
memory changes only in the header and the old block, which may be unmapped (`RtPostRel`), and the runtime owns at most what it owned, what was
unmapped and the old block; the header's table `t'` holds `mp'`; its block is live, the old one or one handed out (`Moved`), and replaces the old one
among the live blocks (up to their order: a table that keeps its block keeps the runtime's list, wherever its block is in it); what a next call on the
table needs again holds; the direction flag is clear. -/
def TablePostRel [Kraken.Labels] (size : Nat) (E : DataMem → BitVec 64 → K → V → Prop) (hash : K → Nat)
    (add : Nat)
    (rt : Runtime) (S : Nat) (σ : RtState) (ctrl : BitVec 64) (t : RawTable K V)
    (mp' : K → Option V) (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  m'.df = false ∧ ∃ σ' ctrl', ∃ t' : RawTable K V,
    RtPostRel rt S σ σ' (fun p ↦ InRange a 32 p ∨ InRegions (block size ctrl t.mask) p)
      (InRegions (block size ctrl t.mask)) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (block size ctrl t.mask) p) ∧
    RawTableAtBy size E m'.dmem a ctrl' t' ∧ t'.Rep hash mp' ∧ add ≤ t'.growth ∧
    BlocksLive σ' m'.dmem (block size ctrl' t'.mask) ∧
    σ'.live.Perm (block size ctrl' t'.mask ++ (block size ctrl t.mask).foldl List.erase σ.live) ∧
    Moved S σ σ' m m' (block size ctrl t.mask) (block size ctrl' t'.mask) ∧
    NotOwned σ' [(a, 32)] ∧ Disjoint ((a, 32) :: stackRegion m S :: regions size ctrl' t'.mask)

omit [DecidableEq K] in
/-- `TablePost` gives `TablePostRel`. -/
theorem TablePost.rel [Kraken.Labels] {size : Nat} {E : DataMem → BitVec 64 → K → V → Prop} {hash : K → Nat} {add : Nat} {rt : Runtime} {S : Nat}
    {σ : RtState} {ctrl : BitVec 64} {t : RawTable K V} {mp' : K → Option V} {m m' : MachineData}
    (h : TablePost size E hash add rt S σ ctrl t mp' m m') : TablePostRel size E hash add rt S σ ctrl t mp' m m' := by
  obtain ⟨hdf, σ', ctrl', t', ⟨⟨hr, hk⟩, hpost⟩, h1, h2, h3, h4, h5, hl, h6⟩ := h
  exact ⟨hdf, σ', ctrl', t', ⟨⟨hr, fun p hp ↦ hk p fun h ↦ hp (.inl (h.resolve_right id))⟩, hpost⟩, h1, h2, h3, h4, h5, .of_eq hl, h6⟩

end

end ProverAsm.Runtime.HashTable
