module

public import ProverAsm.Contract.Prove.EnvFrame
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Prove.Exec.TraceFrame

/-!
# `prove_execution`'s environment at its return (B2.7)

The bytes the environment reads are data memory (`ProveState.reads_mapped`, `EnvReads.mapped`). A run that changes
memory only on the stack, the call's objects, the runtime's memory and unmapped bytes (`env_keep`'s `X`), keeps
every block that holds a byte the environment reads or a scratch line, hands out no block, and gives the runtime
only what it owned, what was unmapped, or bytes of the objects (the blocks it frees), leaves `ProveState` and the
environment's reads as they were (`EnvGrown`): `prove_execution`'s early returns and its end.
-/

namespace ProverAsm.Prove.Exec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove

@[expose] public section

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {m : MachineData}

omit [Kraken.Labels] in
/-- A byte of a mapped range is mapped. -/
theorem mapped_of_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ h
  rwa [eq_add_off] at this

/-- **The bytes `ProveState` reads are data memory**, its live blocks mapped. -/
theorem ProveState.reads_mapped (h : ProveState σ T pool wp cell tb sc m) (hla : LiveApart σ m.dmem)
    {q : BitVec 64} (hq : ProveStateReads T pool wp cell tb sc m.dmem q) : (m.dmem.get? q).isSome := by
  obtain ⟨-, hpr, hin, ⟨-, hgm⟩, hrs, -, -⟩ := h
  rcases hq with h | h | h | h | ⟨r, hr, h⟩
  · exact ProverAsm.Runtime.PoolReady.reads_mapped hpr h
  · exact mapped_of_inRange hin.1 h
  · exact mapped_of_inRange hgm.1 h
  · obtain ⟨b, hb, hq⟩ := h
    unfold gPowBlocks at hb
    dsimp only at hb
    split at hb
    · rename_i h0
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      rcases hgm.2.2.2 with h3 | ⟨-, hbuf⟩
      · rw [h3.2] at h0
        cases h0
      · obtain ⟨buf, cap, u0, u1, -, -, hl, -⟩ := hbuf k (List.mem_range.mp hk)
        rw [ProverAsm.Contract.Layout.wordOf_usizeAt u1, ProverAsm.Contract.Layout.wordOf_usizeAt u0,
          BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
        exact mapped_of_inRange (hla.2.2 _ hl).1 hq
    · cases hb
  · exact mapped_of_inRange (hrs r hr).1 h

/-- **The bytes the environment reads are data memory**, `POOL`'s 16 bytes mapped. -/
theorem EnvReads.mapped (h : ProveState σ T pool wp cell tb sc m) (hla : LiveApart σ m.dmem)
    (hpm : Mapped m.dmem (addrOf poolLabel) 16) {q : BitVec 64} (hq : EnvReads T pool wp cell tb sc m.dmem q) :
    (m.dmem.get? q).isSome := by
  rcases hq with hq | hq
  · exact ProveState.reads_mapped h hla hq
  · have hp : ∀ {r}, ProveStateReads T pool wp cell tb sc m.dmem r → (m.dmem.get? r).isSome :=
      ProveState.reads_mapped h hla
    rcases hq with h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact hp (.inl (.inl (.inr (.inl h1))))
    · exact mapped_of_inRange hpm h1
    · exact hp (.inl (.inl (.inr (.inr (.inr (.inr h1))))))
    · exact hp (.inr (.inl h1))
    · exact hp (.inr (.inr (.inl h1)))
    · exact hp (.inr (.inr (.inr (.inl h1))))
    · exact hp (.inr (.inr (.inr (.inr h1))))

/-- **The environment at the return** of a run from `m0` to `m'` that changes memory only on the stack, the
objects `rs`, the runtime's memory and unmapped bytes, keeps the blocks that hold a byte `ProveState` reads and
the scratch lines, hands out no block, and gives the runtime only bytes it owned, unmapped bytes or bytes of `rs`. -/
theorem env_keep {S : Nat} {rs : List (BitVec 64 × Nat)} {σ' : RtState} {m' : MachineData}
    (hst : ProveState σ T pool wp cell tb sc m) (hla : LiveApart σ m.dmem)
    (hpm : Mapped m.dmem (addrOf poolLabel) 16) (hea : EnvApart S rs σ T pool wp cell tb sc m m.dmem)
    (hk : Kept m.dmem m'.dmem) {X : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem X)
    (hX : ∀ q, X q → scratchRet m S q ∨ InRegions rs q ∨ σ.own q ∨ (m.dmem.get? q).isNone)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions rs q)
    (hsub : ∀ b ∈ σ'.live, b ∈ σ.live)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, ProveStateReads T pool wp cell tb sc m.dmem q ∧ InRange b.1 b.2 q) ∨
      b ∈ sc.blocks T) → b ∈ σ'.live)
    (hhole : HoleKept m m') :
    ProveState σ' T pool wp cell tb sc m' ∧ EnvGrown σ σ' T pool wp cell tb sc m m'.dmem := by
  have hmapped : ∀ {q}, EnvReads T pool wp cell tb sc m.dmem q → (m.dmem.get? q).isSome :=
    EnvReads.mapped hst hla hpm
  have hagE : ∀ q, EnvReads T pool wp cell tb sc m.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hso q fun hx ↦ by
      obtain ⟨hno, hns, hnr⟩ := hea q hq
      rcases hX q hx with h | h | h | h
      · exact hns h
      · exact hnr h
      · exact hno h
      · have := hmapped hq
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hag : ∀ q, ProveStateReads T pool wp cell tb sc m.dmem q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq ↦ hagE q (.inl hq)
  have hown' : ∀ q, EnvReads T pool wp cell tb sc m.dmem q → ¬σ'.own q := fun q hq ho ↦ by
    obtain ⟨hno, -, hnr⟩ := hea q hq
    rcases hown q ho with h | h | h
    · exact hno h
    · have := hmapped hq
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hnr h
  refine ⟨hst.frame hk hag hkeep (fun b hb hb' ↦ absurd (hsub b hb) hb')
    (fun q hq ho ↦ absurd ho (hown' q (.inl hq))) hhole, fun q hq ↦ ?_⟩
  -- the reads in `m'` are the reads in `m`
  have hpsr := ProveStateReads.frame (d := m.dmem) (d' := m'.dmem) hag
  have hg := gPowBlocks_congr (d := m.dmem) (d' := m'.dmem) fun r hr ↦ hag r (.inr (.inr (.inl hr)))
  have hq0 : EnvReads T pool wp cell tb sc m.dmem q := by
    rcases hq with hq | hq
    · exact .inl ((hpsr q).mp hq)
    · refine .inr ?_
      unfold ProveUninitReads at hq ⊢
      rwa [hg] at hq
  exact ⟨hown' q hq0, .inl hq0⟩

end

end

end ProverAsm.Prove.Exec
