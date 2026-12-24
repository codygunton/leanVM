module

public import ProverAsm.Contract.Prove.EnvFrame
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Prove.Exec.TraceFrame

/-!
# `prove_execution`'s environment at its return (B2.7)

The bytes the environment reads are data memory (`ProveState`'s last conjunct). A run that changes memory only on the
stack, the call's objects, the runtime's memory and unmapped bytes (`env_keep`'s `X`), keeps every block that holds a
byte `ProveState` reads or a scratch line, hands out only blocks of bytes the runtime owned or that were unmapped, and
gives the runtime only what it owned, what was unmapped, or bytes of the objects (the blocks it frees), leaves
`ProveState` and the environment's reads as they were (`EnvGrown`): `prove_execution`'s early returns and its end
(where the proof's buffers are handed out).
-/

namespace ProverAsm.Prove.Exec

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Prove

@[expose] public section

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {m : MachineData}

omit [Kraken.Labels] in
/-- Two ranges whose bytes differ are apart. -/
theorem apart_of_bytes' {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (hd : ∀ i < n, ∀ j < k, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b k := by
  refine Classical.byContradiction fun h ↦ ?_
  obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := NativeRustcX64.Sym.Cfg.common_of_not_apart hn hk h
  obtain ⟨i, hi, rfl⟩ := NativeRustcX64.Sym.Cfg.addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := NativeRustcX64.Sym.Cfg.addr_of_range h3 h4
  exact hd i hi j hj hj'

/-- **The environment at the return** of a run from `m` to `m'` that changes memory only on the stack, the
objects `rs`, the runtime's memory and unmapped bytes, keeps the blocks that hold a byte `ProveState` reads and
the scratch lines, hands out only blocks of bytes the runtime owned or that were unmapped (`hsub`), and gives the
runtime only bytes it owned, unmapped bytes or bytes of `rs`. -/
theorem env_keep {S : Nat} {rs : List (BitVec 64 × Nat)} {σ' : RtState} {m' : MachineData}
    (hst : ProveState σ T pool wp cell tb sc m) (hea : EnvApart S rs σ T pool wp cell tb sc m m.dmem)
    (hk : Kept m.dmem m'.dmem) {X : BitVec 64 → Prop} (hso : SameOutside m.dmem m'.dmem X)
    (hX : ∀ q, X q → scratchRet m S q ∨ InRegions rs q ∨ σ.own q ∨ (m.dmem.get? q).isNone)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions rs q)
    (hsub : ∀ b ∈ σ'.live, b ∈ σ.live ∨
      0 < b.2 ∧ ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, ProveStateReads T pool wp cell tb sc m.dmem q ∧ InRange b.1 b.2 q) ∨
      b ∈ sc.blocks T) → b ∈ σ'.live)
    (hhole : HoleKept m m') (hro : ∀ r ∈ proveRo, 0 < r.2) :
    ProveState σ' T pool wp cell tb sc m' ∧ EnvGrown σ σ' T pool wp cell tb sc m m'.dmem := by
  have hmapped : ∀ {q}, EnvReads T pool wp cell tb sc m.dmem q → (m.dmem.get? q).isSome :=
    fun hq ↦ hst.2.2.2.2.2.2.2 _ hq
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
  -- a block handed out since `m` is apart from the read-only data, whose bytes are mapped and not the runtime's
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ r ∈ proveRo, Apart r.1 r.2 b.1 b.2 := fun b hb hbn r hr ↦ by
    rcases hsub b hb with h | ⟨hpos, hb'⟩
    · exact absurd h hbn
    refine apart_of_bytes' (hro r hr) hpos fun i hi j hj e ↦ ?_
    have hq : EnvReads T pool wp cell tb sc m.dmem (r.1 + BitVec.ofNat 64 i) :=
      .inl (.inr (.inr (.inr (.inr ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩))))
    rcases hb' j hj with h | h
    · exact (hea _ hq).1 (e ▸ h)
    · have := hmapped hq
      rw [e, Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨hst.frame hk hag hkeep hnew (fun q hq ho ↦ absurd ho (hown' q (.inl hq))) hhole, fun q hq ↦ ?_⟩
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
