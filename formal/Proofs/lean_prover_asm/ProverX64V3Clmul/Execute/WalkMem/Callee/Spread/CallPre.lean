module

public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldLk
public import ProverX64V3Clmul.Execute.WalkMem.MemCallLk
public import ProverX64V3Clmul.Field.Inv.Ops
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `Mem::spread` (x86-64): a call on the `Mem` from the body

`SInv.callPre`: at a call from the body (RSP at the frame's base `F`, `352` below the entry's), the
callee's `MemCallPre` with the callees' stack `S`: the runtime's precondition on the stack below
`F` (inside the entry's), the `Mem` held, the constants, the vtable and `TABLE` as at the entry
(none of their bytes one a run hands out), the `Mem`'s regions apart from the stack.

- `SCtx.Pre.stackSub`: the callees' stack inside the entry's;
- `SInv.notOwn`: a byte of data memory, not the runtime's at the start nor a block's, is not the
  runtime's now;
- `SInv.agreeRo`: read-only data apart from the start's `Mem`, from its stack and off `TABLE` keeps
  its bytes;
- `hintsConsts_keep`: the constants, their bytes kept, none the runtime's.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome scratchRet_iff
  toNat_sub_of_le)

open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte)

public section

variable [Kraken.Labels]

/-- **The constants**, their bytes kept where mapped, none the runtime's, for a stack inside. -/
theorem hintsConsts_keep {σ σ' : RtState} {m m' : MachineData} {n n' : Nat}
    (h : HintsConsts σ m n)
    (hag : ∀ p, ConstByte p → (m.dmem.get? p).isSome → m'.dmem.get? p = m.dmem.get? p) (hown : ∀ p, ConstByte p → ¬ σ'.own p)
    (hn : n ≤ (rspOf m).toNat) (hn' : n' ≤ (rspOf m').toNat)
    (h1 : (rspOf m).toNat - n ≤ (rspOf m').toNat - n') (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) :
    HintsConsts σ' m' n' := by
  obtain ⟨hl, ⟨hf, ⟨hem, he⟩, het⟩, hfa⟩ := h
  have own : ∀ {a len}, (∀ i < len, ConstByte (a + BitVec.ofNat 64 i)) → ConstArea σ m n a len →
      ConstArea σ' m' n' a len := fun hc hca ↦
    ⟨hca.1, (hca.of_stack hn hn' h1 h2).2.1, fun i hi ↦ hown _ (hc i hi)⟩
  have hec : ∀ i < 8, ConstByte (Hints.errnoSlot + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inr (inRange_off0 hi))
  refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨fun i hi ↦ by
      rw [hag _ (hec i hi) (hem i hi)]; exact hem i hi, own hec he⟩, het⟩,
    own (fun i hi ↦ .inr (.inl (inRange_off0 hi))) hfa⟩
  · obtain ⟨hb, hal, hca⟩ := hl l hlm
    have hc : ∀ i < 16, ConstByte (addrOf l + BitVec.ofNat 64 i) := fun i hi ↦
      .inl ⟨l, hlm, inRange_off0 hi⟩
    refine ⟨BytesAt.of_agree hb fun i hi ↦ hag _ (hc i (by simpa [Field.Inv.spillBytes] using hi))
      (by rw [hb i hi]; rfl), hal, own hc hca⟩
  · refine kword_of_agree (hf j hj i hi) fun t ht ↦ hag _ (.inr (.inl ?_)) ?_
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
    · rw [hf j hj i hi t (by simpa using ht)]; rfl

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
