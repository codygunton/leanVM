module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Fresh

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

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- The frame's base as a number. -/
theorem SCtx.Pre.F_toNat (hP : c.Pre) : c.F.toNat = (rspOf c.m0).toNat - 352 := by
  have := hP.1.rt.1.1
  exact toNat_sub_of_le (S := 352) (by unfold SCtx.T at this; omega)

/-- **The callees' stack inside the entry's**, RSP at the frame's base. -/
theorem SCtx.Pre.stackSub (hP : c.Pre) (hrsp : rspOf m = c.F) {p : BitVec 64}
    (hp : scratchRet m c.S p) : scratchRet c.m0 c.T p := by
  obtain ⟨hT, htop, -⟩ := hP.1.rt.1
  have hF := hP.F_toNat
  unfold SCtx.T at hT ⊢
  rw [scratchRet_iff (by rw [hrsp, hF]; omega) (by rw [hrsp, hF]; omega), hrsp, hF] at hp
  rw [scratchRet_iff hT htop]
  omega

/-- The callees' stack as a number: below `F`, from the entry's stack's bottom. -/
theorem SCtx.Pre.sub_toNat (hP : c.Pre) (hrsp : rspOf m = c.F) :
    (rspOf m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.T ∧
      (rspOf m).toNat = (rspOf c.m0).toNat - 352 := by
  have hT := hP.1.rt.1.1
  have hF := hP.F_toNat
  unfold SCtx.T at hT ⊢
  rw [hrsp, toNat_sub_of_le (by rw [hF]; omega), hF]
  omega

/-- **A range apart from the entry's stack is apart from the callees'.** -/
theorem SCtx.Pre.apartSub (hP : c.Pre) (hrsp : rspOf m = c.F) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8)) :
    Apart a n (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8) := by
  obtain ⟨h1, h2⟩ := hP.sub_toNat hrsp
  have h0 : (rspOf c.m0 - BitVec.ofNat 64 c.T).toNat = (rspOf c.m0).toNat - c.T :=
    toNat_sub_of_le hP.1.rt.1.1
  unfold Apart at h ⊢
  rw [h0] at h
  rw [h1]
  unfold SCtx.T at *
  omega

/-- **Not the runtime's now**: data memory at the start, neither the runtime's nor a block's. -/
theorem SInv.notOwn (h : SInv c s tmp m) {p : BitVec 64} (ho : ¬ c.σ0.own p)
    (hm : (c.m0.dmem.get? p).isSome) (hB : ¬ InRegions c.B0 p) : ¬ s.σ.own p := fun h' ↦ by
  rcases h.own h' with h' | h' | h'
  · exact ho h'
  · exact not_isNone_of_isSome hm h'
  · exact hB h'

/-- **Read-only data keeps its bytes**: data memory not the runtime's, apart from the start's `Mem`
and its stack, off the result and `TABLE`'s memory now. -/
theorem SInv.agreeRo (h : SInv c s tmp m) (hP : c.Pre) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n) (ho : ∀ i < n, ¬ c.σ0.own (a + BitVec.ofNat 64 i))
    (hm : ∀ i < n, (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome)
    (hap : ∀ r ∈ memRegions c.ma c.hm0 c.x0, Apart a n r.1 r.2)
    (hst : Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8))
    (hT : OffTable s.tb [(a, n)])
    (hout : ∀ i < n, ¬ InRange c.out SegWalk.errBytes (a + BitVec.ofNat 64 i)) {i : Nat}
    (hi : i < n) :
    m.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  have H0 := hP.1.held
  have hin := SegWalk.inRange_of_lt a hi
  refine h.agree hnw ho hm (fun j hj ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' hnw
      (H0.disj.1 b (List.mem_cons_of_mem _ hb)) (hap b (List.mem_cons_of_mem _ hb))
      (SegWalk.inRange_of_lt a hj) hpb) hT (fun j hj hw ↦ ?_) i hi
  rcases hw with hw | hw | hw
  · have hsr : scratchRet c.m0 c.T (a + BitVec.ofNat 64 j) := by
      unfold scratch at hw; unfold scratchRet
      unfold InRange at hw ⊢; omega
    exact not_inRange_of_apart' hnw (Calib.frame_noWrap hP.1.rt.1) hst
      (SegWalk.inRange_of_lt a hj) hsr
  · exact not_inRange_of_apart' hnw (H0.disj.1 _ List.mem_cons_self) (hap _ List.mem_cons_self)
      (SegWalk.inRange_of_lt a hj) hw
  · exact hout j hj hw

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
