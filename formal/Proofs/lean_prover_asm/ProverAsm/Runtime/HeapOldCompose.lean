module

public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.DrainCounter

/-!
# A dispatch's heap gains only what its claims allocated (untrusted, standalone)

`HeapOldL` is lane A's per-claim `HeapOld` (`a-nttlin`'s `Pool.lean`), restated here because lane B's
`Pool.lean` does not have it: each block of the job's heap after a call was in the heap before it, was not live
before it, or was an old scratch line that is no scratch line after it.

This module composes it over a dispatch's claims, which `drain`'s contract would need to state `HeapOld` from
its entry to its return (HoHeapOld), WITHOUT changing a contract:

- `notLine_of_heap`: a block of the job's heap is no scratch line, by `JobHeap` (its bytes are in no scratch) and
  `RtAt` (a live block has a byte).
- `live_notRtMem`: a byte of a live block that is no scratch line is not in the memory the runtime may change
  (the runtime owns no byte of a live block, a live block is mapped, and it is apart from every nonempty line,
  each live by `TlsScratch`).
- `heapOld_rounds`: over any number of claims (none included), each with `RtStep`, the runtime's state and the
  scratches at its entry (`JobPre`), the per-claim `HeapOldL` (CONDITIONAL: lane B's `JobSpecInOr` does not give
  it) and `JobHeap` at its return, and the heap unchanged between a claim's return and the next claim's entry
  (`heap_rounds` for the counter): `HeapOldL` from the first claim's state to the last one's. Its invariant
  `OldLive` is RtStep's FORWARD preservation of the old live blocks that are no scratch line: they stay live and
  never become a LATER scratch line (a new line comes from the runtime's changeable memory, which holds no byte
  of such a block).
- `heapOld_zero`: no claim; `drain`'s own writes (its stack and the counter) touch neither the job's bytes nor
  its heap's blocks, so the heap reads the same (`HeapReads`).
-/

namespace ProverAsm.Runtime.HeapOldCompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainCounter

@[expose] public section

/-- Lane A's per-claim `HeapOld`, from `m` (the runtime at `σ`, the lines `lines`) to `m'` (the lines
`lines'`). -/
def HeapOldL (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (lines lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∀ b ∈ H m'.dmem, b ∈ H m.dmem ∨ b ∉ σ.live ∨
    ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines' k)

/-- A block of at least one byte holds its first byte. -/
theorem first_inRange {b : BitVec 64 × Nat} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  simp only [InRange, BitVec.sub_self, BitVec.toNat_zero]
  exact h

/-- A live block has at least one byte. -/
theorem pos_of_live {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) : 0 < b.2 :=
  (hla.2.2 b hb).2.2.2.2.1

/-- **A block of the job's heap is no scratch line**: its bytes are in no scratch (`JobHeap`), and it has a
byte (live, `RtAt`). -/
theorem notLine_of_heap [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {d : DataMem}
    {b : BitVec 64 × Nat} (hJH : JobHeap σ T tbs off lines H d) (hrt : RtAt rt σ d) (hb : b ∈ H d) :
    ∀ k < T, b ≠ lineBlock (lines k) := by
  intro k hk e
  have hl := hJH b hb
  have hin := first_inRange (pos_of_live hrt.2.1 hl.1)
  refine (hl.2 b.1 hin).2.2 k hk (.inr ?_)
  rw [← e]
  exact hin

/-- **A byte of a live block that is no scratch line is off the runtime's changeable memory**: the runtime
owns no byte of a live block, a live block is mapped, and it is apart from every nonempty line (live). -/
theorem live_notRtMem {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (hla : LiveApart σ d) (hts : ∀ j < T, 0 < (lines j).2 → lineBlock (lines j) ∈ σ.live)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hnl : ∀ j < T, b ≠ lineBlock (lines j)) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ RtMem σ T lines d p := by
  have e : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rintro (ho | hn | ⟨j, hj, hin⟩)
  · have := hla.1 b hb _ hp
    rw [e] at this
    exact this ho
  · have := (hla.2.2 b hb).1 _ hp
    rw [e, Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · have hpos : 0 < (lines j).2 := by
      rcases Nat.eq_zero_or_pos (lines j).2 with h0 | h0
      · simp only [lineBlock, h0, Nat.mul_zero, InRange] at hin
        exact absurd hin (Nat.not_lt_zero _)
      · exact h0
    have hl := hts j hj hpos
    exact not_inRange_both
      (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at h ⊢; omega) hla.2.1 hb hl (hnl j hj))
      (hla.2.2 b hb).2.1 (hla.2.2 _ hl).2.1 hp hin

/-- The old live blocks that are no scratch line at the dispatch's start (`σ0`, `lines0`) are live and no
scratch line at `σ` with `lines`. -/
def OldLive (σ0 : RtState) (T : Nat) (lines0 : Nat → BitVec 64 × Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) : Prop :=
  ∀ b ∈ σ0.live, (∀ j < T, b ≠ lineBlock (lines0 j)) → b ∈ σ.live ∧ ∀ j < T, b ≠ lineBlock (lines j)

/-- **`HeapOldL` over a dispatch's claims**, none included: claim `i` runs from `xs i` (the runtime at `σs i`, the
lines `ls i`) to `es (i + 1)` (`σs (i + 1)`, `ls (i + 1)`), with `RtStep`, `RtAt` and `TlsScratch` at its entry
(its `JobPre`), its `HeapOldL` (CONDITIONAL) and `JobHeap` at its return; between claims the heap is unchanged
(`H (xs i) = H (es i)`: `heap_rounds`). Then `HeapOldL` holds from `es 0` to `es k`, and the old live blocks
that were no scratch line stay live and never become a later scratch line (`OldLive`). -/
theorem heapOld_rounds [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} :
    ∀ (k : Nat) (es xs : Nat → MachineData) (σs : Nat → RtState) (ls : Nat → Nat → BitVec 64 × Nat),
      (∀ i < k, RtStep rt T tbs off (σs i) (ls i) (σs (i + 1)) (ls (i + 1)) (xs i) (es (i + 1)) ∧
        RtAt rt (σs i) (xs i).dmem ∧ TlsScratch (σs i) T tbs off (ls i) (xs i).dmem ∧
        HeapOldL H (σs i) T (ls i) (ls (i + 1)) (xs i) (es (i + 1)) ∧
        JobHeap (σs (i + 1)) T tbs off (ls (i + 1)) H (es (i + 1)).dmem ∧
        H (xs i).dmem = H (es i).dmem) →
      HeapOldL H (σs 0) T (ls 0) (ls k) (es 0) (es k) ∧ OldLive (σs 0) T (ls 0) (σs k) (ls k)
  | 0, _, _, _, _, _ => ⟨fun _ hb ↦ .inl hb, fun _ hb hnl ↦ ⟨hb, hnl⟩⟩
  | k + 1, es, xs, σs, ls, h => by
    obtain ⟨hold0, hold⟩ := heapOld_rounds k es xs σs ls fun i hi ↦ h i (by omega)
    obtain ⟨st, hrt, hts, hk, hj, hinc⟩ := h k (by omega)
    -- `OldLive` one claim on: live by `RtStep`; no new line, a new line being changeable memory
    have hold' : OldLive (σs 0) T (ls 0) (σs (k + 1)) (ls (k + 1)) := by
      intro b hb hnl0
      obtain ⟨hlive, hnl⟩ := hold b hb hnl0
      refine ⟨st.2.2.2.1 b hlive hnl, fun j hj e ↦ ?_⟩
      have hin := first_inRange (pos_of_live hrt.2.1 hlive)
      refine live_notRtMem hrt.2.1 (fun j hj hp ↦ (hts j hj).2.1 hp) hlive hnl hin
        (st.2.2.1 j hj b.1 ?_)
      rw [← e]
      exact hin
    refine ⟨fun b hb ↦ ?_, hold'⟩
    have hnl := notLine_of_heap hj st.1 hb
    -- an old live block that was no line is still live and no line: it is not a gained block
    have hold_old : b ∈ (σs 0).live → (¬ ∃ j < T, b = lineBlock (ls 0 j)) →
        b ∈ (σs k).live ∧ ∀ j < T, b ≠ lineBlock (ls k j) :=
      fun hb0 hl ↦ hold b hb0 fun j hj e ↦ hl ⟨j, hj, e⟩
    by_cases hb0 : b ∈ (σs 0).live
    swap
    · exact .inr (.inl hb0)
    by_cases hl : ∃ j < T, b = lineBlock (ls 0 j)
    · obtain ⟨j, hj', e⟩ := hl
      exact .inr (.inr ⟨j, hj', e, hnl⟩)
    rcases hk b hb with h' | h' | ⟨i, hi, e, -⟩
    · rw [hinc] at h'
      rcases hold0 b h' with h'' | h'' | ⟨j, hj', e', -⟩
      · exact .inl h''
      · exact absurd hb0 h''
      · exact absurd ⟨j, hj', e'⟩ hl
    · exact absurd (hold_old hb0 hl).1 h'
    · exact absurd e ((hold_old hb0 hl).2 i hi)

/-- **No claim**: `drain`'s own writes `X` (its stack, the counter) hold no byte of the job's bytes nor of its
heap's blocks, so the heap reads the same (`HeapReads`) and `HeapOldL` holds. -/
theorem heapOld_zero {H : DataMem → List (BitVec 64 × Nat)} {J X : BitVec 64 → Prop} {σ : RtState}
    {T : Nat} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (hH : HeapReads J H)
    (hJ : ∀ q, X q → ¬ J q) (hb : ∀ b ∈ H m.dmem, ∀ q, X q → ¬ InRange b.1 b.2 q)
    (hs : SameOutside m.dmem m'.dmem X) : HeapOldL H σ T lines lines' m m' := by
  intro b hb'
  rw [← heap_of_ctr hH hJ hb hs] at hb'
  exact .inl hb'

/-- `heapOld_zero`'s separation at `drain`'s entry from its premises: the stack apart from the job's bytes and
from its heap's blocks (`HeapPre`), the counter by `CounterSep`. -/
theorem drainWrites_off [Kraken.Labels] {S T : Nat} {σ : RtState} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {J : BitVec 64 → Prop}
    {m : MachineData} {ctr : BitVec 64 → Prop} (hpre : HeapPre S σ T tbs off lines H m)
    (hJs : ∀ p, scratchRet m S p → ¬ J p) (hJc : ∀ q, ctr q → ¬ J q)
    (hbc : ∀ b ∈ H m.dmem, ∀ q, ctr q → ¬ InRange b.1 b.2 q) :
    (∀ q, scratchRet m S q ∨ ctr q → ¬ J q) ∧
      ∀ b ∈ H m.dmem, ∀ q, scratchRet m S q ∨ ctr q → ¬ InRange b.1 b.2 q :=
  ⟨fun q hq ↦ hq.elim (hJs q) (hJc q), fun b hb q hq hin ↦
    hq.elim (fun h ↦ hpre.2 b hb q hin h) (fun h ↦ hbc b hb q h hin)⟩

end

end ProverAsm.Runtime.HeapOldCompose
