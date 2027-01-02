module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Pre
import all ProverAsm.Runtime.Sites.Cpu

/-!
# The witness of `finish`'s two passes: `L608` and `L731`

`mem L 1` is the memory when the fixups have joined (`L608`): output `j`'s fixup is added to its row's first count (`4 + (3 + j)`), `IN_TASK` is set,
and worker `1`'s scratch has one line. `mem L 2` is the memory when the count pass has joined (`L731`): the run's count `5` and the outputs' `2` each
have become `5 + 2 L` and `5 + 2 j`; the buffer with the outputs' counts' addresses, and its words in the frame, are there; worker `1`'s scratch has two
lines, in a new block.

`fixOut`, `cntOut`: both passes' posts hold of them. `rows_after`: in the rows that `RowSet::append` then writes, output `j`'s first count is `7 + j` (a
fixup's word), and its `bytecode_read` is `1 + (5 + 2 j)` (a count's word). `stages_differ`: the three stages' memories, runtime states and lines are
distinct.

This is a STATIC witness: three states that meet the premises. It is not a run through the two passes.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts rowVal)

@[expose] public section

attribute [local instance] witLabels

variable {L s : Nat}

/-! ## The stages' words -/

/-- The bytes that differ between `L567` and `L608`: `IN_TASK`, worker `1`'s scratch, the fixups' counts. -/
def S01 (L n : Nat) : Prop :=
  n = 0x10348 ∨ (0x10408 ≤ n ∧ n < 0x10418) ∨ ∃ j < L, 0x40000 + 1024 * j + 0x88 ≤ n ∧ n < 0x40000 + 1024 * j + 0x8C

/-- The bytes that differ between `L608` and `L731`: the counts, worker `1`'s scratch, the buffer's words in the frame, the buffer. -/
def S12 (L n : Nat) : Prop :=
  (0x10E00 ≤ n ∧ n < 0x10E04) ∨ (0x10408 ≤ n ∧ n < 0x10418) ∨ (0x20210 ≤ n ∧ n < 0x20220) ∨
    (∃ j < L, 0x40000 + 1024 * j ≤ n ∧ n < 0x40000 + 1024 * j + 4) ∨ (0x58000 ≤ n ∧ n < 0x58000 + 8 * L)

/-- A digit above a value is `0`. -/
theorem small {V k r : Nat} (h : V < 256 ^ k) (hr : k ≤ r) : V / 256 ^ r = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hr))

theorem val_heap {w : Nat} (h : 0x58000 ≤ w) : val L s w = heapVal L s (w - 0x58000) := by
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The aligned words that depend on the stage. -/
theorem val_cases (L s s' w : Nat) : val L s w = val L s' w ∨ w = 0x10E00 ∨ w = 0x10348 ∨ w = 0x10408 ∨ w = 0x10410 ∨ w = 0x20210 ∨ w = 0x20218 ∨
    (∃ j < 96, w = 0x40000 + 1024 * j + 0 ∨ w = 0x40000 + 1024 * j + 0x88) ∨ 0x58000 ≤ w := by
  by_cases h1 : w < 0x1F000
  · by_cases e1 : w = 0x10E00
    · exact .inr (.inl e1)
    by_cases e2 : w = 0x10348
    · exact .inr (.inr (.inl e2))
    by_cases e3 : w = 0x10408
    · exact .inr (.inr (.inr (.inl e3)))
    by_cases e4 : w = 0x10410
    · exact .inr (.inr (.inr (.inr (.inl e4))))
    refine .inl ?_
    rw [val, val, ite_eq_left h1, ite_eq_left h1, lowVal, lowVal]
    simp only [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4]
  by_cases h2 : w < 0x20000
  · exact .inl (by rw [val, val, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2])
  by_cases h3 : w < 0x30000
  · by_cases e1 : w = 0x20210
    · exact .inr (.inr (.inr (.inr (.inr (.inl e1)))))
    by_cases e2 : w = 0x20218
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl e2))))))
    refine .inl ?_
    have e1' : ¬ w - 0x20000 = 528 := by omega
    have e2' : ¬ w - 0x20000 = 536 := by omega
    rw [val, val, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left h3, ite_eq_left h3, frameVal, frameVal]
    simp only [ite_eq_right e1', ite_eq_right e2']
  by_cases h4 : w < 0x40000
  · exact .inl (by rw [val, val, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, ite_eq_left h4,
      ite_eq_left h4])
  by_cases h5 : w < 0x58000
  · by_cases e1 : (w - 0x40000) % 1024 = 0
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(w - 0x40000) / 1024, by omega, .inl (by omega)⟩)))))))
    by_cases e2 : (w - 0x40000) % 1024 = 0x88
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(w - 0x40000) / 1024, by omega, .inr (by omega)⟩)))))))
    refine .inl ?_
    rw [val, val, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h3, ite_eq_right h3, ite_eq_right h4, ite_eq_right h4,
      ite_eq_left h5, ite_eq_left h5, itemVal, itemVal]
    simp only [ite_eq_right e1, ite_eq_right e2]
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega))))))))

/-- **`L608`'s bytes are `L567`'s** but for `S01`. -/
theorem same01 {q : BitVec 64} (h : ¬ S01 L q.toNat) : (mem L 1).get? q = (mem L 0).get? q := by
  refine get_same ?_
  generalize q.toNat = n at h ⊢
  rcases val_cases L 1 0 (n / 8 * 8) with e | e | e | e | e | e | e | ⟨j, hj, e | e⟩ | e
  · rw [e]
  · rw [e, show val L 1 0x10E00 = val L 0 0x10E00 from rfl]
  · have hr : 1 ≤ n % 8 := by unfold S01 at h; omega
    rw [e, show val L 1 0x10348 = 1 from rfl, show val L 0 0x10348 = 0 from rfl, small (k := 1) (by decide) hr, Nat.zero_div]
  · exact absurd (.inr (.inl (by omega))) h
  · exact absurd (.inr (.inl (by omega))) h
  · rw [e, show val L 1 0x20210 = val L 0 0x20210 from rfl]
  · rw [e, show val L 1 0x20218 = val L 0 0x20218 from rfl]
  · rw [e, val_item hj (by decide), val_item hj (by decide)]
    have : ∀ s, s ≠ 2 → itemVal L s j 0 = 2 := fun s hs ↦ by rw [itemVal, ite_eq_left rfl, ite_eq_right fun h ↦ hs h.1]
    rw [this 1 (by decide), this 0 (by decide)]
  · rw [e, val_item hj (by decide), val_item hj (by decide)]
    have h0 : itemVal L 0 j 0x88 = 4 := rfl
    have h1 : itemVal L 1 j 0x88 = if 1 ≠ 0 ∧ j < L then 7 + j else 4 := rfl
    rw [h0, h1]
    by_cases hl : j < L
    · have hr : 4 ≤ n % 8 := by
        have : ¬ (0x40000 + 1024 * j + 0x88 ≤ n ∧ n < 0x40000 + 1024 * j + 0x8C) := fun hn ↦ h (.inr (.inr ⟨j, hl, hn⟩))
        omega
      rw [ite_eq_left ⟨by decide, hl⟩, small (k := 4) (by omega) hr, small (k := 4) (by decide) hr]
    · rw [ite_eq_right fun h ↦ hl h.2]
  · have : ∀ s, s ≠ 2 → val L s (n / 8 * 8) = 0 := fun s hs ↦ by rw [val_heap e, heapVal, ite_eq_right fun h ↦ hs h.1]
    rw [this 1 (by decide), this 0 (by decide)]

/-- **`L731`'s bytes are `L608`'s** but for `S12`. -/
theorem same12 (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : ¬ S12 L q.toNat) : (mem L 2).get? q = (mem L 1).get? q := by
  refine get_same ?_
  generalize q.toNat = n at h ⊢
  rcases val_cases L 2 1 (n / 8 * 8) with e | e | e | e | e | e | e | ⟨j, hj, e | e⟩ | e
  · rw [e]
  · have hr : 4 ≤ n % 8 := by
      have : ¬ (0x10E00 ≤ n ∧ n < 0x10E04) := fun hn ↦ h (.inl hn)
      omega
    rw [e, show val L 2 0x10E00 = 5 + 2 * L from rfl, show val L 1 0x10E00 = 5 from rfl, small (k := 4) (by omega) hr, small (k := 4) (by decide) hr]
  · rw [e, show val L 2 0x10348 = val L 1 0x10348 from rfl]
  · exact absurd (.inr (.inl (by omega))) h
  · exact absurd (.inr (.inl (by omega))) h
  · exact absurd (.inr (.inr (.inl (by omega)))) h
  · exact absurd (.inr (.inr (.inl (by omega)))) h
  · rw [e, val_item hj (by decide), val_item hj (by decide)]
    have h1 : itemVal L 1 j 0 = 2 := by rw [itemVal, ite_eq_left rfl, ite_eq_right fun h ↦ absurd h.1 (by decide)]
    have h2 : itemVal L 2 j 0 = if 2 = 2 ∧ j < L then 5 + 2 * j else 2 := rfl
    rw [h1, h2]
    by_cases hl : j < L
    · have hr : 4 ≤ n % 8 := by
        have : ¬ (0x40000 + 1024 * j ≤ n ∧ n < 0x40000 + 1024 * j + 4) := fun hn ↦ h (.inr (.inr (.inr (.inl ⟨j, hl, hn⟩))))
        omega
      rw [ite_eq_left ⟨rfl, hl⟩, small (k := 4) (by omega) hr, small (k := 4) (by decide) hr]
    · rw [ite_eq_right fun h ↦ hl h.2]
  · rw [e, val_item hj (by decide), val_item hj (by decide)]
    have : ∀ s, s ≠ 0 → itemVal L s j 0x88 = if j < L then 7 + j else 4 := fun s hs ↦ by
      show (if s ≠ 0 ∧ j < L then 7 + j else 4) = _
      by_cases hl : j < L
      · rw [ite_eq_left ⟨hs, hl⟩, ite_eq_left hl]
      · rw [ite_eq_right fun h ↦ hl h.2, ite_eq_right hl]
    rw [this 2 (by decide), this 1 (by decide)]
  · have h1 : val L 1 (n / 8 * 8) = 0 := by rw [val_heap e, heapVal, ite_eq_right fun h ↦ absurd h.1 (by decide)]
    have h2 : val L 2 (n / 8 * 8) = 0 := by
      rw [val_heap e, heapVal, ite_eq_right fun hn ↦ h (.inr (.inr (.inr (.inr ?_))))]
      have := hn.2
      omega
    rw [h1, h2]

/-- A `u32` at the start of a word below `2 ^ 32`. -/
theorem u32_mod {V : Nat} (h : V < 2 ^ 32) : V / 256 ^ 0 % 256 ^ 4 = V := by
  rw [Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt h

/-- Output `j`'s count: `2`, then serial. -/
theorem cnt1 (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : WordAt (mem L 1) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)) 4 2 :=
  itemN 0 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) (by
    rw [show itemVal L 1 j 0 = 2 by rw [itemVal, ite_eq_left rfl, ite_eq_right fun h ↦ absurd h.1 (by decide)], u32_mod (by decide)])

theorem cnt2 (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : WordAt (mem L 2) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)) 4 (5 + 2 * j) :=
  itemN 0 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) (by
    rw [show itemVal L 2 j 0 = 5 + 2 * j by rw [itemVal, ite_eq_left rfl, ite_eq_left ⟨rfl, hj⟩], u32_mod (by omega)])

/-- The run's count: `5`, then the total. -/
theorem tot1 : WordAt (mem L 1) 0x10E00#64 4 5 :=
  word (by decide) (by rw [show val L 1 ((0x10E00#64 : BitVec 64).toNat / 8 * 8) = 5 from rfl]; rfl)
theorem tot2 (hL : 0 < L ∧ L ≤ 65) : WordAt (mem L 2) 0x10E00#64 4 (5 + 2 * L) :=
  word (by decide) (by rw [show val L 2 ((0x10E00#64 : BitVec 64).toNat / 8 * 8) = 5 + 2 * L from rfl]; exact u32_mod (by omega))

/-- The row's first count: `4`, then with its fixup. -/
theorem fix0 (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : WordAt (mem L 0) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) 4 4 :=
  itemN 0x88 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) (by rw [show itemVal L 0 j 0x88 = 4 from rfl, u32_mod (by decide)])
theorem fix1 (hL : 0 < L ∧ L ≤ 65) (hs : s ≠ 0) {j : Nat} (hj : j < L) :
    WordAt (mem L s) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) 4 (7 + j) :=
  itemN 0x88 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) (by
    rw [show itemVal L s j 0x88 = 7 + j from ite_eq_left (c := s ≠ 0 ∧ j < L) ⟨hs, hj⟩, u32_mod (by omega)])

/-! ## From one stage to a later one -/

/-- Worker `1`'s lines, by address. -/
def LineAt (s n : Nat) : Prop := (s = 1 ∧ 0x58400 ≤ n ∧ n < 0x58440) ∨ (s = 2 ∧ 0x58440 ≤ n ∧ n < 0x584C0)

theorem line_of {q : BitVec 64} (h : LineAt s q.toNat) : InRange (lineBlock (lns s 1)).1 (lineBlock (lns s 1)).2 q := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x58400#64) (n := 64) (by decide)).2 h
  · exact (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x58440#64) (n := 128) (by decide)).2 h

/-- The runtime's memory at a stage: its own, or a line. -/
theorem rtMem_of {q : BitVec 64} (h : ((0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x58000 ≤ q.toNat ∧ q.toNat < 0x59000 ∧ ¬ Taken L s q.toNat)) ∨
    LineAt s q.toNat) : RtMem (sig L s) 2 (lns s) (mem L s) q :=
  h.elim .inl fun h ↦ .inr (.inr ⟨1, by decide, line_of h⟩)

/-- `CallSince`, where the workers' array and its pointer and the workers' `WORKER_ID` words are as they were. -/
private theorem since_of_agree {T : Nat} {pool wp : BitVec 64} {rs : List (BitVec 64 × Nat)} {σ σ1 : RtState} {l l1 : Nat → BitVec 64 × Nat} {d d1 : DataMem} (hk : KeptOff (Loose σ T l rs d) d d1) (ho : ∀ q, σ1.own q → Loose σ T l rs d q)
    (hl : ∀ w < T, ∀ q, InRange (lineBlock (l1 w)).1 (lineBlock (l1 w)).2 q → Loose σ T l rs d q) (ht : SameThreads σ σ1)
    (hnw : NoWrap wp (workerBytes * T))
    (ha : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q → d1.get? q = d.get? q)
    (hid : ∀ q i, 0 < i → i < T → InRange (σ.tls i + addrOf workerIdDtpoffLabel) 8 q → d1.get? q = d.get? q) :
    CallSince T pool wp rs σ l d σ1 l1 d1 := by
  have hin : ∀ i < T, ∀ o n, o + n ≤ workerBytes → ∀ j < n,
      InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) := by
    intro i hi o n ho j hj
    have h1 : workerBytes * i + workerBytes ≤ workerBytes * T := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    unfold NoWrap at hnw
    unfold InRange
    rw [add_ofNat_add, toNat_add_ofNat_sub wp (by omega)]
    omega
  refine ⟨hk, ho, hl, ht, wordOf_congr fun j hj ↦ ha _ (.inl ?_), fun i hi hs ↦ .inl ⟨hs.of_agree fun j hj ↦ (ha _ (.inr ?_)).symm, ?_⟩,
    fun h i h0 hi hw ↦ (h i h0 hi (hw.of_agree fun j hj ↦ (ha _ (.inr ?_)).symm)).of_agree fun j hj ↦ hid _ i h0 hi (by unfold InRange; bv_omega)⟩
  · unfold InRange
    rw [toNat_add_ofNat_sub _ (by omega)]
    exact hj
  · exact hin i hi workerOnce 4 (by decide) j hj
  · unfold threadOf
    congr 1
    exact wordOf_congr fun j hj ↦ ha _ (.inr (hin i hi 0 8 (by decide) j hj))
  · exact hin i hi workerOnce 4 (by decide) j hj

/-- **`RtReach` from a stage to a later one**: what a block had before is had after, or was a line; what a block has after was the runtime's, or a
line's. -/
theorem reach_of (hL : 0 < L ∧ L ≤ 65) {s' : Nat} (hT : ∀ n, Taken L s n → Taken L s' n ∨ LineAt s n) (hN : ∀ n, Taken L s' n → ¬ Taken L s n ∨ LineAt s n)
    (hK : ∀ b ∈ heap L s, b = lineBlock (lns s 1)) (hA : ∀ q : BitVec 64, 0x12000 ≤ q.toNat ∧ q.toNat < 0x12430 → (mem L s').get? q = (mem L s).get? q) :
    RtReach 2 0x12000#64 0x12300#64 (sig L s) (lns s) (mem L s) (sig L s') (lns s') (mem L s') := by
  have hown : ∀ q, (sig L s').own q → RtMem (sig L s) 2 (lns s) (mem L s) q := fun q h ↦ by
    rcases own_iff h with h | ⟨h1, h2, h3⟩
    · exact rtMem_of (.inl (.inl h))
    · by_cases ht : Taken L s q.toNat
      · exact rtMem_of (.inr ((hT _ ht).resolve_left h3))
      · exact rtMem_of (.inl (.inr ⟨h1, h2, ht⟩))
  have hnew : ∀ q : BitVec 64, 0x58000 ≤ q.toNat ∧ q.toNat < 0x59000 → Taken L s' q.toNat → RtMem (sig L s) 2 (lns s) (mem L s) q := fun q h ht ↦
    rtMem_of ((hN _ ht).imp (fun h' ↦ .inr ⟨h.1, h.2, h'⟩) id)
  have hln : ∀ i < 2, ∀ q, InRange (lineBlock (lns s' i)).1 (lineBlock (lns s' i)).2 q → RtMem (sig L s) 2 (lns s) (mem L s) q := fun i _ q hq ↦ by
    have := (line_iff hq).2
    exact hnew q (by omega) (by unfold Taken; omega)
  have hag : ∀ q, InRange (0x12000#64 + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange 0x12300#64 (workerBytes * 2) q → (mem L s').get? q = (mem L s).get? q :=
    fun q hq ↦ hA q (by
      rcases hq with hq | hq
      · have := rg (a := 0x12240#64) (n := 8) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega
      · have := rg (a := 0x12300#64) (n := 48) hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega)
  -- Worker `1`'s `WORKER_ID`, a low word that no stage changes.
  have hid : ∀ q i, 0 < i → i < 2 → InRange ((sig L s).tls i + addrOf workerIdDtpoffLabel) 8 q → (mem L s').get? q = (mem L s).get? q := fun q i h0 hi hx ↦ by
    rcases wid_iff hi hx with ⟨hi0, -, -⟩ | ⟨-, h1, h2⟩
    · omega
    · exact (get_same (by rw [show q.toNat / 8 * 8 = 0x10440 by omega]; rfl)).symm
  refine ⟨fun q _ hq ↦ kept q hq, hown, hln, fun b hb hn q hq ↦ ?_, fun b hb hn ↦ ?_, ⟨rfl, rfl⟩, fun _ ↦ ⟨since_of_agree (fun q _ hq ↦ kept q hq)
    (fun q h ↦ .inl (hown q h)) (fun i hi q h ↦ .inl (hln i hi q h)) ⟨rfl, rfl⟩ (by unfold NoWrap; decide) hag hid, idle⟩⟩
  · rcases mem_blocks.1 hb with h | h
    · have hb' := heap_bound hL h
      have := rg hq (by omega)
      exact hnew q (by omega) (hb'.2.2.2 _ this.1 this.2)
    · exact absurd (mem_blocks.2 (.inr h)) hn
  · rcases mem_blocks.1 hb with h | h
    · exact absurd (hK b h) (hn 1 (by decide))
    · exact mem_blocks.2 (.inr h)

theorem reach01 (hL : 0 < L ∧ L ≤ 65) : RtReach 2 0x12000#64 0x12300#64 (sig L 0) (lns 0) (mem L 0) (sig L 1) (lns 1) (mem L 1) :=
  reach_of hL (fun n h ↦ by unfold Taken at h; omega) (fun n _ ↦ .inl fun h ↦ by unfold Taken at h; omega) (fun b hb ↦ by cases hb)
    fun q hq ↦ same01 (by rintro (h | h | ⟨j, -, h⟩) <;> omega)

theorem reach12 (hL : 0 < L ∧ L ≤ 65) : RtReach 2 0x12000#64 0x12300#64 (sig L 1) (lns 1) (mem L 1) (sig L 2) (lns 2) (mem L 2) :=
  reach_of hL (fun n h ↦ .inr (by unfold Taken at h; unfold LineAt; omega)) (fun n h ↦ .inl fun h' ↦ by unfold Taken at h h'; omega)
    (fun b hb ↦ List.mem_singleton.1 hb) fun q hq ↦ same12 hL (by rintro (h | h | h | ⟨j, -, h⟩ | h) <;> omega)

/-! ## The fixups -/

theorem frame_toNat {o : Nat} (h : o < 2448) : (0x20000#64 + BitVec.ofNat 64 o).toNat = 0x20000 + o := by bv_omega

/-- A byte of worker `1`'s scratch's cell. -/
theorem cell1_in {q : BitVec 64} (h : 0x10408 ≤ q.toNat ∧ q.toNat < 0x10418) : InRange (scratchCell (tls 1) 0) scratchCellBytes q :=
  (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x10400#64) (n := 40) (by decide)).2 (by simp only [BitVec.toNat_ofNat]; omega)

theorem rmw_word {a : BitVec 64} {δ v : Nat} {d : DataMem} (h : WordAt d a 4 v) (hv : v + δ < 256 ^ 4) :
    WordAt (rmw32 a δ d) a 4 (v + δ) := wordAt_of_digits hv fun i hi ↦ by
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  rw [get?_rmw32, ite_eq_left (by unfold InRange; omega), e, h.2]
  rfl

/-- **The fixups' post holds** of `mem L 1`. -/
theorem fixOut (hL : 0 < L ∧ L ≤ 65) : (F L).FixOut rt (sig L 1) (lns 1) (mem L 1) where
  reach := reach01 hL
  rt := rtAt hL
  tls := tlsScratch hL
  frame o ho := by
    have h : o < 448 ∨ 536 + 8 ≤ o ∧ o < 2448 := by omega
    refine same01 ?_
    show ¬ S01 L (0x20000#64 + BitVec.ofNat 64 o).toNat
    rw [frame_toNat (by omega)]
    rintro (h' | h' | ⟨j, -, h'⟩) <;> omega
  bytes q hG := by
    refine ⟨fun j hj hq ↦ ?_, fun hn ↦ same01 ?_⟩
    · have hj : j < L := hj
      have hr := seg_iff (by omega) hq
      have ht := it_toNat hL hj 0x88 (by decide)
      have h1 := fix1 hL (s := 1) (by decide) hj
      have h2 : WordAt (rmw32 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) (3 + j) (mem L 0)) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) 4 (4 + (3 + j)) :=
        rmw_word (fix0 hL hj) (by omega)
      show (mem L 1).get? q = (rmw32 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) (3 + j) (mem L 0)).get? q
      generalize BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88) = a at ht h1 h2 ⊢
      have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) := by bv_omega
      rw [e, h1.byte (by omega), h2.byte (by omega), show 7 + j = 4 + (3 + j) by omega]
    · rintro (h | h | ⟨j, hj, h⟩)
      · refine hG (.inr (.inl ?_))
        rw [it_eq]
        exact (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x10348#64) (n := 1) (by decide)).2 (by simp only [BitVec.toNat_ofNat]; omega)
      · exact hG (.inr (.inr (.inr (.inl ⟨1, by show 1 < 2; decide, .inl (cell1_in h)⟩))))
      · exact hn j hj ⟨_, List.mem_singleton_self _, iin (by omega) (by decide) h⟩

/-! ## The counts -/

/-- Counts of `2` each made serial. -/
theorem scan_twos : ∀ (l : List Nat) (t : Nat), (scanCounts t (l.map fun _ ↦ 2)).1 = t + 2 * l.length ∧
    ∀ i < l.length, (scanCounts t (l.map fun _ ↦ 2)).2.getD i 0 = t + 2 * i
  | [], t => ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | x :: l, t => by
    obtain ⟨h1, h2⟩ := scan_twos l (t + 2)
    rw [List.map_cons, scanCounts_cons]
    refine ⟨by rw [List.length_cons]; show (scanCounts (t + 2) _).1 = _; rw [h1]; omega, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · rfl
    · rw [List.length_cons] at hi
      show (scanCounts (t + 2) _).2.getD i 0 = _
      rw [h2 i (by omega)]
      omega

/-- **The serial counts**: `5`, then `2` for each output, give the total `5 + 2 L`, then `5 + 2 j`. -/
theorem serial (hL : 0 < L ∧ L ≤ 65) : (slotNew (F L).tot (F L).seg L 0 (mem L 1)).getD 0 0 = 5 + 2 * L ∧
    ∀ j < L, (slotNew (F L).tot (F L).seg L 0 (mem L 1)).getD (j + 1) 0 = 5 + 2 * j := by
  have e : countSlotVals (F L).tot (F L).seg L 0 (mem L 1) = (5, (List.range L).map fun _ ↦ 2) := by
    unfold countSlotVals
    rw [count0, tot1.2, List.map_congr_left (g := fun _ ↦ 2) fun j hj ↦ by rw [countS]; exact (cnt1 hL (List.mem_range.1 hj)).2]
  have h := scan_twos (List.range L) 5
  rw [List.length_range] at h
  unfold slotNew
  rw [e]
  exact ⟨h.1, h.2⟩

/-- **The count pass's post holds** of `mem L 2`, its buffer at `0x58000`. -/
theorem cntOut (hL : 0 < L ∧ L ≤ 65) : (F L).CntOut rt (sig L 1) (lns 1) (mem L 1) (sig L 2) (lns 2) (mem L 2) 0x58000#64 where
  reach := reach12 hL
  rt := rtAt hL
  tls := tlsScratch hL
  frame o ho := by
    have h : o < 448 ∨ 536 + 8 ≤ o ∧ o < 2448 := by omega
    refine same12 hL ?_
    show ¬ S12 L (0x20000#64 + BitVec.ofNat 64 o).toNat
    rw [frame_toNat (by omega)]
    rintro (h' | h' | h' | ⟨j, -, h'⟩ | h') <;> omega
  same q hq := same12 hL fun h ↦ hq (by
    rcases h with h | h | h | h | h
    · exact .inr ⟨0, Nat.one_pos, slot_of hL (.inl h)⟩
    · exact .inl (.inr (.inr (.inr (.inl ⟨1, by show 1 < 2; decide, .inl (cell1_in h)⟩))))
    · refine .inl (.inl ?_)
      show InRange (0x20000#64 - BitVec.ofNat 64 (568 + 8)) (568 + 2456) q
      rw [show 0x20000#64 - BitVec.ofNat 64 (568 + 8) = 0x1FDC0#64 by decide]
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by decide)).2 (by simp only [BitVec.toNat_ofNat]; omega)
    · exact .inr ⟨0, Nat.one_pos, slot_of hL (.inr h)⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inl (.inr ⟨by omega, by omega, fun ht ↦ by unfold Taken at ht; omega⟩)))))))
  counts j hj q hq := by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have hq : q < L + 1 := hq
    show WordAt (mem L 2) _ 4 ((slotNew (F L).tot (F L).seg L 0 (mem L 1)).getD q 0 % 2 ^ 32)
    rcases q with _ | j
    · rw [(serial hL).1, count0, Nat.mod_eq_of_lt (by omega)]
      exact tot2 hL
    · rw [(serial hL).2 j (by omega), countS, Nat.mod_eq_of_lt (by omega)]
      exact cnt2 hL (by omega)
  bufCap := by show WordAt (mem L 2) _ 8 L; exact wordFrame (by decide) rfl (by omega)
  buf := by show WordAt (mem L 2) _ 8 0x58000; exact wordFrame (by decide) rfl (by decide)
  bufLive _ := by
    refine ⟨mem_blocks.2 (.inl (List.mem_cons_self ..)), fun i hi ↦ .inl (.inr ?_), fun i hi h ↦ ?_⟩
    · have hi : i < 8 * L := hi
      have e : (0x58000#64 + BitVec.ofNat 64 i).toNat = 0x58000 + i := by bv_omega
      rw [e]
      exact ⟨by omega, by omega, fun ht ↦ by unfold Taken at ht; omega⟩
    · have h : (0x58000#64 : BitVec 64) = (lineBlock (lns 2 i)).1 := congrArg Prod.fst h
      rcases two hi with rfl | rfl <;> exact absurd h (by decide)

/-! ## The rows after the passes -/

theorem sum_ones {f : Nat → Nat} (h : ∀ i, f i = 1) : ∀ n, ((List.range n).map f).sum = n
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_ones h n, List.map_cons, h]; rfl

/-- **What `RowSet::append` writes for output `j`'s row**: the first count with its fixup (`4 + (3 + j)`), and `bytecode_read` with the serial count of
its pc in its output (`1 + (5 + 2 j)`). -/
theorem rows_after (hL : 0 < L ∧ L ≤ 65) (σ' : RtState) (pp : BitVec 64) {j : Nat} (hj : j < L) :
    ((F L).callG (mem L 2) (lns 2) σ' pp).bytes .xor j 8 = UInt8.ofNat (7 + j) ∧
    ((F L).callG (mem L 2) (lns 2) σ' pp).bytes .xor j 20 = UInt8.ofNat (1 + (5 + 2 * j)) := by
  have key : ∀ b, ((F L).callG (mem L 2) (lns 2) σ' pp).bytes .xor j b =
      rowVal .drow ((A L).Q 0x30000#64 L pp .xor) ((A L).src .xor) (mem L 2) j 0 0 b := fun b ↦ by
    have h := Parts.byRow_eq ((A L).Q 0x30000#64 L pp .xor) 0
      (rowVal .drow ((A L).Q 0x30000#64 L pp .xor) ((A L).src .xor) (mem L 2)) (p := j) (c := 0) (j := 0) hj
      (show 0 < 1 by decide) (show 0 < 1 by decide) b
    have e : 0 + ((A L).Q 0x30000#64 L pp .xor).rowsBefore j 0 + 0 = j := by
      have : ((List.range j).map ((A L).Q 0x30000#64 L pp .xor).partRows).sum = j := sum_ones (fun _ ↦ rfl) j
      show 0 + (_ + 0) + 0 = j
      omega
    rw [e] at h
    exact h
  have ha : ∀ o, (A L).src .xor j 0 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 o = BitVec.ofNat 64 (0x40000 + 1024 * j + (0x80 + o)) := fun o ↦ by
    show BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80) + BitVec.ofNat 64 0 + BitVec.ofNat 64 o = _
    rw [ioff, ioff]
  have hpc : WordAt (mem L 2) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x80)) 4 0 :=
    itemN 0x80 0 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide)
      (by rw [show itemVal L 2 j 0x80 = 0 from rfl, Nat.zero_div, Nat.zero_mod])
  have hbr : WordAt (mem L 2) (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x94)) 4 1 :=
    itemN 0x90 4 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) (by rw [show itemVal L 2 j 0x90 = 2 ^ 32 from rfl]; decide)
  refine ⟨?_, ?_⟩
  · rw [key]
    refine (ite_eq_right (show ¬ (RowKind.drow.brOff ≤ 8 ∧ 8 < RowKind.drow.brOff + 4) by decide)).trans ?_
    show ((mem L 2).get? ((A L).src .xor j 0 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 8)).getD 0 = _
    have := (fix1 hL (s := 2) (by decide) hj).byte (i := 0) (by decide)
    rw [BitVec.add_zero, Nat.pow_zero, Nat.div_one] at this
    rw [ha, this]
    rfl
  · rw [key]
    refine (ite_eq_left (show RowKind.drow.brOff ≤ 20 ∧ 20 < RowKind.drow.brOff + 4 by decide)).trans ?_
    show u32Byte ((wordOf (mem L 2) ((A L).src .xor j 0 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 20) 4 +
      wordOf (mem L 2) ((A L).op j + BitVec.ofNat 64 (4 * wordOf (mem L 2) ((A L).src .xor j 0 + BitVec.ofNat 64 (24 * 0) + BitVec.ofNat 64 0) 4)) 4) %
        2 ^ 32) 0 = _
    rw [ha, ha, hpc.2, hbr.2, Nat.mul_zero, BitVec.add_zero, show wordOf (mem L 2) ((A L).op j) 4 = 5 + 2 * j from (cnt2 hL hj).2, Nat.mod_eq_of_lt (by omega)]
    show UInt8.ofNat ((1 + (5 + 2 * j)) / 256 ^ 0) = _
    rw [Nat.pow_zero, Nat.div_one]

/-! ## The witness -/

/-- The three stages' memories, runtime states and lines are distinct. -/
theorem stages_differ (hL : 0 < L ∧ L ≤ 65) : (mem L 0 ≠ mem L 1 ∧ mem L 1 ≠ mem L 2 ∧ mem L 0 ≠ mem L 2) ∧
    (sig L 0 ≠ sig L 1 ∧ sig L 1 ≠ sig L 2 ∧ sig L 0 ≠ sig L 2) ∧ (lns 0 ≠ lns 1 ∧ lns 1 ≠ lns 2 ∧ lns 0 ≠ lns 2) := by
  have hc : ∀ s, wordOf (mem L s) 0x10408#64 8 = (line1 s).2 := fun s ↦
    (word8 (L := L) (s := s) (a := 0x10408#64) (v := (line1 s).2) (by decide)
      (by rcases line1_cases (s := s) with (⟨-, h⟩ | ⟨-, h⟩) | h <;> rw [h] <;> decide) rfl).2
  have hm : ∀ {s s'}, (line1 s).2 ≠ (line1 s').2 → mem L s ≠ mem L s' := fun h e ↦ h (by rw [← hc, ← hc, e])
  have hl : ∀ {s s'}, (line1 s).2 ≠ (line1 s').2 → lns s ≠ lns s' := fun h e ↦ h (congrArg Prod.snd (congrFun e 1))
  have h0 : (sig L 0).own 0x58400#64 := .inr ⟨by decide, by decide, fun h ↦ by unfold Taken at h; omega⟩
  have h1 : ¬ (sig L 1).own 0x58400#64 := fun h ↦ h.elim (by decide) fun h ↦ h.2.2 (.inl ⟨rfl, by decide, by decide⟩)
  have h2 : (sig L 2).own 0x58400#64 := .inr ⟨by decide, by decide, fun h ↦ by
    unfold Taken at h
    simp only [BitVec.toNat_ofNat] at h
    omega⟩
  have h0' : (sig L 0).own 0x58440#64 := .inr ⟨by decide, by decide, fun h ↦ by unfold Taken at h; omega⟩
  have h2' : ¬ (sig L 2).own 0x58440#64 := fun h ↦ h.elim (by decide) fun h ↦ h.2.2 (.inr ⟨rfl, .inr (by decide)⟩)
  exact ⟨⟨hm (by decide), hm (by decide), hm (by decide)⟩, ⟨fun e ↦ h1 (e ▸ h0), fun e ↦ h1 (e ▸ h2), fun e ↦ h2' (e ▸ h0')⟩,
    hl (by decide), hl (by decide), hl (by decide)⟩

/-- The machine at `L731`: `mem L 2`, RSP the frame, RAX `IN_TASK`'s address. -/
def m731 (L : Nat) : MachineData where
  regs := { rsp := 0x20000, rax := 0x10348 }
  dmem := mem L 2
  fsBase := 0

/-- **The hypotheses of `append_call_of_passes` on the memory hold together**, for one placement of the labels, one context `F L`, and one runtime state
and one memory at each of `L567`, `L608` and `L731`: two threads with a ready pool, `L` outputs with a row each, a fixup on each row, and counts that
the count pass makes serial. `RowSet::append` reads both (`fix_read`, `slot_read`, `rows_after`).

It shows that the premises can hold together. It does not show that the code can be placed so, that a real run reaches these states, or that the
contracts of the functions that the code calls hold: they are not among the claims, and the labels are this witness's, not a linked program's. -/
theorem premises_hold (hL : 0 < L ∧ L ≤ 65) : (F L).T = 2 ∧ (F L).L = L ∧ (F L).FinPre rt ∧ (F L).SrcPcs ∧ (F L).FixOut rt (sig L 1) (lns 1) (mem L 1) ∧
    (F L).CntOut rt (sig L 1) (lns 1) (mem L 1) (sig L 2) (lns 2) (mem L 2) 0x58000#64 ∧ reg (m731 L) .rsp = (F L).R ∧ reg (m731 L) .rax = (F L).it ∧
    (m731 L).df = false ∧ (m731 L).dmem = mem L 2 :=
  ⟨rfl, rfl, finPre hL, pcs hL, fixOut hL, cntOut hL, rfl, it_eq.symm, rfl, rfl⟩

end

#guard_axioms premises_hold
#guard_axioms stages_differ
#guard_axioms rows_after
#guard_axioms fix_read
#guard_axioms slot_read

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
