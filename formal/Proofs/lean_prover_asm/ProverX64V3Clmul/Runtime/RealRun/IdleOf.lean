import ProverX64V3Clmul.Runtime.RealRun.Idle
import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverAsm.Heavy

/-!
# `idleBytes` is within the thread model's `IdleBytes`

The layout is read from the stop: the pool, the workers' array, the threads' stacks and the handles in the array. Its thread-local blocks and statics are empty, for the check leaves out nothing for them: glibc puts a worker's thread-local storage
into the mapping of its stack.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads.X64

variable [Kraken.Labels]

/-- The layout of the pool at the stop. -/
def layoutAt (s : Stop) : PoolLayout where
  p := s.pool
  wp := s.workers
  T := s.threadCount
  tls i := (s.tbs i, 0)
  stack i := (BitVec.ofNat 64 ((s.threads[i]?.map (·.stackLo)).getD 0), (s.threads[i]?.map fun t ↦ t.stackHi - t.stackLo).getD 0)
  record := s.threadRec
  errnoOff := 0
  rseqOff := 0#64 - 352#64
  statics _ := False

omit [Kraken.Labels] in
theorem inRange_nat {a n : Nat} {q : BitVec 64} (h1 : a ≤ q.toNat) (h2 : q.toNat < a + n) : InRange (BitVec.ofNat 64 a) n q := by
  have := q.isLt
  have ha : (BitVec.ofNat 64 a).toNat = a := by simp; omega
  show (q - BitVec.ofNat 64 a).toNat < n
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; exact h1), ha]
  omega

omit [Kraken.Labels] in
theorem inRange_bv {a : BitVec 64} {n : Nat} {q : BitVec 64} (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) : InRange a n q := by
  have := inRange_nat h1 h2
  rwa [show BitVec.ofNat 64 a.toNat = a by simp] at this

/-- **What a check leaves out** for the idle pool is in `IdleBytes`. -/
theorem idleBytes_of {s : Stop} {q : BitVec 64} (h : inIdle (idleBytes s) q.toNat = true) : IdleBytes (layoutAt s) q := by
  simp only [inIdle, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, h1, h2⟩ := h
  unfold idleBytes at hr
  split at hr
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | ⟨i, ⟨hi, h0⟩, rfl | rfl⟩
    · exact .inl (inRange_bv h1 h2)
    · refine .inr (.inl ?_)
      have := inRange_nat h1 h2
      rwa [BitVec.ofNat_add, show BitVec.ofNat 64 s.pool.toNat = s.pool by simp] at this
    · exact .inr (.inr (.inl (inRange_bv h1 h2)))
    · exact .inr (.inr (.inr ⟨i, h0, hi, .inl (inRange_bv h1 h2)⟩))
    · exact .inr (.inr (.inr ⟨i, h0, hi, .inr (.inr (.inr (inRange_nat h1 h2)))⟩))
  · cases hr

end ProverX64V3Clmul.Runtime.RealRun

#guard_axioms ProverX64V3Clmul.Runtime.RealRun.idleBytes_of
