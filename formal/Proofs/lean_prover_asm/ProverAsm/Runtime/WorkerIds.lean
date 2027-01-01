module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Bytes

/-!
# The workers' own numbers across a change of memory

`WorkerIdsSet` (the statement's `Runtime/Pool`) asks that each started worker hold its index in its `WORKER_ID`. It reads two
things: the workers' `Once` words, in the workers' array, and the `WORKER_ID` words of the workers but the dispatcher's (`IdMem`).
A change of memory that keeps a started worker started and its word keeps it (`WorkerIdsSet.of_agree`); one that keeps the array
and the words does (`WorkerIdsSet.of_same`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels] {T : Nat} {wp : BitVec 64} {tbs : Nat → BitVec 64} {d d' : DataMem}

/-- **The `WORKER_ID` words of the workers but the dispatcher's**, in the blocks of thread-local storage at `tbs`. -/
def IdMem (T : Nat) (tbs : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  ∃ i, 0 < i ∧ i < T ∧ InRange (tbs i + addrOf workerIdDtpoffLabel) 8 q

omit [Kraken.Labels] in
private theorem inRange_ofLt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

omit [Kraken.Labels] in
/-- Worker `i`'s `Once` word is in the workers' array. -/
theorem onceAddr_in {i k : Nat} (hi : i < T) (hk : k < 4) : InRange wp (workerBytes * T) (onceAddr wp i + BitVec.ofNat 64 k) := by
  unfold InRange onceAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  unfold workerBytes workerOnce at *
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **The workers' numbers, kept**: a worker that has started at `d'` had started at `d`, and its `WORKER_ID` word is as it was. -/
theorem WorkerIdsSet.of_agree (h : WorkerIdsSet T wp tbs d)
    (hs : ∀ i, 0 < i → i < T → WordAt d' (onceAddr wp i) 4 0 → WordAt d (onceAddr wp i) 4 0)
    (he : ∀ i, 0 < i → i < T → WordAt d (onceAddr wp i) 4 0 → ∀ q, InRange (tbs i + addrOf workerIdDtpoffLabel) 8 q →
      d'.get? q = d.get? q) :
    WorkerIdsSet T wp tbs d' := fun i h0 hi hw ↦
  have h1 := hs i h0 hi hw
  (h i h0 hi h1).of_agree fun _ hk ↦ he i h0 hi h1 _ (inRange_ofLt hk)

/-- The workers' numbers read the same in two families of blocks that agree on the workers. -/
theorem WorkerIdsSet.congr_tbs {tbs' : Nat → BitVec 64} (h : ∀ i < T, tbs i = tbs' i) (hw : WorkerIdsSet T wp tbs d) :
    WorkerIdsSet T wp tbs' d := fun i h0 hi ho ↦ by
  rw [← h i hi]
  exact hw i h0 hi ho

/-- **The workers' numbers, kept** by a change of memory that keeps the workers' array and the workers' `WORKER_ID` words. -/
theorem WorkerIdsSet.of_same (h : WorkerIdsSet T wp tbs d)
    (harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q) (hid : ∀ q, IdMem T tbs q → d'.get? q = d.get? q) :
    WorkerIdsSet T wp tbs d' :=
  h.of_agree (fun i h0 hi hw ↦ hw.of_agree fun _ hk ↦ (harr (by omega) _ (onceAddr_in hi hk)).symm)
    fun i h0 hi _ q hq ↦ hid q ⟨i, h0, hi, hq⟩

end

end ProverAsm.Runtime
