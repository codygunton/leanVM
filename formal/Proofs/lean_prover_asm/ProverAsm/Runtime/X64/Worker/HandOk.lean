module

public import Bridge.ProverAsm.Statement.Runtime.WorkerHand
public import ProverAsm.Runtime.Bytes

/-!
# The rules of `workerHand` can be met, and a worker keeps the others'

- `rely_step`: from a memory where the count is `2` and `DTORS` is `0`, a step of the others that drops the creator's
  reference and stores a key meets `StartRely`, whatever the two addresses (apart) and the key are;
- `rely_refl`, `rely_trans`: the others may do nothing, and may act several times;
- `rely_of_guar`: a segment of another worker, which keeps `StartGuar` and leaves the count of `t` alone, meets the rule
  that this worker relies on.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime

public section

/-- The bytes of the word `v` written at `a`. -/
theorem word_put (d : DataMem) (a : BitVec 64) {v : Nat} (hv : v < 256 ^ 8) :
    WordAt (writeBytes d a (fun k ↦ UInt8.ofNat (v / 256 ^ k)) 8) a 8 v :=
  wordAt_of_digits hv fun i hi ↦ by
    have h : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [get?_writeBytes _ _ _ _ 8 (by decide), h, ite_eq_left hi]

/-- A word off the written bytes. -/
theorem word_off {d : DataMem} {a b : BitVec 64} {v : Nat} (f : Nat → UInt8)
    (h : ∀ i < 8, ¬ InRange a 8 (b + BitVec.ofNat 64 i)) (hw : WordAt d b 8 v) : WordAt (writeBytes d a f 8) b 8 v :=
  hw.of_agree fun i hi ↦ by
    have h1 : ¬ (b + BitVec.ofNat 64 i - a).toNat < 8 := h i hi
    rw [get?_writeBytes _ _ _ _ 8 (by decide), ite_eq_right h1]

section
variable [Kraken.Labels] {t : BitVec 64}

theorem rely_refl (x : Nat) (d : DataMem) : StartRely t x d x d :=
  ⟨Nat.le_refl _, fun _ h ↦ h, fun h ↦ h, fun _ _ h ↦ h⟩

theorem rely_trans {x x' x'' : Nat} {d d' d'' : DataMem} (h : StartRely t x d x' d') (h' : StartRely t x' d' x'' d'') :
    StartRely t x d x'' d'' :=
  ⟨Nat.le_trans h'.1 h.1, fun r hr ↦ h'.2.1 r (h.2.1 r hr), fun hm ↦ h'.2.2.1 (h.2.2.1 hm),
    fun v hv hw ↦ h'.2.2.2 v hv (h.2.2.2 v hv hw)⟩

/-- **`StartRely` can be met by a step that changes both words**: the creator drops its reference, and a key is
stored. -/
theorem rely_step (hoff : ∀ i < 8, ¬ InRange (addrOf dtorsKeyLabel) 8 (t + BitVec.ofNat 64 i)) {key : Nat}
    (hk : key < 256 ^ 8) :
    ∃ d d', StartRely t 1 d 0 d' ∧ WordAt d t 8 2 ∧ WordAt d (addrOf dtorsKeyLabel) 8 0 ∧ WordAt d' t 8 1 ∧
      WordAt d' (addrOf dtorsKeyLabel) 8 key := by
  have mk : ∀ n v : Nat, n < 256 ^ 8 → v < 256 ^ 8 → ∃ d, WordAt d t 8 n ∧ WordAt d (addrOf dtorsKeyLabel) 8 v :=
    fun n v hn hv ↦ ⟨_, word_off _ hoff (word_put ∅ t hn), word_put _ _ hv⟩
  obtain ⟨d, d1, d2⟩ := mk 2 0 (by decide) (by decide)
  obtain ⟨d', e1, e2⟩ := mk 1 key (by decide) hk
  refine ⟨d, d', ⟨Nat.zero_le _, fun r hr ↦ ?_, fun _ ↦ e2.1, fun v hv hw ↦ absurd (hw.2.symm.trans d2.2) hv⟩, d1, d2,
    e1, e2⟩
  have h : 1 + r = 2 := hr.2.symm.trans d1.2
  obtain rfl : r = 1 := by omega
  exact e1

/-- **Another worker's segment keeps what this worker relies on**: it keeps `StartGuar`, and leaves the count of this
worker's `Thread` alone. -/
theorem rely_of_guar {x : Nat} {d d' : DataMem} (h : StartGuar d d')
    (ht : ∀ i < 8, d'.get? (t + BitVec.ofNat 64 i) = d.get? (t + BitVec.ofNat 64 i)) : StartRely t x d x d' :=
  ⟨Nat.le_refl _, fun _ hw ↦ hw.of_agree ht, h.1, h.2⟩

/-- A segment that leaves `DTORS` alone keeps `StartGuar`. -/
theorem guar_of_same {d d' : DataMem} (h : ∀ i < 8, d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) =
    d.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i)) : StartGuar d d' :=
  ⟨fun hm i hi ↦ by rw [h i hi]; exact hm i hi, fun _ _ hw ↦ hw.of_agree h⟩

end

end

end ProverAsm.Runtime.Worker
