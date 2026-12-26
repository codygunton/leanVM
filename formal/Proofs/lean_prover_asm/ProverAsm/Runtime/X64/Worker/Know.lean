module

public import ProverAsm.Runtime.X64.Worker.Atoms
public import ProverAsm.Runtime.X64.Worker.LazyKey
public import Bridge.ProverAsm.Statement.Runtime.WorkerHand

/-!
# The two shared words of a pool worker's start

Until its first wait the worker shares two words with the other threads: the count of its `Thread` `t`, and std's
`DTORS`. `Shares H t`: the hand has exactly these words, and the others' part of the count is the auxiliary state `x`
(`StartRely`):

- they only drop references, so the count stays below `2 ^ 62`;
- they do not change `DTORS` once it is not `0`.

`Know d0 x0 t r key`: the others hold at most the creator's `x0` references, one or none, the thread itself holds
`r`, and
`DTORS` holds `key`, if it knows one, and what it held in `d0`, if that was a key.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- The hand shares the count of `t` and `DTORS`, under `StartRely` and `StartGuar`. -/
structure Shares [Kraken.Labels] (H : Hand Nat) (t : BitVec 64) : Prop where
  atom : ∀ q, H.atom q ↔ InRange t 8 q ∨ InRange (addrOf dtorsKeyLabel) 8 q
  rely : ∀ x d x' d', H.rely x d x' d' → StartRely t x d x' d'
  guar : ∀ d d', StartGuar d d' → H.guar d d'

/-- **What the others may see of the count of `t`** at any cut: beside the `x` references that they hold, the thread
holds at least one. So the creator's drop of its own reference never leaves `0`, however far the start got. -/
def Counted (t : BitVec 64) (x : Nat) (d : DataMem) : Prop := ∃ r, 1 ≤ r ∧ WordAt d t 8 (x + r)

/-- **What the thread knows of them**. -/
structure Know [Kraken.Labels] (d0 : DataMem) (x0 : Nat) (t : BitVec 64) (r : Nat) (key : Option (BitVec 64)) (x : Nat)
    (d : DataMem) : Prop where
  pos : 1 ≤ r
  count : WordAt d t 8 (x + r)
  le : x ≤ x0 ∧ x0 ≤ 1
  key_mapped : Mapped d (addrOf dtorsKeyLabel) 8
  key_word : ∀ v, key = some v → v ≠ 0#64 ∧ WordAt d (addrOf dtorsKeyLabel) 8 v.toNat
  since : ∀ v, v ≠ 0 → WordAt d0 (addrOf dtorsKeyLabel) 8 v → WordAt d (addrOf dtorsKeyLabel) 8 v

end

public section

section
variable [Kraken.Labels] {H : Hand Nat} {t : BitVec 64} {r x0 : Nat} {key : Option (BitVec 64)} {d0 : DataMem}

omit [Kraken.Labels] in
theorem toNat_ne {v : BitVec 64} (h : v ≠ 0#64) : v.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq h')

theorem Shares.dtors (hS : Shares H t) (i : Nat) (hi : i < 8) : H.atom (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) :=
  (hS.atom _).mpr (.inr (by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega))

/-- A segment that leaves `DTORS` alone keeps the guarantee. -/
theorem Shares.guar_same (hS : Shares H t) {d d' : DataMem} (h : ∀ i < 8,
    d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) = d.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i)) :
    H.guar d d' :=
  hS.guar _ _ ⟨fun hm i hi ↦ by rw [h i hi]; exact hm i hi, fun _ _ hw ↦ hw.of_agree h⟩

/-- What the thread knows holds however the others run. -/
theorem Shares.stable (hS : Shares H t) : Stable H (Counted t) (Know d0 x0 t r key) where
  seen _ _ h := ⟨r, h.pos, h.count⟩
  rely x d x' d' h hr := by
    obtain ⟨h0, h1, h2, h3⟩ := hS.rely _ _ _ _ hr
    exact ⟨h.pos, h1 r h.count, ⟨Nat.le_trans h0 h.le.1, h.le.2⟩, h2 h.key_mapped, fun v hv ↦
      ⟨(h.key_word v hv).1, h3 _ (toNat_ne (h.key_word v hv).1) (h.key_word v hv).2⟩,
      fun v hv hw ↦ h3 v hv (h.since v hv hw)⟩
  own x d d' h he := by
    have hk : ∀ i < 8, d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) =
        d.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) := fun i hi ↦ he _ ((hS.atom _).mpr (.inr (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)))
    refine ⟨h.pos, h.count.of_agree fun i hi ↦ he _ ((hS.atom _).mpr (.inl ?_)), h.le, fun i hi ↦ by
      rw [hk i hi]
      exact h.key_mapped i hi, fun v hv ↦ ⟨(h.key_word v hv).1, (h.key_word v hv).2.of_agree hk⟩,
        fun v hv hw ↦ (h.since v hv hw).of_agree hk⟩
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  mapped x d q h hq := by
    rcases (hS.atom q).mp hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact h.count.1 i hi
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact h.key_mapped i hi

omit [Kraken.Labels] in
/-- The count's bytes and `DTORS`' are apart, as the hand has them. -/
theorem off_word {a b : BitVec 64} (ha : NoWrap a 8) (hb : NoWrap b 8) (h : Apart a 8 b 8) {i : Nat} (hi : i < 8) :
    ¬ InRange b 8 (a + BitVec.ofNat 64 i) := not_inRange_of_apart ha hb h (inRange_at ha hi)

/-- The count changed by the thread itself. -/
theorem Know.count_put {x r' : Nat} {d d' : DataMem} (h : Know d0 x0 t r key x d) (hr : 1 ≤ r')
    (hap : Apart t 8 (addrOf dtorsKeyLabel) 8)
    (ht : NoWrap t 8) (hk : NoWrap (addrOf dtorsKeyLabel) 8) (hw : WordAt d' t 8 (x + r'))
    (hso : SameOutside d d' (InRange t 8)) : Know d0 x0 t r' key x d' := by
  have hk' : ∀ i < 8, d'.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf dtorsKeyLabel + BitVec.ofNat 64 i) := fun i hi ↦ hso _ (off_word hk ht hap.symm hi)
  exact ⟨hr, hw, h.le, fun i hi ↦ by rw [hk' i hi]; exact h.key_mapped i hi,
    fun v hv ↦ ⟨(h.key_word v hv).1, (h.key_word v hv).2.of_agree hk'⟩, fun v hv hw ↦ (h.since v hv hw).of_agree hk'⟩

/-- A change of the count keeps the guarantee. -/
theorem Shares.guar_count (hS : Shares H t) (hap : Apart t 8 (addrOf dtorsKeyLabel) 8) (ht : NoWrap t 8)
    (hk : NoWrap (addrOf dtorsKeyLabel) 8) (d d' : DataMem) (h : SameOutside d d' (InRange t 8)) : H.guar d d' :=
  hS.guar_same fun _ hi ↦ h _ (off_word hk ht hap.symm hi)

/-- `lazy_init`'s key. -/
theorem Shares.keyStep (hS : Shares H t) (hap : Apart t 8 (addrOf dtorsKeyLabel) 8) (ht : NoWrap t 8)
    (hk : NoWrap (addrOf dtorsKeyLabel) 8) :
    LazyKey.KeyStep H (Counted t) (Know d0 x0 t r none) (fun v ↦ Know d0 x0 t r (some v)) where
  before := hS.stable
  after _ := hS.stable
  put x d d' v h hv hb hw hso := ⟨h.pos, h.count.of_agree fun i hi ↦ hso _ (off_word ht hk hap hi), h.le, hw.1,
    fun v' hv' ↦ by
    cases hv'
    exact ⟨hv, hw⟩, fun v' hv' hw' ↦ by
    have h1 := (h.since v' hv' hw').2
    rcases hb with hb | hb
    · exact absurd (h1.symm.trans hb.2) hv'
    · rwa [h1.symm.trans hb.2]⟩
  guar d d' v _ hb hw _ := hS.guar _ _ ⟨fun _ ↦ hw.1, fun v' hv' hw' ↦ by
    rcases hb with hb | hb
    · exact absurd (hw'.2.symm.trans hb.2) hv'
    · rwa [hw'.2.symm.trans hb.2]⟩

end

end

end ProverAsm.Runtime.Worker
