module

public import Bridge.ProverAsm.Statement.Runtime.ThreadRun
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# The pthread keys can be met

`table tab`: the keys of a C library that keeps one byte for each of its 1024 keys, at `tab`, in memory that the
runtime owns; `1` is a live key. `table_create` and `table_delete`: what the contracts of `pthread_key_create` and
`pthread_key_delete` say of the keys and of memory (`PthreadCallIn`) can be met with it, by writing one byte of the
table (and the key at `out`); the witness's runtime `wrt` stays in place. The keys are not code here: the witness
library has no pthread function, and nothing is said of a run.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- One byte for each key, at `tab`. -/
def table (tab : BitVec 64) : PthreadKeys where
  errno := id
  Live σ d n := n < 1024 ∧ σ.own (tab + BitVec.ofNat 64 n) ∧ d.get? (tab + BitVec.ofNat 64 n) = some 1
  frame _ _ _ _ := fun ⟨h1, h2, h3⟩ h ↦ ⟨h1, h2, (h _ h2).trans h3⟩

end

public section

theorem bump_eq : bumpAddr = 268435456 := rfl

theorem heap_eq : heapStart = 268435472 := rfl

/-- Two addresses less than one byte apart. -/
theorem eq_of_sub {p q : BitVec 64} (h : (p - q).toNat < 1) : p = q := by
  have h0 : p - q = 0#64 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h)
  rw [← BitVec.sub_add_cancel p q, h0, BitVec.zero_add]

/-- `wrt` stays in place when bytes below the heap that are not the bump word change. -/
theorem wrt_below {σ : RtState} {d d' : DataMem} (h : wrt.Inv σ d)
    (hs : ∀ p : BitVec 64, bumpAddr ≤ p.toNat → σ.own p → d'.get? p = d.get? p) : wrt.Inv σ d' := by
  obtain ⟨b, hb⟩ := h
  have e1 := bump_eq
  have e2 := heap_eq
  have hn : ∀ i < 8, (bumpW + BitVec.ofNat 64 i).toNat = bumpAddr + i := fun i hi ↦ by
    exact toNat_rsv (b := bumpW) (by show 268435456 + i < 2 ^ 64; omega)
  refine ⟨b, hb.bump.of_agree fun i hi ↦ hs _ ?_ (hb.ownBump i hi), hb.lo, hb.hi, hb.al, hb.ownBump,
    fun p h1 h2 ↦ ⟨(hb.free p h1 h2).1, ?_⟩, fun x hx ↦ ?_⟩
  · rw [hn i hi]
    omega
  · rw [hs p (Nat.le_trans (Nat.le_trans (by decide) hb.lo) h1) (hb.free p h1 h2).1]
    exact (hb.free p h1 h2).2
  · obtain ⟨h1, h2, h3, h4⟩ := hb.live x hx
    refine ⟨h1, h2, h3.of_agree fun i hi ↦ hs _ ?_ (h4 i hi), h4⟩
    have h5 : (8#64).toNat ≤ x.1.toNat := by
      show 8 ≤ _
      omega
    have h6 := x.1.isLt
    have h7 : (x.1 - 8#64).toNat = x.1.toNat - 8 := BitVec.toNat_sub_of_le h5
    rw [toNat_rsv (by omega), h7]
    omega

/-- A key's byte in the table. -/
theorem table_ne {tab : BitVec 64} {n k : Nat} (hn : n < 1024) (hk : k < 1024) (h : k ≠ n) :
    ¬ (tab + BitVec.ofNat 64 k - (tab + BitVec.ofNat 64 n)).toNat < 1 := by
  intro h0
  apply h
  have h1 := congrArg (· - tab) (eq_of_sub h0)
  simp only [BitVec.add_comm tab, BitVec.add_sub_cancel] at h1
  have h2 : BitVec.ofNat 64 k = BitVec.ofNat 64 n := h1
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact h3

/-- **`pthread_key_create` can be met**: from any memory where the key `n` is free (its byte `0`), a memory with the key
`n` at `out`, `n` live now and not before, every live key still live, and only `out` and the runtime's memory changed.
With `n = 0` and then `n = 1` these are glibc's first two keys. -/
theorem table_create {tab out : BitVec 64} {σ : RtState} {d : DataMem} {n : Nat} (hn : n < 1024)
    (ho : σ.own (tab + BitVec.ofNat 64 n)) (h0 : d.get? (tab + BitVec.ofNat 64 n) = some 0)
    (hout : ∀ q, InRange out 4 q → ¬ σ.own q) (htab : tab.toNat + 1024 ≤ bumpAddr) (hi : wrt.Inv σ d) :
    ∃ d', SameOutside d d' (fun q ↦ σ.own q ∨ InRange out 4 q) ∧ Kept d d' ∧ wrt.Inv σ d' ∧ WordAt d' out 4 n ∧
      (table tab).Live σ d' n ∧ ¬ (table tab).Live σ d n ∧ ∀ k, (table tab).Live σ d k → (table tab).Live σ d' k := by
  have e1 := bump_eq
  obtain ⟨d', hg⟩ : ∃ d' : DataMem, ∀ p, d'.get? p =
      if (p - out).toNat < 4 then some (UInt8.ofNat (n / 256 ^ (p - out).toNat))
      else if (p - (tab + BitVec.ofNat 64 n)).toNat < 1 then some 1 else d.get? p :=
    ⟨writeBytes (writeBytes d (tab + BitVec.ofNat 64 n) (fun _ ↦ 1) 1) out (fun k ↦ UInt8.ofNat (n / 256 ^ k)) 4,
      fun p ↦ by rw [get?_writeBytes _ _ _ _ 4 (by decide), get?_writeBytes _ _ _ _ 1 (by decide)]⟩
  have hown : ∀ p, σ.own p → ¬ (p - out).toNat < 4 := fun p hp h ↦ hout p h hp
  have hself : ∀ p : BitVec 64, (p - p).toNat < 1 := fun p ↦ by rw [BitVec.sub_self]; decide
  have hcell : ∀ p, (p - (tab + BitVec.ofNat 64 n)).toNat < 1 → p = tab + BitVec.ofNat 64 n := fun p hp ↦ eq_of_sub hp
  refine ⟨d', fun p hp ↦ ?_, fun p hp ↦ ?_, wrt_below hi fun p h1 h2 ↦ ?_, ?_, ⟨hn, ho, ?_⟩, fun h ↦ ?_,
    fun k ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
  · have h1 : ¬ (p - out).toNat < 4 := fun h ↦ hp (.inr h)
    rw [hg, ite_eq_right h1, ite_eq_right fun h ↦ hp (.inl (hcell p h ▸ ho))]
  · rw [hg]
    split
    · rfl
    · split
      · rfl
      · exact hp
  · rw [hg, ite_eq_right (hown p h2), ite_eq_right fun h ↦ ?_]
    have := hcell p h
    rw [this, toNat_rsv (by omega)] at h1
    omega
  · refine wordAt_of_digits (Nat.lt_trans hn (by decide)) fun i hi' ↦ ?_
    have h1 : (out + BitVec.ofNat 64 i - out).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hg, h1, ite_eq_left hi']
  · rw [hg, ite_eq_right (hown _ ho), ite_eq_left (hself _)]
  · exact absurd (h0.symm.trans h.2.2) (by decide)
  · rw [hg, ite_eq_right (hown _ h2)]
    split
    · rfl
    · exact h3

/-- **`pthread_key_delete` can be met**: a memory where the key `n` is live no more and every other live key still is,
only the runtime's memory changed. -/
theorem table_delete {tab : BitVec 64} {σ : RtState} {d : DataMem} {n : Nat} (hl : (table tab).Live σ d n)
    (htab : tab.toNat + 1024 ≤ bumpAddr) (hi : wrt.Inv σ d) :
    ∃ d', SameOutside d d' σ.own ∧ Kept d d' ∧ wrt.Inv σ d' ∧ ¬ (table tab).Live σ d' n ∧
      ∀ k, (table tab).Live σ d k → k ≠ n → (table tab).Live σ d' k := by
  obtain ⟨hn, ho, -⟩ := hl
  have e1 := bump_eq
  obtain ⟨d', hg⟩ : ∃ d' : DataMem, ∀ p, d'.get? p =
      if (p - (tab + BitVec.ofNat 64 n)).toNat < 1 then some 0 else d.get? p :=
    ⟨writeBytes d (tab + BitVec.ofNat 64 n) (fun _ ↦ 0) 1, fun p ↦ get?_writeBytes _ _ _ _ 1 (by decide)⟩
  have hcell : ∀ p, (p - (tab + BitVec.ofNat 64 n)).toNat < 1 → p = tab + BitVec.ofNat 64 n := fun p hp ↦ eq_of_sub hp
  refine ⟨d', fun p hp ↦ ?_, fun p hp ↦ ?_, wrt_below hi fun p h1 h2 ↦ ?_, fun h ↦ ?_,
    fun k ⟨h1, h2, h3⟩ hk ↦ ⟨h1, h2, ?_⟩⟩
  · rw [hg, ite_eq_right fun h ↦ hp (hcell p h ▸ ho)]
  · rw [hg]
    split
    · rfl
    · exact hp
  · rw [hg, ite_eq_right fun h ↦ ?_]
    have := hcell p h
    rw [this, toNat_rsv (by omega)] at h1
    omega
  · have h1 := h.2.2
    rw [hg, ite_eq_left (by rw [BitVec.sub_self]; decide)] at h1
    exact absurd h1 (by decide)
  · rw [hg, ite_eq_right (table_ne hn h1 hk)]
    exact h3

end

end ProverAsm.Runtime.LibcWitness
