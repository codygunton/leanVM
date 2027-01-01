import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-!
# Between two dispatches

The sequential proofs take what the pool's threads may do between two dispatches as `Late`
(`Bridge/ProverAsm/Statement/Runtime/Pool.lean`): they write only `LateFree`, the runtime's memory (`own`) and memory
that was unmapped. The thread model names the bytes an idle pool still touches `IdleBytes`
(`Design/X64.lean`). `lateFree_idle` relates the two: each byte of `LateFree` is one of `IdleBytes` or of the layout's
statics, once the layout `L` is the runtime's (the workers' array, the records and the thread-local blocks).
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads

/-- A byte of worker `i`'s entry of the workers' array (`i < T`) is a byte of the array. -/
theorem inRange_entry {wp q : BitVec 64} {T i : Nat} (hi : i < T) (hnw : workerBytes * T ≤ 2 ^ 64)
    (h : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q := by
  unfold InRange at *
  have hle : workerBytes * i + workerBytes ≤ workerBytes * T := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have hx : (BitVec.ofNat 64 (workerBytes * i)).toNat = workerBytes * i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : q - wp = (q - (wp + BitVec.ofNat 64 (workerBytes * i))) + BitVec.ofNat 64 (workerBytes * i) := by
    generalize BitVec.ofNat 64 (workerBytes * i) = x
    bv_omega
  rw [e, BitVec.toNat_add, hx, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The sequential idle pool's late writes lie in `IdleBytes`**: a byte that `Late` lets the pool's threads write
outside the runtime's memory (`LateFree`) is one of `IdleBytes L` or of `L.statics`, for the layout `L` of the
runtime's pool: its workers' array at `wp` of `T` workers (with no wrap), each worker's record `σ.thr i`, each
worker's `WORKER_ID` and start's thread-locals (`startLocals`) in its block `L.tls i`, and the start's statics
(`startStatics`) among `L.statics`. -/
theorem lateFree_idle [Kraken.Labels] {L : PoolLayout} {σ : RtState} {wp : BitVec 64} {T : Nat}
    {tbs : Nat → BitVec 64} (hwp : L.wp = wp) (hT : L.T = T) (hnw : workerBytes * T ≤ 2 ^ 64)
    (hrec : ∀ i, 0 < i → i < T → L.record i = σ.thr i)
    (htls : ∀ i, 0 < i → i < T → ∀ l ∈ (workerIdDtpoffLabel, 8) :: startLocals, ∀ q,
      InRange (tbs i + addrOf l.1) l.2 q → InRange (L.tls i).1 (L.tls i).2 q)
    (hst : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → L.statics q)
    {q : BitVec 64} (h : LateFree σ wp T tbs q) : IdleBytes L q ∨ L.statics q := by
  have worker : ∀ i, 0 < i → i < T → InRange (L.tls i).1 (L.tls i).2 q ∨ InRange (L.record i) threadBytes q →
      IdleBytes L q := fun i h0 hi h ↦
    .inr (.inr (.inr ⟨i, h0, hT ▸ hi, h.elim (fun h ↦ .inr (.inl h)) .inl⟩))
  rcases h with ((⟨i, h0, hi, hr | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩) | ⟨i, h0, hi, hq⟩) | ⟨i, h0, hi, hq⟩
  · exact .inl (worker i h0 hi (.inr (hrec i h0 hi ▸ hr)))
  · exact .inl (worker i h0 hi (.inl (htls i h0 hi l (List.mem_cons_of_mem _ hl) q hq)))
  · exact .inr (hst l hl q hq)
  · exact .inl (worker i h0 hi (.inl (htls i h0 hi _ List.mem_cons_self q hq)))
  · exact .inl (.inr (.inr (.inl (hwp ▸ hT ▸ inRange_entry hi hnw hq))))

/-- **What `Late` lets the pool's threads change lies in `IdleBytes`**, the layout's statics, the runtime's memory and
memory that was unmapped (`lateFree_idle`). -/
theorem Late.idle [Kraken.Labels] {rt : Runtime} {L : PoolLayout} {σ σ' : RtState} {wp : BitVec 64} {T : Nat}
    {tbs : Nat → BitVec 64} {d d' : DataMem} (hL : Late rt T wp tbs σ d σ' d') (hwp : L.wp = wp) (hT : L.T = T)
    (hnw : workerBytes * T ≤ 2 ^ 64) (hrec : ∀ i, 0 < i → i < T → L.record i = σ.thr i)
    (htls : ∀ i, 0 < i → i < T → ∀ l ∈ (workerIdDtpoffLabel, 8) :: startLocals, ∀ q,
      InRange (tbs i + addrOf l.1) l.2 q → InRange (L.tls i).1 (L.tls i).2 q)
    (hst : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → L.statics q) :
    SameOutside d d' fun q ↦ IdleBytes L q ∨ L.statics q ∨ σ.own q ∨ (d.get? q).isNone := fun q hq ↦
  hL.same q fun h ↦ hq (h.elim (fun h ↦ (lateFree_idle hwp hT hnw hrec htls hst h).elim .inl (.inr ∘ .inl))
    (.inr ∘ .inr))

end ProverAsm.Threads.X64
