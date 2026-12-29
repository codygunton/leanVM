module

public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Runtime.Publish

/-!
# The dispatch lock free between two dispatches (x86-64)

A table's lock (`lock_run`) and guard (`guard_run`) read the `Pool`'s dispatch lock at `p + 536`: the attempt's
`lock cmpxchg` its futex word (4 bytes, `lockFree_cond`), the guard its poison byte (`p + 540`, `noPoison_cond`). `PoolWayNew` says
nothing of them: it holds while a dispatch holds the lock too. `LockFree` says both are `0`. A dispatch's opening needs
`Pool::entry` closed (`EntryClosed`, `XOpenSt.shut`), which `PoolWayNew` does not say either; its release tests the result mutex
and the payload (`ResultFree`). `PoolWayFreeNew` is `PoolWayNew` with `LockFree`, `EntryClosed` and `ResultFree`, the state between
two dispatches.

`LockFree.of_agree`, `EntryClosed.of_agree` and `PoolWayFreeNew.keep` are the one way they are kept: memory that agrees on the
`Pool`'s bytes they read (they are the pool's memory, so the keeping lemmas of a write or a free that leave the pool's memory
alone give it). Where they come from: at the entry the pool's `PoolAt` and `PoolPre.closed`; after the `XOR` table's pooled
dispatch the release's futex word, the poison byte that the dispatch keeps (`XHead.lockFreeOut`) and the dispatch's `Waited`
(`Pool::entry` `CLOSED + j` at the wait's end).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

section
variable [Kraken.Labels]

/-- **The dispatch lock free**, at `d` for the pool `C.p`: its futex word (`p + 536`, 4 bytes) `0` and its poison byte
(`p + 540`) `0`. -/
structure LockFree (C : CallG) (d : DataMem) : Prop where
  word : WordAt d (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0
  poison : WordAt d (C.p + BitVec.ofNat 64 540) 1 0

/-- **`Pool::entry` closed** at `d`: `CLOSED` or more, so no worker joins. -/
def EntryClosed (C : CallG) (d : DataMem) : Prop :=
  ∃ v, entryClosed ≤ v ∧ WordAt d (C.p + BitVec.ofNat 64 poolEntry) 8 v

/-- **The result mutex free and no payload** at `d` for the pool `C.p`: the result mutex's futex word and its poison byte
(`p + 544`, 5 bytes) `0` and the panic's payload (`p + 552`, 8 bytes) `0`, as the release tests them (`XVals`). -/
structure ResultFree (C : CallG) (d : DataMem) : Prop where
  mutex : WordAt d (C.p + BitVec.ofNat 64 544) 5 0
  payload : WordAt d (C.p + BitVec.ofNat 64 552) 8 0

/-- **Between two dispatches**: `PoolWay` at `d` for the runtime `σ` and the lines `l`, the dispatch lock free,
`Pool::entry` closed, the result mutex free and no payload. -/
structure PoolWayFree (rt : Runtime) (C : CallG) (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  way : PoolWay rt C m σ l d
  free : LockFree C d
  closed : EntryClosed C d
  result : ResultFree C d

/-- **`PoolWayFree`, its way with the new live blocks' bytes** (`PoolWayNew`). -/
structure PoolWayFreeNew (rt : Runtime) (C : CallG) (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  way : PoolWayNew rt C m σ l d
  free : LockFree C d
  closed : EntryClosed C d
  result : ResultFree C d

end

end

public section

section
variable [Kraken.Labels] {C : CallG} {d d' : DataMem}

omit [Kraken.Labels] in
/-- The lock's five bytes are the pool's memory. -/
theorem lockByte_pool {T : Nat} {wp : BitVec 64} {q : BitVec 64} (hT : 2 ≤ T)
    (hq : InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 5 q) : PoolMem C.p wp T d q :=
  ⟨hT, .inl (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

omit [Kraken.Labels] in
/-- The futex word's and the poison byte's bytes are the lock's five. -/
theorem lockByte_word {i : Nat} (hi : i < 4) :
    InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 5 (C.p + BitVec.ofNat 64 poolDispatchLock + BitVec.ofNat 64 i) :=
  inRange_ofLt (by omega)

omit [Kraken.Labels] in
theorem lockByte_poison {i : Nat} (hi : i < 1) :
    InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 5 (C.p + BitVec.ofNat 64 540 + BitVec.ofNat 64 i) := by
  obtain rfl : i = 0 := by omega
  unfold InRange poolDispatchLock
  bv_omega

omit [Kraken.Labels] in
/-- **The lock stays free** where memory agrees on its five bytes. -/
theorem LockFree.of_agree (x : LockFree C d)
    (h : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 5 q → d'.get? q = d.get? q) : LockFree C d' :=
  ⟨x.word.of_agree fun _ hi ↦ h _ (lockByte_word hi), x.poison.of_agree fun _ hi ↦ h _ (lockByte_poison hi)⟩

omit [Kraken.Labels] in
/-- **The lock free from its five bytes `0`** (`PoolAt`'s word). -/
theorem LockFree.of_five (h : WordAt d (C.p + BitVec.ofNat 64 poolDispatchLock) 5 0) : LockFree C d := by
  refine ⟨?_, ?_⟩
  · have := WordAt.zero_sub h (o := 0) (m := 4) (by decide)
    rwa [add_ofNat_zero] at this
  · have := WordAt.zero_sub h (o := 4) (m := 1) (by decide)
    rwa [add_ofNat_add_ofNat] at this

omit [Kraken.Labels] in
/-- **`Pool::entry` stays closed** where memory agrees on its word. -/
theorem EntryClosed.of_agree (x : EntryClosed C d)
    (h : ∀ q, InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q → d'.get? q = d.get? q) : EntryClosed C d' :=
  let ⟨v, hv, hw⟩ := x
  ⟨v, hv, hw.of_agree fun _ hi ↦ h _ (inRange_ofLt hi)⟩

omit [Kraken.Labels] in
/-- **The result mutex stays free** where memory agrees on its 16 bytes from `p + 544`. -/
theorem ResultFree.of_agree (x : ResultFree C d)
    (h : ∀ q, InRange (C.p + BitVec.ofNat 64 544) 16 q → d'.get? q = d.get? q) : ResultFree C d' :=
  ⟨x.mutex.of_agree fun i hi ↦ h _ (inRange_ofLt (by omega)), x.payload.of_agree fun i hi ↦ h _ (by
    unfold InRange
    bv_omega)⟩

omit [Kraken.Labels] in
/-- **`Pool::entry` closed from `Waited`**: `CLOSED + j`. -/
theorem EntryClosed.of_waited {j : Nat} (h : Waited C.p j d) : EntryClosed C d :=
  ⟨_, Nat.le_add_right _ _, h.1⟩

theorem PoolWayFreeNew.toFree {rt : Runtime} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat} (x : PoolWayFreeNew rt C m σ l d) :
    PoolWayFree rt C m σ l d := ⟨x.way.toPoolWay, x.free, x.closed, x.result⟩

/-- **`PoolWayFreeNew` kept**: a new `PoolWayNew` and memory that agrees on the `Pool`'s bytes. -/
theorem PoolWayFreeNew.keep {rt : Runtime} {m : MachineData} {σ σ' : RtState} {l l' : Nat → BitVec 64 × Nat}
    (x : PoolWayFreeNew rt C m σ l d) (w : PoolWayNew rt C m σ' l' d')
    (h : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → d'.get? q = d.get? q) : PoolWayFreeNew rt C m σ' l' d' :=
  ⟨w, x.free.of_agree fun q hq ↦ h q (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide)
    (by decide)), x.closed.of_agree fun q hq ↦ h q (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide)
    (by decide)), x.result.of_agree fun q hq ↦ h q (BarFix.sub hq (show 544 + 16 ≤ ProverAsm.Runtime.poolBytes by decide)
    (by decide))⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.lockByte_pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.LockFree.of_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.LockFree.of_five
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PoolWayFreeNew.keep
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.EntryClosed.of_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ResultFree.of_agree
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.EntryClosed.of_waited
