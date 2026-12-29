module

public import ProverAsm.Runtime.SharedAlloc
public import ProverAsm.Contract.Prove.ReadyVocab
public import ProverAsm.Runtime.X64.EnvLookup.Env
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Heavy

/-!
# `ENV_LOCK` at the lookup, and the lookup at the runtime that owns the shared memory

`execute_once` runs at `plainRt rt Sh`, the runtime that also owns the shared memory (`SharedRt.lean`). `ENV_LOCK` is one of the shared statics, and
the shared state says that it is free (`ReadyState.env`). The runtime's invariant holds at each call into the runtime, whatever the call of
the entry: the process's first, one with the pool ready, or a repeated one. So the state of the lock is no premise of the caller.

- `LockShared Sh`: the shared state `Sh` has the lock's 12 bytes, and the lock is free. `lockShared_vocab`: `execute_with`'s one has it.
- `lock_at`: `EnvLockAt` at a call from `plainRt rt Sh`. `post_plain`: the lookup's return there.
- `EnvVarCall`: what the caller still states: the key, the result and the GOT slots.
- `EnvVarDbgProfSpec.plain`: the lookup's contract at `plainRt rt Sh`, without a premise on the lock. The shared state is at the return as at the
  call, so the lock is free again.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Contract.Prove.EntryImage (readyVocab stat_ready)

@[expose] public section

/-- **The shared state has `ENV_LOCK`, free.** -/
def LockShared [Kraken.Labels] (Sh : Shared) : Prop := ∀ {σ : RtState} {d : DataMem} {H : BitVec 64 → Prop}, Sh.At σ d H →
  WordAt d (addrOf envLockLabel) 4 0 ∧ ∀ q, InRange (addrOf envLockLabel) 12 q → H q

/-- **What the caller of the lookup states** at the runtime `rt`: as `EnvVarPre`, without the lock. The key's bytes and the slots are none of the
runtime's. -/
structure EnvVarCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  rtp : RtPre rt S σ m
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  len : (reg m .rdx).toNat = 8
  key : BytesAt m.dmem (reg m .rsi) dbgProfKey
  keyNw : NoWrap (reg m .rsi) 8
  keyOff : ∀ i < 8, ¬ σ.own (reg m .rsi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i)
  resMap : Mapped m.dmem (reg m .rdi) 32
  resNw : NoWrap (reg m .rdi) 32
  resGot : GotApart (reg m .rdi) 32
  resOff : ∀ i < 32, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)
  slots : ∀ l ∈ (["getenv", "strlen"] : List Label), SlotBound m l ∧ NoWrap (gotAddr l) 8 ∧ Apart (reg m .rdi) 32 (gotAddr l) 8 ∧
    ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (gotAddr l + BitVec.ofNat 64 i)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}

/-- **`execute_with`'s shared state has the lock, free.** -/
theorem lockShared_vocab {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} :
    LockShared (readyVocab tb cell off σs ms).Sh := by
  intro σ d H h
  obtain ⟨M, t, hv, hH⟩ := ProverAsm.Contract.Prove.EntryImage.vocab_iff.1 h
  exact ⟨hv.ready.env, fun q hq ↦ (hH q).2 (.inl (.inr (stat_ready (l := (envLockLabel, 12)) (by decide +kernel) hq)))⟩

/-- **A call that keeps the live blocks and takes nothing**, seen at `plainRt rt Sh`; what it writes, `G`, is not held. -/
theorem post_plain {Sh : Shared} {r r' : RtState} {m' : MachineData} {H G : BitVec 64 → Prop} (hs : Sh.At r m.dmem H)
    (hst : ∀ q, HeldMem r H q ∨ False → ¬ scratchRet m S q) (hG : ∀ q, G q → ¬ HeldMem r H q) (hpost : RtPost rt S r r' G m m') (hng : NoGift r r' m)
    (hlive : r'.live = r.live) : RtPost (plainRt rt Sh) S (plainView r H) (plainView r' H) G m m' ∧ NoGift (plainView r H) (plainView r' H) m ∧
      (plainView r' H).live = (plainView r H).live := by
  have hnew : ∀ b ∈ r'.live, b ∈ r.live ∨ ¬ Meets H b := fun b hb ↦ .inl (hlive ▸ hb)
  refine ⟨?_, ?_, ?_⟩
  · exact rtPostRel_view hpost.toCall (shared_of_post hs hpost (fun q hq ↦ hst q (.inl hq)) (fun q hq hx ↦ hG q hx (.inl hq))
      (fun b hb _ ↦ hlive ▸ hb) hnew) fixed_plain (fun _ ↦ .inl) (fun _ ↦ .inl) fun _ hq ↦ .inr (.inr (.inl (heldMem_sub hnew hq)))
  · exact fun q hq ↦ hq.elim (fun hq ↦ (hng q hq).imp_left .inl) fun hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inl (heldMem_sub hnew hq)))) False.elim
  · simp only [view, hlive]

/-- **The lock at a call from `plainRt rt Sh`**: free, data memory off the runtime `rt`, the call's stack and every byte that is none of
`plainRt rt Sh`'s own. -/
theorem lock_at {Sh : Shared} (hSh : LockShared Sh) (hnw : NoWrap (addrOf envLockLabel) 12) {H : BitVec 64 → Prop}
    (hs : Sh.At σ m.dmem H) (hst : ∀ q, HeldMem σ H q ∨ False → ¬ scratchRet m S q) :
    EnvLockAt S σ (fun q ↦ ¬ (plainView σ H).own q) m := by
  obtain ⟨h1, h2⟩ := hSh hs
  refine ⟨h1, fun i hi ↦ (Sh.off hs _ (h2 _ (inRange_add hi))).1, hnw, fun l hl i hi hq ↦ ?_, fun i hi ↦ ?_⟩
  · exact (Sh.off hs _ (h2 _ hq)).2.2 l hl i hi (by unfold InRange; simp)
  · have hx := h2 _ (inRange_add hi)
    exact ⟨hst _ (.inl (.inl hx)), (Sh.off hs _ hx).2.1, fun h ↦ h (.inr (.inl (.inl hx)))⟩

end

/-- **The lookup of `DBG_PROF` from `execute_once`**, at the runtime that owns the shared memory: `ENV_LOCK`'s state comes from the runtime's
invariant. -/
theorem EnvVarDbgProfSpec.plain [Host] {rt : Runtime} {S : Nat} (h : EnvVarDbgProfSpec rt S) {Sh : Shared} (hSh : LockShared Sh)
    (hnw : NoWrap (addrOf envLockLabel) 12) (σ : RtState) :
    Spec (Kraken.label! envVarLabel) (EnvVarCall (plainRt rt Sh) S σ)
      (fun m m' ↦ EnvVarPost (plainRt rt Sh) S σ m m' ∧ m'.df = false) := fun m hm ↦ by
  obtain ⟨r, H, rfl, hr, hs, -, hst⟩ := rtPre_unview hm.rtp
  have hL := lock_at hSh hnw hs hst
  -- a byte that is none of `plainRt`'s own is off the lock
  have apart : ∀ {a : BitVec 64} {n : Nat}, 0 < n → (∀ i < n, ¬ (plainView r H).own (a + BitVec.ofNat 64 i)) →
      Apart (addrOf envLockLabel) 12 a n := fun hn ha ↦
    ProverAsm.Runtime.X64.Reserve.apart_of (P := (plainView r H).own) (Q := fun q ↦ ¬ (plainView r H).own q) (by decide) hn
      (fun i hi ↦ Classical.not_not.mp (hL.2.2.2.2 i hi).2.2) ha fun _ h h' ↦ h' h
  have off : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, ¬ (plainView r H).own (a + BitVec.ofNat 64 i)) → ∀ i < 12,
      ¬ InRange a n (addrOf envLockLabel + BitVec.ofNat 64 i) := fun ha i hi hq ↦ by
    obtain ⟨j, hj, e⟩ := range_exists hq
    exact (hL.2.2.2.2 i hi).2.2 (e ▸ ha j hj)
  have hpre : EnvVarPre rt S r m := ⟨hr, hm.align, hm.df, hm.len, hm.key, hm.keyNw, fun i hi ↦ (hm.keyOff i hi).2, hm.resMap, hm.resNw,
    hm.resGot, fun i hi ↦ ⟨fun ho ↦ (hm.resOff i hi).1 (.inl ho), (hm.resOff i hi).2⟩,
    ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun i hi ↦ ⟨(hL.2.2.2.2 i hi).1, (hL.2.2.2.2 i hi).2.1, fun hq ↦
      hq.elim (off (fun j hj ↦ (hm.resOff j hj).1) i hi) (off (fun j hj ↦ (hm.keyOff j hj).1) i hi)⟩⟩,
    fun l hl ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hm.slots l hl
      exact ⟨h1, h2, h3, apart (by decide) fun i hi ↦ (h4 i hi).1, fun i hi ↦ ⟨fun ho ↦ (h4 i hi).1 (.inl ho), (h4 i hi).2⟩⟩⟩
  refine (h r m hpre).mono fun st ⟨a, b, ⟨r', hpost, hng, hlive, hhole, w0, w8⟩, hdf⟩ ↦ ?_
  obtain ⟨p1, p2, p3⟩ := post_plain hs hst (fun q hq hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    exact (hm.resOff i (Nat.lt_trans hi (by decide))).1 (.inr (.inl hx))) hpost hng hlive
  exact ⟨a, b, ⟨plainView r' H, p1, p2, p3, hhole, w0, w8⟩, hdf⟩

end

#guard_axioms lockShared_vocab
#guard_axioms lock_at
#guard_axioms post_plain
#guard_axioms EnvVarDbgProfSpec.plain

end ProverAsm.Runtime
