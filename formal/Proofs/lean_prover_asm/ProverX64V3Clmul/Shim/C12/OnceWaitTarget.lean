import ProverAsm.Runtime.OncePhase
import ProverAsm.Runtime.X64.OnceAgain
import ProverX64V3Clmul.Runtime.Threads.Design.X64
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# C12.15: a claim that finds the `Once` word COMPLETE or RUNNING

- `dlogOnceAcquire`: a reader that finds `TABLE` COMPLETE has the whole table;
- `onceWaiterWaits`: a caller that finds the word RUNNING comes to its futex wait;
- `onceWaiterResumes`: after any return of that wait the code returns (COMPLETE) or waits again (RUNNING).

The claim that runs the closure is landed elsewhere (`OnceWalk.begin_run`, `end_run`, `done_run`), and so is the phase of the word for a job that is `Safe` (`Safe.once_phase`).

**Not here**: two threads in `Once::call` on the same word in one run. The thread model has each worker's own start `Once` only. For a shared word it needs a rely: the others write
the word only from INCOMPLETE to RUNNING, from RUNNING to COMPLETE, and its bit of a waiting caller.
-/

namespace Deployment.C12.Target

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier (InRegions)

/-- **C12.15: a reader that finds `TABLE` COMPLETE** has the whole table, in its own runtime state `σ`. `postCallback` is the state at the publisher's return from the closure.
Other workers may have allocated and freed since then: only the table's blocks are still live (`∈ σ.live` in the text below), and only the table's bytes are as they were. The reader's
view of these bytes is a premise: the job's machine gives it (the table's blocks are shared and no claim writes them), not this text. -/
def dlogOnceAcquire [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (published : GPowHdr) (postCallback : Conf) (acquire : MachineState) : Prop :=
  let table := addrOf tableLabel
  let once := table + BitVec.ofNat 64 onceOff
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k →
  OncePhase once postCallback 1 →
  TableBuilt postCallback.gh.rt postCallback.mem published →
  acquire.pc = Kraken.label! onceCallLabel → reg acquire.data .rdi = once →
  OncePre rt S σ (Kraken.label! tableClosureLabel) acquire.data →
  WordAt acquire.data.dmem once 4 0 →
  Mapped acquire.data.dmem table tableBytes → NoWrap table tableBytes → GotApart table tableBytes →
  (∀ q, TableMem (some published) q → ¬ σ.own q ∧ ¬ scratchRet acquire.data (S + onceFrame) q) →
  (∀ q, TableMem (some published) q → ¬ InRange once 4 q → acquire.data.dmem.get? q = postCallback.mem.get? q) →
  (∀ b ∈ published.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ.live) →
  Eventually (step1 Host.exe) (fun returned ↦ returned.pc = retOf acquire.data ∧ rspOf returned.data = rspOf acquire.data + 8#64 ∧ returned.data.df = false ∧
    RtAt rt σ returned.data.dmem ∧ DlogTableAt σ returned.data.dmem (some published)) acquire

local notation "tbl" => addrOf tableLabel
local notation "onc" => addrOf tableLabel + BitVec.ofNat 64 onceOff

theorem dlogOnceAcquire_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (published : GPowHdr) (postCallback : Conf) (acquire : MachineState) :
    dlogOnceAcquire rt S k σ published postCallback acquire := by
  intro hp _ hb hpc hdi hpre h0 hmap hnw hgot hoff hsame hlive
  obtain ⟨m, pc⟩ := acquire
  obtain rfl : pc = _ := hpc
  have run := OnceWalk.zero_run hp hpre (hdi ▸ h0) (Q := fun _ _ _ ↦ True)
  refine run.mono fun v ⟨h1, h2, _, h4, _, h6, _⟩ ↦ ⟨h1, h2, h4, ?_⟩
  obtain ⟨hk, hs⟩ := h6 (hdi ▸ h0)
  obtain ⟨hst, hinv, hla, hsc, hg, hgo⟩ := hpre.1
  have ret : ∀ p, scratch m (S + onceFrame) p → scratchRet m (S + onceFrame) p := fun p hp ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hst.1] at hp
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hst.1 hst.2.1]
    omega
  -- The return's memory has the table's bytes.
  have same : ∀ p, TableMem (some published) p → v.data.dmem.get? p = m.dmem.get? p := fun p hp ↦ hs p fun h ↦ (hoff p hp).2 (ret p h)
  have off : ∀ p, InRange tbl gpowBytes p ∨ InRegions (published.blocks ProverAsm.Model.Hints.babyTable) p → TableMem (some published) p := fun p hp ↦
    hp.imp (fun h ↦ Nat.lt_of_lt_of_le h (by decide)) fun h ↦ ⟨_, rfl, h⟩
  have inT : ∀ {o n i : Nat}, o + n ≤ tableBytes → i < n → InRange tbl tableBytes (tbl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h hi ↦ inRange_off (by omega)
  have notOnce : ∀ p, InRange tbl tableBytes p → (p - tbl).toNat < onceOff → ¬ InRange onc 4 p := fun p _ hlt h ↦ by
    obtain ⟨i, hi, rfl⟩ : ∃ i < 4, p = onc + BitVec.ofNat 64 i := ⟨(p - onc).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
    have e : (onc + BitVec.ofNat 64 i - tbl).toNat = onceOff + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      unfold onceOff
      omega
    omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have blockOff : ∀ p, InRegions (published.blocks ProverAsm.Model.Hints.babyTable) p → ¬ InRange onc 4 p := fun p ⟨b, hb, hq⟩ h ↦ by
    have hq' : InRange tbl tableBytes p := by
      obtain ⟨i, hi, rfl⟩ : ∃ i < 4, p = onc + BitVec.ofNat 64 i := ⟨(p - onc).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
      exact inT (o := onceOff) (n := 4) (by decide) hi
    have ha := List.rel_of_pairwise_cons b4.2 hb
    have hnw' := (b3 b hb).2.2
    rw [NativeRustcX64.Sym.inRange_iff hnw] at hq'
    rw [NativeRustcX64.Sym.inRange_iff hnw'] at hq
    unfold Apart at ha
    dsimp only at ha
    omega
  have eq : ∀ p, TableMem (some published) p → ¬ InRange onc 4 p → v.data.dmem.get? p = postCallback.mem.get? p := fun p hp h ↦ (same p hp).trans (hsame p hp h)
  refine ⟨⟨rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun h ↦ hsc p (ret p h) hp, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi h ↦ hgo l hl i hi (ret _ h)⟩,
    fun i hi ↦ hk _ (hmap i hi), hnw, fun p ⟨r, hr, hq⟩ ↦ ?_, hgot, h0.of_agree fun i hi ↦ same _ (.inl (inT (o := onceOff) (n := 4) (by decide) hi)), ?_, ?_, fun b hb ↦ ?_, b4, b5⟩
  · obtain rfl := List.mem_singleton.1 hr
    exact (hoff p (.inl hq)).1
  · refine b1.of_agree fun p hp ↦ eq p (off p hp) ?_
    rcases hp with hp | hp
    · exact notOnce p (Nat.lt_of_lt_of_le hp (by decide)) (Nat.lt_of_lt_of_le hp (by decide))
    · exact blockOff p hp
  · refine b2.of_agree fun i hi ↦ ?_
    have hq := inT (o := giantOff) (n := 8) (by decide) hi
    refine eq _ (.inl hq) (notOnce _ hq ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    unfold giantOff onceOff
    omega
  · refine ⟨hlive b hb, fun i hi ↦ ?_, (b3 b hb).2.2⟩
    exact hk _ ((hla.2.2 b (hlive b hb)).1 i hi)

/-- The arguments at the wait are those of the thread model's contract. -/
theorem waitReady_futex [Host] {k : Nat} {m : MachineData} {s : MachineState} (h : OnceWalk.WaitReady k m s) : ProverAsm.Threads.X64.FutexWaitPre s.data := h.futex

/-- **C12.15: a caller that finds the word RUNNING** comes to its futex wait. The word is at a multiple of 4, and the GOT slot holds `__errno_location`.

The premise on the GOT slot was added on 1 January 2027: the state at the wait says which address the code calls after a failed wait. -/
def onceWaiterWaits [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (f : Int64) (m : MachineData) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k → OnceWalk.EntryOk rt S σ f m → SlotBound m "__errno_location" → (reg m .rdi).toNat % 4 = 0 →
  OnceRunning m.dmem (reg m .rdi) → Eventually (step1 Host.exe) (OnceWalk.WaitReady k m) ⟨m, Kraken.label! onceCallLabel⟩

theorem onceWaiterWaits_holds [Host] (rt : Runtime) (S k : Nat) (σ : RtState) (f : Int64) (m : MachineData) : onceWaiterWaits rt S k σ f m := OnceWalk.waits_run

/-- **C12.15: after any return `u` of that wait** (woken, for no reason, or failed: nothing is said of RAX), in the memory that the other threads left there, with the runtime at `σ'`.
The frame above the call's slot is as at the wait. If the word is COMPLETE, the code returns to its caller. If the word is still RUNNING, it waits again, for the same call in a memory
`d` that differs from `u`'s on the call's stack only, and the premises of this text hold there again. That a waiter is woken at all is the named assumption FairWorkers, and no part
of this text.

**The run is of this code alone.** In the real process another thread can write the word inside it, for example COMPLETE between the code's load and its futex call. The kernel then
returns with an error, which is a return of the wait as in this text. But no theorem joins the two: the thread model needs a rely on the shared word.

A POISONED word is not covered, as no claim panics.

Corrected on 1 January 2027. The first text was false. It did not say what R12, R14 and R15 hold at the wait, and the code calls through R14 and R15 (now in `WaitReady`). It also said
that memory differs from `u`'s in the frame and the word only, but `__errno_location` may write its own stack below them (now `d`). -/
def onceWaiterResumes [Host] (rt : Runtime) (S k : Nat) (σ σ' : RtState) (f : Int64) (e : BitVec 64) (m : MachineData) (s u : MachineState) : Prop :=
  NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k → OnceWalk.EntryOk rt S σ f m → (reg m .rdi).toNat % 4 = 0 →
  OnceWalk.WaitReady k m s → OnceWalk.EntryOk rt S σ' f { m with dmem := u.data.dmem } → Hrk.ErrnoLocationSpec rt S e →
  u.pc = retOf s.data → rspOf u.data = rspOf s.data + 8#64 → u.data.df = false →
  (∀ g, calleeSaved g = true → u.data.regs.get64 g = s.data.regs.get64 g) →
  (∀ j, 8 ≤ j → j < 120 → u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j) = s.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 j)) →
  (WordAt u.data.dmem (reg m .rdi) 4 0 ∨ OnceRunning u.data.dmem (reg m .rdi)) →
  Eventually (step1 Host.exe) (fun v ↦
    (WordAt u.data.dmem (reg m .rdi) 4 0 ∧ OnceWalk.Returned m 0 (scratch m (S + onceFrame)) u v) ∨
      (OnceRunning u.data.dmem (reg m .rdi) ∧ ∃ d, Kept u.data.dmem d ∧ SameOutside u.data.dmem d (scratch m (S + onceFrame)) ∧
        OnceWalk.EntryOk rt S σ' f { m with dmem := d } ∧ OnceWalk.WaitReady k { m with dmem := d } v)) u

theorem onceWaiterResumes_holds [Host] (rt : Runtime) (S k : Nat) (σ σ' : RtState) (f : Int64) (e : BitVec 64) (m : MachineData) (s u : MachineState) :
    onceWaiterResumes rt S k σ σ' f e m s u := fun hp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ↦ OnceWalk.resumes_run hp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

#guard_axioms dlogOnceAcquire_holds
#guard_axioms onceWaiterWaits_holds
#guard_axioms onceWaiterResumes_holds

end Deployment.C12.Target
