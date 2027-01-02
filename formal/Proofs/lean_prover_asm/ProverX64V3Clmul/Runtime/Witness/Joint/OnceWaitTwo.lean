import ProverX64V3Clmul.Runtime.Witness.Joint.Field
import ProverX64V3Clmul.Shim.C12.OnceWaitTarget
import ProverX64V3Clmul.Runtime.Witness.Joint.RandomState
import ProverX64V3Clmul.Runtime.TraceBack

/-!
# C12.15 with two threads on one `Once` word, on the joint host

Example (b) of the thread model's examples (`EXAMPLES-TWO-THREADS.tsv`, row C12.15): two threads in `Once::call` on
the same word. One of them has begun the call and stands in its closure: the word is RUNNING (`1`). The other one
enters `Once::call` on the same word. `onceWaiterWaits`' premises hold at its entry together (`waits_two`): the code
placed, `EntryOk` (the runtime, the frame, the closure's vtable, the GOT slot of `__errno_location` apart from the
word), the slot bound to `__errno_location`, the word at a multiple of 4 and RUNNING; so it comes to its futex wait.

The state is `Field.lean`'s for C12.14 (`mOnce`) with the word RUNNING in place of INCOMPLETE: the memory of a process
with a pool of two threads (`TwoState.dT`), RSP `0x20100008`, the word at `0x20002000`, the closure's vtable at
`0x20003000`. It is built: no run is shown to reach it.

Then the first thread finishes its closure, makes the word COMPLETE (`0`) and wakes the second (`resumes_two`): the
second's execution from its entry comes to the wait, and its wait returns (`wakeRet`: RSP 8 higher, the other registers
kept, the memory with the word `0`). `onceWaiterResumes`' premises hold at that return, with `__errno_location` the
witness library's (`errno_spec`); `EntryOk` in the return's memory is `entryOk_word`. So the second thread returns to
its caller.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.EntryLoaded
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The `Once` word RUNNING (`1`, set by the thread in the closure) at `0x20002000`, and the closure's address at `32`
of its vtable at `0x20003000`. -/
def esRun (f : Int64) : List Commit.Ent :=
  [(0x20002000#64, 4, [1, 0, 0, 0]), (0x20003020#64, 8, Commit.w f.toBitVec.toNat)]

theorem data_run (f : Int64) : Data (esRun f) where
  len := by simp [esRun, Commit.w, NativeRustc.length_wordBytes]
  lay := by
    show Commit.LayOk [(0x20002000#64, 4), (0x20003020#64, 8)]
    decide
  area := by
    simp only [esRun, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

section
variable [End]

/-- The second thread's state at its call: RDI the shared `Once`, RSI the closure's data, RDX its vtable. -/
abbrev mRun (f : Int64) : MachineData := mCall (esRun f) 0x20002000 0x20002000 0x20003000

theorem run_word (f : Int64) : WordAt (mRun f).dmem (0x20002000#64) 4 1 :=
  wordAt_of_digits (by decide) fun i hi => by
    refine (dT_holds (G := slotOf) (C := startOf cellsAt) (data_run f) _ List.mem_cons_self i hi).trans ?_
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

/-- **`EntryOk` holds at the second thread's call**, with 64 bytes of stack for the closure. -/
theorem run_entry (f : Int64) : OnceWalk.EntryOk (wrt 64) 64 sT f (mRun f) := by
  have hD := data_run f
  have hF := factsS
  have hs : StackAt (mRun f) (64 + onceFrame) 0x200F0008 0x20100008 := mCall_stack (by decide)
  obtain ⟨e, h1, h2⟩ := hF.slot "__errno_location" (by decide +kernel)
  have hin : ∀ {q : BitVec 64}, InRange 0x20002000#64 4 q → 0x20002000 ≤ q.toNat ∧ q.toNat < 0x20002004 := fun h =>
    rgN (A := 0x20002000) (n := 4) h (by decide)
  refine ⟨hs.rtPre hF hD rfl, rfl, mCall_rsp _ _ _ _, show NoWrap 0x20002000#64 4 by unfold NoWrap; decide,
    fun p hp => ⟨fun ho => ?_, fun hx => ?_⟩, got_free hF fun q hq => ?_, ?_,
    show NoWrap 0x20003020#64 8 by unfold NoWrap; decide, fun p hp => ⟨fun hx => ?_, fun hx => ?_⟩, ⟨?_, ?_, fun i hi hx => ?_⟩, ?_⟩
  · have := hin hp
    have := (own_at ho).1
    omega
  · have := hin hp
    have := hs.inside hx
    omega
  · have := hin hq
    omega
  · have h := ProverAsm.Witness.TranscriptTier.wordAt8 (w := UInt64.ofNat f.toBitVec.toNat) (dT_holds (G := slotOf) (C := startOf cellsAt) hD
      (0x20003020#64, 8, Commit.w f.toBitVec.toNat) (List.mem_cons_of_mem _ List.mem_cons_self))
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (BitVec.isLt _)] at h
  · have := rgN (A := 0x20003020) (n := 8) hp (by decide)
    have := hs.inside hx
    omega
  · have := rgN (A := 0x20003020) (n := 8) hp (by decide)
    have := hin hx
    omega
  · rw [e]
    exact dT_mapped hD (by omega)
  · rw [e]
    unfold NoWrap
    rw [nat_ofNat (by omega)]
    omega
  · have := hs.inside hx
    rw [e, nat_add (by omega)] at this
    omega
  · rw [e]
    unfold Apart
    rw [nat_ofNat (by omega)]
    right
    show slotOf "__errno_location" + 8 ≤ (0x20002000#64).toNat
    have : (0x20002000#64).toNat = 0x20002000 := by decide
    omega

/-- **The GOT slot of `__errno_location` holds its address** in the second thread's memory. -/
theorem run_slot (f : Int64) : SlotBound (mRun f) "__errno_location" :=
  (loader_at factsS (data_run f) rfl).got _ (by decide +kernel)

end

/-- **Example (b) of C12.15**: two threads in `Once::call` on one word, the first in its closure (the word RUNNING),
the second at the call's entry. All premises of `onceWaiterWaits` hold at the second's state, which comes to its futex
wait. -/
theorem waits_two : ∃ (k : Nat) (f : Int64) (σ : RtState) (m : MachineData),
    Placed ProverX64V3Clmul.Isa.OnceCall.code k ∧ OnceWalk.EntryOk (wrt 64) 64 σ f m ∧ SlotBound m "__errno_location" ∧
    (reg m .rdi).toNat % 4 = 0 ∧ OnceRunning m.dmem (reg m .rdi) ∧
    Eventually (step1 Host.exe) (OnceWalk.WaitReady k m) ⟨m, Kraken.label! onceCallLabel⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have ha : (reg (mRun 0) .rdi).toNat % 4 = 0 := by show (0x20002000#64 : BitVec 64).toNat % 4 = 0; decide
  obtain ⟨k, hk⟩ := placedS_Isa_OnceCall
  have he := run_entry 0
  have hsl := run_slot 0
  have hr : OnceRunning (mRun 0).dmem (reg (mRun 0) .rdi) := .inl (run_word 0)
  exact ⟨k, 0, sT, mRun 0, hk, he, hsl, ha, hr,
    Deployment.C12.Target.onceWaiterWaits_holds (wrt 64) 64 k sT 0 (mRun 0) hk he hsl ha hr⟩

#guard_axioms waits_two

/-! ## A return of the wait -/

open NativeRustcX64.Sym (get64_set64_self)

/-- **`EntryOk` in a memory that differs from the entry's on the call's frame and the word only**: the word is none of
the runtime's bytes, no GOT slot, and not the closure's address in its vtable. -/
theorem entryOk_word {rt : Runtime} {S : Nat} {σ : RtState} {f : Int64} {m : MachineData} (h : OnceWalk.EntryOk rt S σ f m)
    {d : DataMem} (hk : Kept m.dmem d) (hs : SameOutside m.dmem d fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) :
    OnceWalk.EntryOk rt S σ f (OnceWalk.inMem m d) := by
  have fr : ∀ p, onceFrameAt m p → scratchRet m (S + onceFrame) p := fun p hp ↦ (OnceWalk.frame_scratch h.1 hp).2
  obtain ⟨⟨hst, hinv, hla, hsc, hg, hgo⟩, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨⟨⟨hst.1, hst.2.1, fun i hi ↦ hk _ (hst.2.2 i hi)⟩, rt.inv_frame σ _ _ hinv fun p hp ↦ hs p ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, hsc, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs ?_, hgo⟩,
    h2, h3, h4, h5, h6, h7.of_agree fun i hi ↦ hs _ ?_, h8, h9, ⟨fun i hi ↦ hk _ (h10.1 i hi), h10.2⟩, h11⟩
  · rintro (h | h)
    · exact hsc p (fr p h) hp
    · exact (h5 p h).1 hp
  · rintro l hl i hi (h | h)
    · exact hgo l hl i hi (fr _ h)
    · exact h6 l hl i hi h
  · rintro (h | h)
    · exact (h9 _ (inRange_add (by decide) hi)).1 (fr _ h)
    · exact (h9 _ (inRange_add (by decide) hi)).2 h

/-- The first thread's end of its closure: the word COMPLETE (`0`) in the memory `d`. -/
def complete (d : DataMem) : DataMem := writeBytes d 0x20002000#64 (fun _ ↦ 0) 4

/-- **A return of the futex wait at `s`**: at the return address, RSP `8` higher, the other registers kept, in the
memory where the first thread has made the word COMPLETE. -/
def wakeRet (s : MachineState) : MachineState :=
  ⟨{ s.data with regs := s.data.regs.set64 .rsp (rspOf s.data + 8#64), dmem := complete s.data.dmem }, retOf s.data⟩

theorem complete_off {d : DataMem} {p : BitVec 64} (hp : ¬ InRange 0x20002000#64 4 p) : (complete d).get? p = d.get? p := by
  rw [complete, get?_writeBytes _ _ _ _ 4 (by decide)]
  exact ite_eq_right hp

theorem complete_word (d : DataMem) : WordAt (complete d) 0x20002000#64 4 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    have hin : (0x20002000#64 + BitVec.ofNat 64 i - 0x20002000#64).toNat < 4 := by bv_omega
    rw [complete, get?_writeBytes _ _ _ _ 4 (by decide), ite_eq_left hin]
    simp

/-- **Example (b) of C12.15, the waiter woken**: the second thread of `waits_two` comes from its entry `m` to its futex
wait `s` (the execution `t`, at `j`). The first thread finishes its closure, makes the word COMPLETE and wakes it:
its wait returns at `u`. All premises of `onceWaiterResumes` hold there, with `__errno_location` the witness
library's (`errno_spec`), so the second thread returns to its caller. -/
theorem resumes_two : ∃ (k : Nat) (f : Int64) (σ : RtState) (e : BitVec 64) (m : MachineData) (t : Nat → MachineState) (j : Nat) (u : MachineState),
    ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m, Kraken.label! onceCallLabel⟩ ∧
    Placed ProverX64V3Clmul.Isa.OnceCall.code k ∧ OnceWalk.EntryOk (wrt 64) 64 σ f m ∧ (reg m .rdi).toNat % 4 = 0 ∧
    OnceWalk.WaitReady k m (t j) ∧ OnceWalk.EntryOk (wrt 64) 64 σ f { m with dmem := u.data.dmem } ∧
    Hrk.ErrnoLocationSpec (wrt 64) 64 e ∧ u.pc = retOf (t j).data ∧ rspOf u.data = rspOf (t j).data + 8#64 ∧ u.data.df = false ∧
    (∀ g, calleeSaved g = true → u.data.regs.get64 g = (t j).data.regs.get64 g) ∧
    (∀ i, 8 ≤ i → i < 120 → u.data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 i) = (t j).data.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 i)) ∧
    WordAt u.data.dmem (reg m .rdi) 4 0 ∧
    Eventually (step1 Host.exe) (fun v ↦ OnceWalk.Returned m 0 (scratch m (64 + onceFrame)) u v) u := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Isa_OnceCall
  have he := run_entry 0
  have ha : (reg (mRun 0) .rdi).toNat % 4 = 0 := by show (0x20002000#64 : BitVec 64).toNat % 4 = 0; decide
  -- The second thread comes to its wait `s = t j`.
  have hw := Deployment.C12.Target.onceWaiterWaits_holds (wrt 64) 64 k sT 0 (mRun 0) hk he (run_slot 0) ha (.inl (run_word 0))
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ False.elim h) ⟨mRun 0, Kraken.label! onceCallLabel⟩
  obtain ⟨j, -, hs⟩ := hw.along_trace ht (by rw [h0]; rfl) h0
  have hsp : rspOf (mRun 0) = 0x20100008#64 := rfl
  -- The wait returns at `u`, the word COMPLETE.
  let u := wakeRet (t j)
  have hnow : OnceWalk.EntryOk (wrt 64) 64 sT 0 (OnceWalk.inMem (mRun 0) u.data.dmem) :=
    entryOk_word he (fun p h ↦ kept_writeBytes _ _ _ 4 p (hs.kept p h)) fun p hp ↦ (complete_off fun h ↦ hp (.inr h)).trans (hs.same p hp)
  have hrsp : rspOf u.data = rspOf (t j).data + 8#64 := get64_set64_self (t j).data.regs .rsp (rspOf (t j).data + 8#64)
  have hsv : ∀ g, calleeSaved g = true → u.data.regs.get64 g = (t j).data.regs.get64 g := fun g hg ↦ by
    cases g <;> first | rfl | simp [calleeSaved] at hg
  have hfr : ∀ i, 8 ≤ i → i < 120 → u.data.dmem.get? (rspOf (mRun 0) - 112#64 + BitVec.ofNat 64 i) =
      (t j).data.dmem.get? (rspOf (mRun 0) - 112#64 + BitVec.ofNat 64 i) := fun i _ hi ↦ complete_off (by
    rw [hsp]
    unfold InRange
    bv_omega)
  have hword : WordAt u.data.dmem (reg (mRun 0) .rdi) 4 0 := complete_word _
  -- `__errno_location` of the witness library.
  obtain ⟨_, hent⟩ := entropyS
  obtain ⟨-, p⟩ := placed_append hent
  obtain ⟨-, p⟩ := placed_append p
  obtain ⟨p3, -⟩ := placed_append p
  have herr := errno_spec dfKeptS p3 (ownsBump_wrt 64) 64
  have run := Deployment.C12.Target.onceWaiterResumes_holds (wrt 64) 64 k sT sT 0 bumpW (mRun 0) (t j) u hk he ha hs hnow herr rfl hrsp
    hs.df hsv hfr (.inl hword)
  refine ⟨k, 0, sT, bumpW, mRun 0, t, j, u, ht, h0, hk, he, ha, hs, hnow, herr, rfl, hrsp, hs.df, hsv, hfr, hword, run.mono fun v hv ↦ ?_⟩
  rcases hv with ⟨-, hv⟩ | ⟨h | h, -⟩
  · exact hv
  · exact absurd (hword.2.symm.trans h.2) (by decide)
  · exact absurd (hword.2.symm.trans h.2) (by decide)

#guard_axioms resumes_two

end ProverX64V3Clmul.Runtime.Witness.Joint
