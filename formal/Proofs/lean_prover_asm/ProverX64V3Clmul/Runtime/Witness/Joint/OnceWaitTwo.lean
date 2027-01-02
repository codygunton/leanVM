import ProverX64V3Clmul.Runtime.Witness.Joint.Field
import ProverX64V3Clmul.Shim.C12.OnceWaitTarget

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

end ProverX64V3Clmul.Runtime.Witness.Joint
