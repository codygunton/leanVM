module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainA1
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA2
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA6

/-!
# What memory keeps from the lock to `drain`'s entry in the `XOR` table's publication (x86-64)

`XDrainEntry.keep`: at `drain`'s entry, a byte off the pool's memory and the frame's stack is the lock's machine's, and a byte of
the `Pool` is the window's.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **What memory keeps from the lock to `drain`'s entry**, off the pool's memory and the frame's stack (`low`): the lock's machine's
bytes; and a byte of the `Pool` is the window's. -/
theorem XDrainEntry.keep (h : AppendCallSite rt S Sw Sd C m) {st : MachineState} {dS dT dJ d2 : DataMem}
    {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {mL mW md0 : MachineData} (hT : 2 ≤ C.T)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW)
    (w : XWoken C Sw mW md0) (hsm : SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8)) :
    (∀ q, ¬ PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q → st.data.dmem.get? q = mL.dmem.get? q) ∧
      (∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = mW.dmem.get? q) := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have lockIn : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun _ hq ↦ xlockIn hq
  -- The workers' array at the window is the entry's.
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n1 := (PoolAt.bytes hpa).2
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at n1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff n1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → mW.dmem.get? q = m.dmem.get? q := fun q hq ↦
    (x.same q fun hw ↦ hw.elim (fun hl ↦ arrOff q hq (lockIn q hl)) fun hw ↦ hw.elim
      (fun hs ↦ poolLow q ⟨hT, .inr (.inl hq)⟩ (slot_range_low hF (by omega) hs)) fun hw ↦ arrOff q hq hw.pool.1).trans
      (r.poolMem h hT q ⟨hT, .inr (.inl hq)⟩)
  have hwk : WakeOk C.p C.wp C.T mW.dmem := PP.wakeOk.of_agree hArr
  have callOff : ∀ q, InRange (C.F - 8#64) 8 q → low C.F S q := fun q hq ↦
    low_of_frame hF (xslot8_frame hq)
  -- From the window's machine: off the parker words and the futex wake's stack.
  have kW : ∀ q, ¬ Parkers C.wp C.T mW.dmem q → ¬ low C.F S q → st.data.dmem.get? q = mW.dmem.get? q := fun q hk hl ↦
    (hsm q fun hc ↦ hl (callOff q hc)).trans (w.woken.2 q fun hx ↦ hx.elim hk fun hst ↦ hl (wakeSt_low hF hP.sw hst))
  refine ⟨fun q hpm hl ↦ (kW q (fun ⟨i, hi, ho, hin⟩ ↦ hpm ?_) hl).trans
      (x.same q fun hw ↦ hw.elim (fun hl' ↦ hpm ⟨hT, .inl (lockIn q hl')⟩) fun hw ↦ hw.elim
        (fun hs ↦ hl (slot_range_low hF (by omega) hs)) fun hw ↦ hpm ⟨hT, .inl hw.pool.1⟩),
    fun q hq ↦ kW q (fun ⟨i, hi, ho, hin⟩ ↦ ?_) (poolLow q ⟨hT, .inl hq⟩)⟩
  · have ho0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho
    rw [parkerOf_congr hi hArr] at hin
    exact ⟨hT, .inr (.inr ⟨i, hi, ho0, hin⟩)⟩
  · exact not_range4 (P := fun q ↦ InRange C.p ProverAsm.Runtime.poolBytes q)
      (fun j hj ↦ ((hwk.parker i hi ho).2 j hj).1) hin hq

end

end

#guard_axioms XDrainEntry.keep

end ProverX64V3Clmul.Trace.Append.Body
