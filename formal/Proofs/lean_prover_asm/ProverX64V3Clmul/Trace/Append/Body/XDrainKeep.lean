module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainK1
public import ProverX64V3Clmul.Trace.Append.Body.XDrainK2
public import ProverX64V3Clmul.Trace.Append.Body.XDrainK3

/-!
# What memory keeps from the lock to `drain`'s entry in the `XOR` table's publication (x86-64)

`XDrainEntry.keep`, from `XDrainEntry.arr`, `XDrainEntry.parkPool` and `XDrainEntry.fromWin`.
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
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have hArr := XDrainEntry.arr h hT r x
  constructor
  · intro q hpm hl
    have hk : ¬ Parkers C.wp C.T mW.dmem q := fun hx ↦ hpm (XDrainEntry.parkPool h hT hArr hx).1
    refine (XDrainEntry.fromWin hF hP.sw w hsm hk hl).trans (x.same q fun hw ↦ ?_)
    rcases hw with hl' | hs | hw
    · exact hpm ⟨hT, .inl (xlockIn hl')⟩
    · exact hl (slot_range_low hF (by omega) hs)
    · exact hpm ⟨hT, .inl hw.pool.1⟩
  · intro q hq
    have hk : ¬ Parkers C.wp C.T mW.dmem q := fun hx ↦ (XDrainEntry.parkPool h hT hArr hx).2 hq
    exact XDrainEntry.fromWin hF hP.sw w hsm hk (poolLow q ⟨hT, .inl hq⟩)

end

end

#guard_axioms XDrainEntry.keep

end ProverX64V3Clmul.Trace.Append.Body
