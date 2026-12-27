module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainA1

/-!
# The workers' array at the wake loop's start is the entry's (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The workers' array at the wake loop's start (`mW`) is the entry's**: it is the pool's memory off the `Pool`, which neither
the head, the lock, the guard nor the window wrote. -/
theorem XDrainEntry.arr (h : AppendCallSite rt S Sw Sd C m) {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr}
    {cp : Nat → BitVec 64} {dp : BitVec 64} {mL mW : MachineData} (hT : 2 ≤ C.T)
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL) (x : XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW) :
    ∀ q, InRange C.wp (workerBytes * C.T) q → mW.dmem.get? q = m.dmem.get? q := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n1 := (PoolAt.bytes hpa).2
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at n1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff n1] at h2
    unfold Apart at hA
    omega
  intro q hq
  refine (x.same q fun hw ↦ ?_).trans (r.poolMem h hT q ⟨hT, .inr (.inl hq)⟩)
  rcases hw with hl | hs | hw
  · exact arrOff q hq (xlockIn hl)
  · exact poolLow q ⟨hT, .inr (.inl hq)⟩ (slot_range_low hF (by omega) hs)
  · exact arrOff q hq hw.pool.1

end

end

#guard_axioms XDrainEntry.arr

end ProverX64V3Clmul.Trace.Append.Body
