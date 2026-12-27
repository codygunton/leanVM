module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA4

/-!
# `drain`'s stack at its entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`drain`'s stack at its entry**: `Sd + drainFrame` bytes below RSP `F - 8`, `low`, mapped since the lock; RSP `8` modulo `16`. -/
theorem AtXDrainEntry.stack {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : StackOk st.data (Sd + drainFrame) ∧ (rspOf st.data).toNat % 16 = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, mW, md0, -, -, -, hT, r, x, w, hk, hsm, hrsp, hrdi, -, -, hdf, -⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hFlo := hF.lo
  have hFhi := hF.hi
  have hsd : Sd + 128 ≤ S := hP.sd
  have hal := hP.align
  have hfb := hF.fb
  have e : (rspOf st.data).toNat = C.F.toNat - 8 := by rw [hrsp, hfb]
  have hmap : Mapped st.data.dmem (rspOf st.data - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) := fun i hi ↦
    have hl : low C.F S (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i) :=
      xstack_low hFlo hFhi (by rw [show drainFrame = 128 from rfl]; omega) hi
    hrsp ▸ hk _ (w.woken.1 _ (x.kept _ (r.rs.lowOk _ hl).1))
  have h1 : Sd + drainFrame ≤ (rspOf st.data).toNat := by rw [e, show drainFrame = 128 from rfl]; omega
  have h2 : (rspOf st.data).toNat + 8 ≤ 2 ^ 64 := by rw [e]; omega
  have h3 : (rspOf st.data).toNat % 16 = 8 := by rw [e]; omega
  exact ⟨⟨h1, h2, hmap⟩, h3⟩

end

end

#guard_axioms AtXDrainEntry.stack

end ProverX64V3Clmul.Trace.Append.Body
