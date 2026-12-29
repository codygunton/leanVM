module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainF1

/-!
# `WORKER_ID` at `drain`'s entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`WORKER_ID` at `drain`'s entry is `0`**, the entry's. -/
theorem AtXDrainEntry.cell {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : WordAt st.data.dmem C.cell 8 0 := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, hT, -⟩ := hs
    exact hT
  have PP := h.pool hT
  have he := (append_call_pre h.toAppendCallPre).pub .xor
  have hc0 : WordAt m.dmem C.cell 8 0 := (h.entry hT .xor).ready.1.2.2.1
  have hag : ∀ i < 8, st.data.dmem.get? (C.cell + BitVec.ofNat 64 i) = m.dmem.get? (C.cell + BitVec.ofNat 64 i) := fun i hi ↦
    have hq : InRange C.cell 8 (C.cell + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    AtXDrainEntry.kept h hs (he.pubK _ (.inr (.inr hq))) (fun hit ↦ h.pub.itCell ((eq_of_inRange_one hit) ▸ hq))
      (PP.cellApart i hi)
  exact hc0.of_agree hag

end

end

#guard_axioms AtXDrainEntry.cell

end ProverX64V3Clmul.Trace.Append.Body
