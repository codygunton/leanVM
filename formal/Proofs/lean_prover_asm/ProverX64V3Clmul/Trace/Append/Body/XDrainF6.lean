module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA3

/-!
# The job's words and the counts in the `Pool` at `drain`'s entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A word of the `Pool` at `drain`'s entry is the window's.** -/
theorem AtXDrainEntry.poolWord {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) {o k v : Nat} (ho : o + k ≤ 640)
    (hw : ∀ mL mW : MachineData, XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW → WordAt mW.dmem (C.p + BitVec.ofNat 64 o) k v) :
    WordAt st.data.dmem (C.p + BitVec.ofNat 64 o) k v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, mW, md0, -, -, -, hT, r, x, w, hk, hsm, hrsp, hrdi, -, -, hdf, -⟩ := hs
  have kP := (XDrainEntry.keep h hT r x w hsm).2
  exact (hw mL mW x).of_agree fun i hi ↦ kP _ (xpool_off ho hi)

end

end

#guard_axioms AtXDrainEntry.poolWord

end ProverX64V3Clmul.Trace.Append.Body
