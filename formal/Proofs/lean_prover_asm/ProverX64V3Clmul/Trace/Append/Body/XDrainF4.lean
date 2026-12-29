module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainF1

/-!
# The vtable's `call` slot at `drain`'s entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `XOR` vtable's `call` slot at `drain`'s entry** holds the trampoline, as at the entry. -/
theorem AtXDrainEntry.vtSlot {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) :
    WordAt st.data.dmem (Tbl.vt .xor + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! (Tbl.kind .xor).trampoline).toBitVec.toNat := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, hT, -⟩ := hs
    exact hT
  have he := (append_call_pre h.toAppendCallPre).pub .xor
  exact (h.vt .xor).of_agree fun i hi ↦ AtXDrainEntry.kept h hs (he.vtK i hi) (he.vtIt i hi) (h.poolVt hT .xor i hi)

end

end

#guard_axioms AtXDrainEntry.vtSlot

end ProverX64V3Clmul.Trace.Append.Body
