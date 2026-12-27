module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainKeep

/-!
# A byte the resize keeps is the entry's at `drain`'s entry (x86-64)
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A byte the resize keeps, not `IN_TASK` and off the pool's memory, is the entry's at `drain`'s entry.** -/
theorem AtXDrainEntry.kept {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) {q : BitVec 64} (hK : (C.ghost m.dmem).Krd .xor q) (hit : ¬ InRange C.it 1 q)
    (hpm : ¬ PoolMem C.p C.wp C.T m.dmem q) : st.data.dmem.get? q = m.dmem.get? q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, mW, md0, -, -, -, hT, r, x, w, hk, hsm, hrsp, hrdi, -, -, hdf, -⟩ := hs
  have hP := h.toAppendCallPre
  have hy := (append_call_pre hP).thyp .xor
  have ht := (append_call_pre hP).rtab .xor
  have hkL := (XDrainEntry.keep h hT r x w hsm).1 q hpm (hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK)))
  exact hkL.trans (r.rs.keep q ⟨hK, hit⟩).1

end

end

#guard_axioms AtXDrainEntry.kept

end ProverX64V3Clmul.Trace.Append.Body
