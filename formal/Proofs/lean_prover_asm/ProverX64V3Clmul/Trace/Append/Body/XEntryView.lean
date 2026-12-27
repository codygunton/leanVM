module

public import ProverX64V3Clmul.Trace.Append.Body.XCall
public import ProverAsm.Heavy

/-!
# The witnesses of `drain`'s entry that the `XOR` job's bytes take (x86-64)

`AtXDrainEntry.view`: the head (`XHead` at `mL`), the window (`XWin` to `mW`), the wake (`XWoken` to `md0`), and from `md0` the
view's memory kept (`Kept`) and changed only at the return slot `F - 8`, RSP `F - 8`. These are `XHead.viewJob`'s and
`XHead.wayView`'s inputs (`r`, `x`, `w`, `hk`, `hsm`, `hrsp`), all from the same witnesses, so the runtime's state `σ'` of the head
is the one of `JobOk`, of the invariant and of `PoolWay`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

variable [Host] {K0 : Nat} {rt : Runtime} {S Sw : Nat} {C : CallG} {m : MachineData}

/-- **`drain`'s entry's witnesses**: the head, the window, the wake, the call's `Kept` and its one write, RSP `F - 8`. -/
theorem AtXDrainEntry.view {st : MachineState} (hv : AtXDrainEntry K0 rt S Sw C m st) :
    ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL mW md0 : MachineData,
      XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL mW ∧
      XWoken C Sw mW md0 ∧ Kept md0.dmem st.data.dmem ∧
      SameOutside md0.dmem st.data.dmem (InRange (C.F - 8#64) 8) ∧ rspOf st.data = C.F - 8#64 := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, md0, -, -, -, -, r, x, w, hk, hs, hrsp, -⟩ := hv
  exact ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, mW, md0, r, x, w, hk, hs, hrsp⟩

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXDrainEntry.view
