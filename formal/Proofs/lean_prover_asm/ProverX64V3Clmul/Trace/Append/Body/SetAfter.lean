module

public import ProverX64V3Clmul.Trace.Append.Body.SetDispatchJob

/-!
# The `SET` table's dispatch and release, from its opening to `.LRowSetAppend_311` (x86-64)

`AtSOpen.release` (`AtDOpen.release` for the `SET` table): from the opening `o` (`AtSOpen`, whose `PoolWayFree` has the result
mutex free), the one dispatch (`AtSOpen.dispatch`) reaches the wait's `out` with the bytes that the release tests (`XVals`); there
the release (`srel_sel`) ends at `.LRowSetAppend_311` with its writes (`XRelW`). The dispatch's result (`SDispatched`: `Woken`,
`Waited`, `DrainEnd`) is kept for the fix-up and the frees.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `SET` table's dispatch and release from its opening `o`** (x86-64): with `SPool`'s own job witnesses (`SOpened`), a
state at `.LRowSetAppend_311` with the release's writes (`XRelW`) from a state `s` at the wait's `out` with the one dispatch's
result (`SDispatched`). -/
theorem AtSOpen.release {KT : Nat} (hdr : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtSOpen K0 rt S C m o) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      SOpened K0 rt S Sd C m σT d0 m0 σL hv l st σ hc cp dp dJ o.data ∧
      Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Kraken.label! ".LRowSetAppend_311" ∧
        ∃ s σ2 l2, SDispatched K0 rt Sd C hv l σ cp dp o.data s σ2 l2 ∧ XRelW C.p C.F s.data.dmem s'.data) o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, w, hev⟩ := AtSOpen.dispatch (Sw := Sw) hdr h hcode hpT h56 hbud ho
  exact ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, w, hev.bind fun s ⟨hvs, σ2, l2, dd⟩ ↦
    (srel_sel hcode dd.out hvs).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, s, σ2, l2, dd, h2⟩⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.release
