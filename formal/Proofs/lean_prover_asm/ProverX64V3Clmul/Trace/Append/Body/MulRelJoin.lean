module

public import ProverX64V3Clmul.Trace.Append.Body.MulDispatch

/-!
# The `MUL` table's dispatch and release, from its opening to `.LBB507_203` (x86-64)

`AtMOpen.release`: `xor_release'` for the `MUL` table. From the opening `o` (`AtMOpen`) with the result mutex free there
(`ResultFree`), the one dispatch (`AtMOpen.dispatch`) reaches the wait's `out` (`MOut`) with the bytes the release tests
(`XVals`); there the release (`mrel_sel`) ends at `.LBB507_203` with its writes (`XRelW`). The dispatch's `Woken`, `Waited`
and `DrainEnd` at `out` are kept for the fix-up and the frees. The release's side exits (the mutex contended, a panicking
thread, the mutex poisoned, a waiter on the dispatch lock, a payload) are not reached: their tests fail on `XVals`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The `MUL` table's dispatch and release from its opening `o`**: with `MPubAt`'s own job witnesses (`MRaw` at `POOL`'s test
`st`), a state at `.LBB507_203` with the release's writes (`XRelW`) from a state `s` at the wait's `out` (`MOut`), the pool
contract's `DrainEnd` of the view `mview K0 C Sd o` to `s`'s memory, the workers' array as `Woken` says from the view to `s`,
and `Pool::entry` closed at `s` (`Waited`), all from the one dispatch. -/
theorem AtMOpen.release {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtMOpen K0 rt S C m o) (hrf : ResultFree C o.data.dmem) :
    ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat)
      (st : MachineState) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem),
      MLoopEndAt rt S C m σT d0 m0 σL hv l ∧ MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st ∧
      MRaw rt S C m σT d0 σ hc cp dp dJ st.data ∧ Kept st.data.dmem (mview K0 C Sd o.data).dmem ∧
      (∀ q, ¬ InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.F - 8#64) 8 q → ¬ InRange (slot C.F 24) 8 q →
        (mview K0 C Sd o.data).dmem.get? q = st.data.dmem.get? q) ∧ PoolWay rt C m σ l (mview K0 C Sd o.data).dmem ∧
      rspOf (mview K0 C Sd o.data) = C.F - 8#64 ∧ reg (mview K0 C Sd o.data) .rdi = C.p ∧
      Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Kraken.label! ".LRowSetAppend_203" ∧
        ∃ s, MOut K0 C.p C.F s ∧ XRelW C.p C.F s.data.dmem s'.data ∧
          ProverAsm.Runtime.Woken C.T C.wp σ.thr (mview K0 C Sd o.data).dmem s.data.dmem ∧
          (∃ j, Waited C.p j s.data.dmem) ∧
          ∃ σ'' l', DrainEnd Sd C.T (appendJob .drow (slot C.F 96) (Tbl.vt .mul) (tLayout .mul C hv dp cp).n) 0
            (appendEff .drow cp (C.bytes .mul) (tLayout .mul C hv dp cp).pos (tLayout .mul C hv dp cp).len
              (tLayout .mul C hv dp cp).n)
            (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off l (mview K0 C Sd o.data)
            { mview K0 C Sd o.data with dmem := s.data.dmem } σ'' l') o := by
  obtain ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev⟩ :=
    AtMOpen.dispatch (Sw := Sw) hd h hcode hpT h56 hbud ho hrf
  exact ⟨σT, d0, m0, σL, hv, l, st, σ, hc, cp, dp, dJ, hE, hs, r, hKv, hst, hW, hrsp, hrdi, hev.bind fun s ⟨_, _, hWt, hE', hwk, hout, hvs⟩ ↦
    (mrel_sel hcode hout hvs).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, s, hout, h2, hwk, hWt, hE'⟩⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtMOpen.release
