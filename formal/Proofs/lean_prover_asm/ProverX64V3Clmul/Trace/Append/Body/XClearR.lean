module

public import ProverX64V3Clmul.Trace.Append.Body.XClear
public import ProverX64V3Clmul.Trace.Append.Body.XFixR

/-!
# The end of the `XOR` table's dispatch on the inline path, with R14 (x86-64)

`append_xclearR` is `append_xclear` with R14 at the end: the parts' array `pp`, which `.LBB507_95` (or `.LBB507_187`) loads from
the frame's word at `F + 88` (`TFrame.wpp`, as at the head's end: the inline rows and the spill slot are not the frame's).
`AtXClearedR` is `AtXCleared` and R14 `pp`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- **`AtXCleared`, and R14 the parts' array.** -/
def AtXClearedR (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  AtXCleared K0 rt S C m st ∧ reg st.data .r14 = (C.Q .xor).pp

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}
  {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **From `.LBB507_95`**, as `xclear_of`, with R14 the parts' array at the end. -/
theorem xclearR_of (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {m0 : MachineData}
    (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 m0)
    (hfew : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) {st : MachineState}
    (hpc : st.pc = Kraken.label! ".LRowSetAppend_95") (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hk : Kept m0.dmem st.data.dmem)
    (hm : MemAt (xSpillM C.F m0) 16 (doneTo .drow (xLayout C hv dp cp) 0 ((C.Q .xor).idx (C.Q .xor).P 0) 0 m0.dmem)
      st.data.dmem) :
    Eventually (step1 Host.exe) (AtXClearedR K0 rt S C m) st := by
  have hF := h.frameFit
  have hp := xEndSeg_placed hcode
  have hpp : WordAt st.data.dmem (slot C.F 88) 8 (C.Q .xor).pp.toNat :=
    (r.frame.wpp (by decide)).of_agree fun i hi ↦ by
      have hlow := slot_range_low hF (o := 88) (n := 8) (by omega) (inRange_off0 hi (by decide))
      rw [hm _ fun hsc ↦ ?_]
      · exact doneTo_out (r.ctx h).hc (fun i' _ hi' hr ↦ (r.rs.lowOk _ hlow).2.2 (r.rowLive hi' hr)) 0 _ 0 m0.dmem
      · have hs := xSpillM_scratch.mp hsc
        have hh := hF.hi
        have e1 := hF.slot_toNat (o := 32) (by omega)
        have e2 := hF.slot_toNat (o := 88) (by omega)
        rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hs
        omega
  exact (xr_run hp (x187Seg_placed hcode) (r.clAfter h hk hm) hpp (hpc.trans (hp.label rfl)) hrsp hdf).mono
    fun st' h' ↦ ⟨⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, st.data.dmem, hfew, r, hk, hm, h'.1⟩, h'.2⟩

/-- **`append_xclear` with R14**: from `AtXEnd` or `AtXNone` to `AtXClearedR`. -/
theorem append_xclearR (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtXEnd rt S C m st ∨ AtXNone rt S C m st) : Eventually (step1 Host.exe) (AtXClearedR K0 rt S C m) st := by
  rcases hs with ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, hfew, -, r, hpc, hrsp, hdf, hk, hm⟩ |
    ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hn0, r⟩
  · exact xclearR_of hcode h r hfew hpc hrsp hdf hk hm
  · refine xclearR_of hcode h r (.inl (by omega)) hpc r.frame.rsp r.frame.df (fun _ h ↦ h) fun q _ ↦ ?_
    rw [hn0]
    simp [doneTo]

end

end

#guard_axioms append_xclearR

end ProverX64V3Clmul.Trace.Append.Body
