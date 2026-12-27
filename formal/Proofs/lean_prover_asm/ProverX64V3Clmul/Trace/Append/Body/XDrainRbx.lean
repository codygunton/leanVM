module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainK1
public import ProverX64V3Clmul.Trace.Append.Body.XDrainK2
public import ProverX64V3Clmul.Trace.Append.Body.XDrainA7

/-!
# RBX at `drain`'s entry is `IN_TASK`'s address (x86-64)

The call loads the frame's word at `F + 8` (`movq 8(%rsp), %rbx`), which holds `IN_TASK`'s address `C.it` from the head on
(`XHead.frame`, `TFrame.wtls`); the lock, the guard, the window and the wake loop do not write it. The window's check names
the same value at the call (own slot 8, `xopenCtx_sl8`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **RBX at `drain`'s entry is `IN_TASK`'s address.** -/
theorem AtXDrainEntry.rbx {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXDrainEntry K0 rt S Sw C m st) : reg st.data .rbx = C.it := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, mW, md0, -, -, -, hT, r, x, w, -, -, -, -, -, -, -, hbx⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have hArr := XDrainEntry.arr h hT r x
  have hw : WordAt md0.dmem (slot C.F 8) 8 C.it.toNat := r.frame.wtls.of_agree fun i hi ↦ by
    have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
    have hl : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (by omega) hq
    obtain ⟨h24, hst⟩ := xslot8_apart hF.lo hF.hi hP.sw hq
    refine (w.woken.2 _ fun hx ↦ ?_).trans (x.same _ fun hx ↦ ?_)
    · rcases hx with hx | hx
      · exact poolLow _ (XDrainEntry.parkPool h hT hArr hx).1 hl
      · exact hst hx
    · rcases hx with hx | hx | hx
      · exact poolLow _ ⟨hT, .inl (xlockIn hx)⟩ hl
      · exact h24 hx
      · exact poolLow _ ⟨hT, .inl hx.pool.1⟩ hl
  rw [hbx, hw.2, ofNat_toNat']

end

end

#guard_axioms AtXDrainEntry.rbx

end ProverX64V3Clmul.Trace.Append.Body
