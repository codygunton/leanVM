module

public import ProverX64V3Clmul.Trace.Append.Body.XWait
public import ProverX64V3Clmul.Trace.Append.Body.XCall
public import ProverAsm.Heavy

/-!
# Two inputs of the `XOR` table's dispatch: the claims' stops and the wait's slots (x86-64)

- `stopsOk_false`: the `XOR` claims (`trampoline_in`'s `ClaimRunIn … (fun _ ↦ False)`) have no stop, so `StopsOk` holds. This is
  about the claims only; the release's exits after the wait are not touched.
- `xwait_slots`: the site's slots that the wait reads, `F + 8` and `F + 24` (offsets `[8, 24]` from RSP after `drain`'s call, RSP
  `F - 8` at the call), are in the call's stack (`S + 224` bytes below the entry's RSP `F + 216`, and the return address) and off
  `drain`'s (`Sd + drainFrame` bytes below `F - 8`, and its return address at `F - 8`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **No stop**: `StopsOk` of the claims that never stop. -/
theorem stopsOk_false [Kraken.Labels] : StopsOk (fun _ ↦ False) :=
  ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩

/-- **The wait's slots `F + 8` and `F + 24`** (`Quiet.Ctx` with offsets `[8, 24]` at the view `md` of `drain`'s call, RSP
`F - 8`): in the call's stack, off `drain`'s. -/
theorem xwait_slots [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}
    (h : AppendCallPre rt S Sw Sd C m) {p : BitVec 64} {md : MachineData} (hrsp : rspOf md = C.F - 8#64) {q : BitVec 64}
    (hq : (⟨p, md, .r13, [8, 24]⟩ : Quiet.Ctx).Slot q) :
    scratchRet m (S + 224) q ∧ ¬ scratchRet md (Sd + drainFrame) q := by
  obtain ⟨o, ho, hin⟩ := hq
  have hlo := h.frameLo
  have hhi := h.frameHi
  have hsd := h.sd
  have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := h.rsp
  have e : drainFrame = 128 := rfl
  rw [e] at hsd ⊢
  have hsp : (⟨p, md, .r13, [8, 24]⟩ : Quiet.Ctx).sp = C.F - 8#64 + 8#64 := by
    show rspOf md + 8#64 = _
    rw [hrsp]
  rw [hsp] at hin
  unfold scratchRet
  rw [e2, hrsp]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> unfold InRange at * <;> constructor <;> bv_omega

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.stopsOk_false
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xwait_slots
