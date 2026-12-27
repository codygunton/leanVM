module

public import ProverX64V3Clmul.Trace.Append.Body.XCert

/-!
# The site's own slots at the `XOR` table's opening (x86-64)

`Open.Ctx.In .own q`: `q` is in one of the 8-byte slots `F + o` for an offset `o` of the certificate's `rd ++ wr` (`Cert.own`).

- `AtXOpen.frameMapped`: at the opening store (`AtXOpen`), a byte of the frame from `F` to `F + 168` is mapped. It is `low` (the
  frame and the stack below it), which the resize's state keeps mapped at the lock (`XHead.rs`, `RsRt.lowOk`), and the lock, the
  guard and the window keep data memory mapped (`XOpenSt.kept`). Mapping only: the value may have changed.
- `AtXOpen.ownMap`: `Open.Mem.map` at the zone `.own`, for a site `K` with `K.F = C.F` (`xopenCtx C Sd cert C.σ.thr o.data` has
  it by `rfl` in `XCert`, which does not expose `xopenCtx`), under the certificate's bound `∀ o ∈ K.C.own, o + 8 ≤ 168` (`Cert.own`
  is `rd ++ wr`; no concrete certificate of the `XOR` site exists yet; its writer discharges the bound by `decide`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A byte of the frame from `F` to `F + 168` is mapped at the opening.** -/
theorem AtXOpen.frameMapped {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {off n : Nat} (hon : off + n ≤ 168) {q : BitVec 64} (hq : InRange (slot C.F off) n q) : (o.data.dmem.get? q).isSome := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, -, -, -, r, x⟩ := ho
  exact x.kept q (r.rs.lowOk q (slot_range_low h.toAppendCallPre.frameFit hon hq)).1

/-- **`Open.Mem.map` at the zone `.own`** at the opening, for a site `K` with the call's frame (`K.F = C.F`) under its certificate's
bound on its slots (`∀ o ∈ K.C.own, o + 8 ≤ 168`). -/
theorem AtXOpen.ownMap {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {K : Open.Ctx} (hKF : K.F = C.F) (hb : ∀ off ∈ K.C.own, off + 8 ≤ 168) :
    ∀ q, K.In .own q → (o.data.dmem.get? q).isSome := by
  rintro q ⟨off, hoff, hq⟩
  rw [hKF] at hq
  exact ho.frameMapped h (hb off hoff) hq

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.frameMapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXOpen.ownMap
