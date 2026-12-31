module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.Field.Inv.Contract
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius

/-!
# C1.03

`Deployment.C1.Target.inv_spec`: `F64::inv`, placed anywhere with `frobenius` placed anywhere, meets `InvPost` from any state of `InvPre`. The row checks `InvPre` at the first arrival at the entry of `F64::inv`.

The variables:

- `k kf : ℕ`: where the two functions are placed (the host's); the row prints `k`.

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.Field.Inv ProverX64V3Clmul.Field.Frobenius

@[expose] public section

/-- `FrobeniusAt` at the stop: the three tables, 256 words each. -/
def frobeniusAtB [Kraken.Labels] (s : Stop) : Bool :=
  allBelow (fun j ↦ allBelow (fun i ↦
    wordAtG s (addrOf frobLabel + BitVec.ofNat 64 (2048 * j) + BitVec.ofNat 64 (8 * i)) (frobeniusTable (sqCount j) i)) 256) 3

end

public section

theorem frobeniusAt_of [Kraken.Labels] {s : Stop} (h : frobeniusAtB s = true) : FrobeniusAt s.data.dmem (addrOf frobLabel) := by
  intro j hj i hi
  have := wordAtG_of (allBelow_iff.mp (allBelow_iff.mp h j hj) i hi)
  simpa [tableVec] using this

end

namespace Rows

@[expose] public section

/-- The symbol of `F64::inv`. -/
def invSym : String := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

def rowC1_03 : Row :=
  let e := invSym
  let regs := fun (s : Stop) ↦ s!"rsp {s.reg .rsp}"
  { id := "C1.03"
    thm := "Deployment.C1.Target.inv_spec"
    work := ["C1.03"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedPremise "Placed" ProverX64V3Clmul.Field.F64Inv.code,
      placedPremise "Placed#2" ProverX64V3Clmul.Field.Gf264Frobenius.code,
      codeAt e e,
      codeAt (symOfCode ProverX64V3Clmul.Field.Gf264Frobenius.code) e,
      atStop e "pre.InvPre.StackOk" (fun s ↦ stackB s invStack) regs,
      atStop e "pre.InvPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) regs,
      atHost e "pre.InvPre.FrobeniusAt" (fun h s ↦ letI : Host := h; frobeniusAtB s) (fun _ _ ↦ "the three tables of FROBENIUS"),
      atHost e "pre.InvPre.NoWrap" (fun h _ ↦ letI : Host := h; noWrapB (addrOf frobLabel) 6144) (fun _ _ ↦ ""),
      atHost e "pre.InvPre.Apart" (fun h s ↦ letI : Host := h; apartB (s.reg .rsp - BitVec.ofNat 64 invStack) (invStack + 8) (addrOf frobLabel) 6144) (fun _ s ↦ regs s),
      atHost e "pre.InvPre.BytesAt" (fun h s ↦ letI : Host := h; bytesB s (addrOf spillLabel) spillBytes) (fun _ _ ↦ "the lookup's 16 bytes"),
      atHost e "pre.InvPre.eq_hMod#2" (fun h _ ↦ letI : Host := h; decide ((addrOf spillLabel).toNat % 16 = 0)) (fun _ _ ↦ ""),
      atHost e "pre.InvPre.NoWrap#2" (fun h _ ↦ letI : Host := h; noWrapB (addrOf spillLabel) 16) (fun _ _ ↦ ""),
      atHost e "pre.InvPre.Apart#2" (fun h s ↦ letI : Host := h; apartB (s.reg .rsp - BitVec.ofNat 64 invStack) (invStack + 8) (addrOf spillLabel) 16)
        (fun _ s ↦ regs s)] }

end

end Rows

end ProverX64V3Clmul.Runtime.RealRun
