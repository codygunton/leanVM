module

public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `F64::inv` under a run (x86-64)

`InvE`: `Field.Inv`'s contract under the run `E`. The function takes its stack, `FROBENIUS` and its product's lookup (`InvIn`); `HIn.invIn` gives them at a
handler's call.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

/-- `F64::inv`'s label. -/
public abbrev f64InvLabel : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

@[expose] public section

/-- **The bytes that `F64::inv` takes**: its stack, `FROBENIUS`, the product's lookup. -/
structure InvIn [Kraken.Labels] (E : RunCfg) (m : MachineData) : Prop where
  stk : E.OnStk Field.Inv.invStack m
  frob : Reads E (InRange (addrOf Field.Inv.frobLabel) 6144)
  spill : Reads E (InRange (addrOf Field.Inv.spillLabel) 16)

/-- **`F64::inv`'s contract under the run `E`.** -/
def InvE [Host] (E : RunCfg) : Prop :=
  SpecR E.tr (Kraken.label! f64InvLabel) (fun m ↦ Field.Inv.InvPre m ∧ InvIn E m) Field.Inv.InvPost

end

public section

/-- What `F64::inv` takes at a handler's call. -/
theorem HIn.invIn [Kraken.Labels] {E : RunCfg} {z : HCtx} (h : HIn E z) {m : MachineData} (hr : rspOf m = z.R - 8#64) (hst : StackOk m z.S)
    (hS : Field.Inv.invStack ≤ z.S) : InvIn E m where
  stk q hq := h.onStk hr q (by
    have h1 := hst.1
    have h2 := hst.2.1
    unfold scratchRet at hq ⊢
    have e : ∀ n ≤ z.S, (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun n hn ↦
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e _ hS]; omega), e _ hS] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e _ (Nat.le_refl _)]; omega), e _ (Nat.le_refl _)]
    omega)
  frob d q hq := h.consts d q (.inr (.inl hq))
  spill d q hq := h.consts d q (.inl ⟨_, by simp [lookupLabels], hq⟩)

end

end ProverX64V3Clmul.Execute.SegWalk
