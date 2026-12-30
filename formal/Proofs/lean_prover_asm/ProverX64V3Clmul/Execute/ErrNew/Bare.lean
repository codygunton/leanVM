module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.ErrNew.OfCode
import ProverX64V3Clmul.Execute.FormatRun
import ProverAsm.Heavy

/-!
# `ExecError::new` on a program without functions and lines (x86-64)

`execErrorNew_bare`: it stops only at a failed allocation, because its text has no name of the input. `execErrorNew_short`: the same for a program without a long name.
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.WalkMem (ExecErrorNewBareSpec ExecErrorNewSpecOf NoLongName)

public section

variable [Host] {rt : Runtime} {S0 S k : Nat}

/-- **`ExecError::new` stops at a capacity overflow only for a long name**, with 576 bytes of stack more than the C library's functions take. -/
theorem execErrorNew_short (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k) (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced)
    (hc : LibSpecs rt S0) (hS : S0 + 576 ≤ S) : ExecErrorNewSpecOf NoLongName rt S := fun σ m hm ↦ by
  by_cases hb : NoLongName m.dmem (reg m .rsi)
  swap
  · exact (execErrorNew_of_code he hf hc hS σ m hm).mono fun _ h ↦ h.imp_right fun h ↦ .inr ⟨hb, h⟩
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 144 := ⟨S - 144, by omega⟩
  have hE := (hc.up (Nat.le_add_right S0 32)).seqOk.stopAt (Stp := AllocAbort) fun _ h h' ↦ ⟨h, h'⟩
  exact (execErrorNew_E he hE (show S0 + 32 ≤ S' by omega) (fun σ ↦ FormatRun.siteFormat_E hf hE (show S0 + 32 + 400 ≤ S' by omega) (by omega) σ) σ m
    ⟨hm, ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h,
      .inr hb⟩⟩).mono fun _ h ↦ h.imp_right .inl

/-- **`ExecError::new` meets it**, with 576 bytes of stack more than the C library's functions take. -/
theorem execErrorNew_bare (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k) (hf : ProverAsm.Runtime.X64.Fmt.FmtPlaced)
    (hc : LibSpecs rt S0) (hS : S0 + 576 ≤ S) : ExecErrorNewBareSpec rt S :=
  fun σ m hm ↦ (execErrorNew_short he hf hc hS σ m hm).mono fun _ h ↦ h.imp_right (·.imp fun h hb ↦ h hb.noLongName)

end

end ProverX64V3Clmul.Execute.ErrNew

#guard_axioms ProverX64V3Clmul.Execute.ErrNew.execErrorNew_short
#guard_axioms ProverX64V3Clmul.Execute.ErrNew.execErrorNew_bare
