module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
import ProverAsm.Heavy

/-!
# `verifier`'s `RawVec<usize>::grow_one`

The copy that `execute_once`, `table_sumcheck::prove` and the opening call: elements of `8` bytes aligned to `8`. It
meets `GrowOneSpecFor` by `GrowOne.grow_one_fg`, from its two walks (`usizeWE`, the call of the
verifier's `finish_grow` with the alignment `8` in R8 and the size `8` in R9; `usizeWP`, after the
call) and that `finish_grow`'s contract (`FinishGrow.fg_spec_verifier`).
-/

namespace ProverAsm.Runtime.X64.GrowOneUsize

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

/-- `RawVec<usize>` (`verifier`)'s `grow_one`. -/
@[expose] def usizeGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

sym_walk usizeWE := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk usizeWP := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<usize>` (`verifier`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the
verifier's `finish_grow` with 48 bytes less of stack. -/
theorem usize_spec [Host] {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec verifierFgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor usizeGrowOneSym 8 8 rt S :=
  grow_one_fg hp rfl (usizeWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 8) 16]))
    (usizeWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

#guard_axioms usize_spec

end

end ProverAsm.Runtime.X64.GrowOneUsize
