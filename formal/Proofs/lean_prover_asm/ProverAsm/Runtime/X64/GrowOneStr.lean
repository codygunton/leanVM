module

public import ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
import ProverAsm.Heavy

/-!
# `leanvm_prover_pin`'s `RawVec<&str>::grow_one`

Elements of `16` bytes (a pointer and a length) aligned to `8`. The copy meets `GrowOneSpecFor` by
`GrowOne.grow_one_fg`, from its two walks (`strWE`, the call of `leanvm_prover_pin`'s `finish_grow`
with the alignment `8` in R8 and the size `16` in R9; `strWP`, after the call) and that
`finish_grow`'s contract (`GrowOneCopies.fg_spec_pin`).
-/

namespace ProverAsm.Runtime.X64.GrowOneStr

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Runtime.X64.GrowOneCopies (pinFgSym)
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

/-- `RawVec<&str>` (`leanvm_prover_pin`)'s `grow_one`. -/
@[expose] def strGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecReE8grow_oneCs4d0hOShpCcT_17leanvm_prover_pin"

sym_walk strWE := run ProverX64V3Clmul.Isa.RawVecGrowOne.code
    (jumpTable ProverX64V3Clmul.Isa.RawVecGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk strWP := run ProverX64V3Clmul.Isa.RawVecGrowOne.code
    (jumpTable ProverX64V3Clmul.Isa.RawVecGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<&str>` (`leanvm_prover_pin`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract
of the `finish_grow` it calls with 48 bytes less of stack. -/
theorem str_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec pinFgSym rt Sf 16) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor strGrowOneSym 16 8 rt S :=
  grow_one_fg hp rfl (strWE.trans (rfl : _ = some [callLeaf pinFgSym 8 (some 16) 16]))
    (strWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

#guard_axioms str_spec

end

end ProverAsm.Runtime.X64.GrowOneStr
