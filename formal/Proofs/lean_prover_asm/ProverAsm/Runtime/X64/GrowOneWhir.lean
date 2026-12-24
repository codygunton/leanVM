module

public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne3
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne3
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingGrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier

/-!
# The WHIR opening's copies of `RawVec<T>::grow_one`

The copies that `pcs::open`, `recursive_prover_with_prepared_basis` and
`open_batch_mixed_whir_stacked` call, each meeting `GrowOneSpecFor` by `GrowOne.grow_one_fg` from
its two walks and the contract of the `finish_grow` it calls (the theorem's hypothesis):

- `RawVec<Range<usize>>` (`pcs`): 16 bytes aligned to 8, `pcs`'s `finish_grow`
  (`GrowOneCopies.pcsFgSym`, not ingested);
- `RawVec<stack_open::basis::Ring>` (`pcs`): 120 bytes aligned to 8, the same;
- `RawVec<usize>` (`verifier`): 8 bytes aligned to 8, the verifier's `finish_grow`
  (`FinishGrow.verifierFgSym`, whose contract `FinishGrow.fg_spec_verifier` proves).
-/

namespace ProverAsm.Runtime.X64.GrowOneWhir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

@[expose] public section

/-- `RawVec<Range<usize>>` (`pcs`)'s `grow_one`. -/
def rangeGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtNtCskADBYZwJmSU_4core3ops5range5RangejEE8grow_oneCs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- `RawVec<stack_open::basis::Ring>` (`pcs`)'s `grow_one`. -/
def ringGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis4RingE8grow_oneBS_"

end

sym_walk rangeWE := run ProverX64V3Clmul.Std.RawVecGrowOne3.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne3.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk rangeWP := run ProverX64V3Clmul.Std.RawVecGrowOne3.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne3.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

/-- **`RawVec<Range<usize>>` (`pcs`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of
`pcs`'s `finish_grow` with 48 bytes less of stack. -/
theorem range_spec [Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne3.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec pcsFgSym rt Sf 16) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor rangeGrowOneSym 16 8 rt S :=
  grow_one_fg hp rfl (rangeWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 16) 16]))
    (rangeWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide) (.inl rfl)

sym_walk ringWE := run ProverX64V3Clmul.Whir.BasisRingGrowOne.code
    (jumpTable ProverX64V3Clmul.Whir.BasisRingGrowOne.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk ringWP := run ProverX64V3Clmul.Whir.BasisRingGrowOne.code
    (jumpTable ProverX64V3Clmul.Whir.BasisRingGrowOne.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

/-- **`RawVec<stack_open::basis::Ring>` (`pcs`)'s `grow_one` meets `GrowOneSpecFor`**, given the
contract of `pcs`'s `finish_grow` with 48 bytes less of stack. -/
theorem ring_spec [Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Whir.BasisRingGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec pcsFgSym rt Sf 120) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor ringGrowOneSym 120 8 rt S :=
  grow_one_fg hp rfl (ringWE.trans (rfl : _ = some [callLeaf pcsFgSym 8 (some 120) 16]))
    (ringWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide) (.inl rfl)

/-- `RawVec<usize>` (`verifier`)'s `grow_one`. -/
@[expose] def usizeGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

sym_walk usizeWE := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk usizeWP := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

/-- **`RawVec<usize>` (`verifier`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of the
verifier's `finish_grow` with 48 bytes less of stack. -/
theorem usize_spec [Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec verifierFgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor usizeGrowOneSym 8 8 rt S :=
  grow_one_fg hp rfl (usizeWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 8) 16]))
    (usizeWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide) (.inl rfl)

end

#guard_axioms range_spec
#guard_axioms ring_spec
#guard_axioms usize_spec

end ProverAsm.Runtime.X64.GrowOneWhir
