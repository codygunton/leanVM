module

public import ProverAsm.Runtime.X64.FinishGrowKg
public import ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
import ProverAsm.Heavy

/-!
# The bus layout's copies of `RawVec<T>::grow_one`, and `keccak_gkr`'s `finish_grow`

- `RawVec<leaf::Block>::grow_one` (`lean_vm_core`), which `layout_of` calls: 40-byte elements;
- `RawVec<Vec<layout::Form>>::grow_one` (`verifier`), which the layout's tables call: 24-byte
  elements, through the verifier's `finish_grow` (`FinishGrow.fg_spec_verifier`).

Both elements are aligned to `8`. Each copy meets `GrowOneSpecFor` by `GrowOne.grow_one_fg`, from
its two walks, as `GrowOneCopies.lean`'s.

`fgSpecK_of_kg`: `keccak_gkr`'s `finish_grow` as `FinishGrowKg.lean` proves it (`FgSpecKg`) is the
contract `GrowOneCopies.f192x4_spec` assumes (`FgSpecK`).
-/

namespace ProverAsm.Runtime.X64.GrowOneRest

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Runtime.X64.FinishGrowKg (FgSpecKg)
open ProverAsm.Runtime.X64.GrowOneCopies (FgSpecK kgkrFgSym)
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

@[expose] public section

/-- `RawVec<leaf::Block>` (`lean_vm_core`)'s `grow_one`. -/
def blockGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf5BlockE8grow_oneBQ_"

/-- `RawVec<Vec<layout::Form>>` (`verifier`)'s `grow_one`. -/
def formsGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtCs2L9M1WNSt1a_8verifier6layout4FormEE8grow_oneB16_"

end

sym_walk blockWE := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk blockWP := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<leaf::Block>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the
contract of the `finish_grow` it calls with 48 bytes less of stack. -/
theorem block_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 40) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor blockGrowOneSym 40 8 rt S :=
  grow_one_fg hp rfl (blockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 40) 16]))
    (blockWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk formsWE := run ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code
    (jumpTable ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk formsWP := run ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code
    (jumpTable ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<Vec<layout::Form>>` (`verifier`)'s `grow_one` meets `GrowOneSpecFor`**, given the
contract of the verifier's `finish_grow` with 48 bytes less of stack. -/
theorem forms_spec [Host] {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec verifierFgSym rt Sf 24) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor formsGrowOneSym 24 8 rt S :=
  grow_one_fg hp rfl (formsWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 24) 16]))
    (formsWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

/-- **`FgSpecK` from `FgSpecKg`**: the two contracts of `keccak_gkr`'s `finish_grow` differ only in
the order of the precondition's conjuncts. -/
theorem fgSpecK_of_kg [Host] {rt : Runtime} {S size : Nat} (h : FgSpecKg rt S size) :
    FgSpecK kgkrFgSym rt S size := by
  intro σ m hpre
  obtain ⟨hdf, hrt, h8, hnb, hlive, hmap, hnw, hap, hown, hold, hgot⟩ := hpre
  exact h σ m ⟨hdf, hrt, hnb, hlive, hmap, hnw, hap, hown, hold, hgot, h8⟩

#guard_axioms block_spec
#guard_axioms forms_spec
#guard_axioms fgSpecK_of_kg

end

end ProverAsm.Runtime.X64.GrowOneRest
