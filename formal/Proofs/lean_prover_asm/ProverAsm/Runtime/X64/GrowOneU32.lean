module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
import ProverAsm.Heavy

/-!
# `lean_vm_core`'s `RawVec<u32>::grow_one` and `RawVec<(u8, u32)>::grow_one`

The copies the executor calls: `u32`'s for its lists of cell indices, `(u8, u32)`'s for a segment's
pending counts. Both elements are aligned to `4`, of `4` and `8` bytes. Each copy meets
`GrowOneSpecFor` by `GrowOne.grow_one_fg`, from its two walks (`<copy>WE`, the call of
`lean_vm_core`'s `finish_grow` with the alignment `4` in R8 and the size in R9; `<copy>WP`, after
the call) and that `finish_grow`'s contract (`FinishGrow.fg_spec`). The new capacity is at least
`4`, so the new block has at least `16` bytes and `FgSpec` serves both sizes.
-/

namespace ProverAsm.Runtime.X64.GrowOneU32

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

@[expose] public section

/-- `RawVec<u32>` (`lean_vm_core`)'s `grow_one`. -/
def u32GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `RawVec<(u8, u32)>` (`lean_vm_core`)'s `grow_one`. -/
def u8u32GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecThmEE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

end

sym_walk u32WE := run ProverX64V3Clmul.Std.RawVecGrowOne7.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne7.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk u32WP := run ProverX64V3Clmul.Std.RawVecGrowOne7.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne7.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<u32>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the contract of
the `finish_grow` it calls with 48 bytes less of stack. -/
theorem u32_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 4) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor u32GrowOneSym 4 4 rt S :=
  grow_one_fg hp rfl (u32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 4) 16]))
    (u32WP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

sym_walk u8u32WE := run ProverX64V3Clmul.Std.RawVecGrowOne4.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne4.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk u8u32WP := run ProverX64V3Clmul.Std.RawVecGrowOne4.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne4.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<(u8, u32)>` (`lean_vm_core`)'s `grow_one` meets `GrowOneSpecFor`**, given the
contract of the `finish_grow` it calls with 48 bytes less of stack. -/
theorem u8u32_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne4.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor u8u32GrowOneSym 8 4 rt S :=
  grow_one_fg hp rfl (u8u32WE.trans (rfl : _ = some [callLeaf fgSym 4 (some 8) 16]))
    (u8u32WP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

#guard_axioms u32_spec
#guard_axioms u8u32_spec

end

end ProverAsm.Runtime.X64.GrowOneU32
