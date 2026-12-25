module

public import ProverAsm.Runtime.X64.GrowOneCopies
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne
import ProverAsm.Heavy

/-!
# `primitives`' `RawVec<[[u8; 32]; 2]>::grow_one`

Elements of `64` bytes, a pair of hashes, aligned to `1`. The copy meets `GrowOneSpecFor` by
`GrowOne.grow_one_fg`, from its two walks (`hashPairWE`, the call of `primitives`' `finish_grow` with
the alignment `1` in R8 and the size `64` in R9; `hashPairWP`, after the call) and that
`finish_grow`'s contract (`FinishGrowPrim.fg_spec`).
-/

namespace ProverAsm.Runtime.X64.GrowOneHashPair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Runtime.X64.GrowOneCopies (primFgSym)
open ProverAsm.Statement.RawVec

set_option Elab.async false

public section

/-- `RawVec<[[u8; 32]; 2]>` (`primitives`)'s `grow_one`. -/
@[expose] def hashPairGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecAAhj20_j2_E8grow_oneCs7VU6Pm764Vb_21primitives_x86v3clmul"

sym_walk hashPairWE := run ProverX64V3Clmul.Std.RawVecGrowOne.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk hashPairWP := run ProverX64V3Clmul.Std.RawVecGrowOne.code
    (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

/-- **`RawVec<[[u8; 32]; 2]>` (`primitives`)'s `grow_one` meets `GrowOneSpecFor`**, given the
contract of the `finish_grow` it calls with 48 bytes less of stack. -/
theorem hashPair_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec primFgSym rt Sf 64) (hS : Sf + 48 ≤ S) :
    GrowOneSpecFor hashPairGrowOneSym 64 1 rt S :=
  grow_one_fg hp rfl (hashPairWE.trans (rfl : _ = some [callLeaf primFgSym 1 (some 64) 16]))
    (hashPairWP.trans rfl) hfg hS
    (by decide) (by decide) (by decide) (by decide)

#guard_axioms hashPair_spec

end

end ProverAsm.Runtime.X64.GrowOneHashPair
