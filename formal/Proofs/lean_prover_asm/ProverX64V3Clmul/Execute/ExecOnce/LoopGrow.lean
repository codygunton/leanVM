module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopKit
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the loop's two `grow_one` copies stop only at a failed allocation

`GrowOneSpecForAlloc` from the two walks of a copy, by `Runtime.grow_one_abort`:

- `streams_grow`: `streams`' copy, elements of 40 bytes;
- `pops_grow`: `pops`' copy, elements of 8 bytes.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.RawVec ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne

set_option Elab.async false

public section

sym_walk blockWE := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (ProverAsm.Runtime.X64.GrowOne.entry 16).i (ProverAsm.Runtime.X64.GrowOne.entry 16).S

sym_walk blockWP := run ProverX64V3Clmul.Bus.LeafBlockGrowOne.code
    (jumpTable ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) [] (ProverAsm.Runtime.X64.GrowOne.post 16).i (ProverAsm.Runtime.X64.GrowOne.post 16).S

sym_walk usizeWE := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (ProverAsm.Runtime.X64.GrowOne.entry 16).i (ProverAsm.Runtime.X64.GrowOne.entry 16).S

sym_walk usizeWP := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
    (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (ProverAsm.Runtime.X64.GrowOne.post 16).i (ProverAsm.Runtime.X64.GrowOne.post 16).S

/-- **A copy that passes the alignment 8 in R8 and the size in R9 meets `GrowOneSpecForAlloc`**, for elements whose smallest capacity is 4. -/
theorem grow_one_alloc [Host] {code : List Directive} {jt : List (Nat × Nat)} {n k : Nat} {fgL sym : Label}
    {rt : Runtime} {S Sf size : Nat} (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (ProverAsm.Runtime.X64.GrowOne.entry n).i
      (ProverAsm.Runtime.X64.GrowOne.entry n).S = some [callLeaf fgL 8 (some size) n])
    (hP : run code jt [] (ProverAsm.Runtime.X64.GrowOne.post n).i
      (ProverAsm.Runtime.X64.GrowOne.post n).S = some (postLeaves n))
    (hfg : FgSpec fgL rt Sf size) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64) (hmin : minCap size = 4) :
    GrowOneSpecForAlloc sym size 8 rt S := fun σ h m ⟨hpre, hfit⟩ ↦
  ProverX64V3Clmul.Runtime.grow_one_abort hp hsym hE hP hfg hS hsz hsz64 (Nat.dvd_refl 8) (by decide) σ h m
    ⟨hpre, by rw [hmin, Nat.mul_comm] at hfit; exact hfit⟩

/-- **`streams`' `grow_one`**, from its `finish_grow`'s contract. -/
theorem streams_grow [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec fgSym rt Sf 40) (hS : Sf + 48 ≤ S) :
    GrowOneSpecForAlloc blockGrowOneSym 40 8 rt S :=
  grow_one_alloc hp rfl (blockWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 40) 16]))
    (blockWP.trans rfl) hfg hS (by decide) (by decide) rfl

/-- **`pops`' `grow_one`**, from the contract of the verifier's `finish_grow`. -/
theorem pops_grow [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpec verifierFgSym rt Sf 8) (hS : Sf + 48 ≤ S) :
    GrowOneSpecForAlloc usizeGrowOneSym 8 8 rt S :=
  grow_one_alloc hp rfl (usizeWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 8) 16]))
    (usizeWP.trans rfl) hfg hS (by decide) (by decide) rfl

#guard_axioms streams_grow
#guard_axioms pops_grow

end

end ProverX64V3Clmul.Execute.ExecOnce
