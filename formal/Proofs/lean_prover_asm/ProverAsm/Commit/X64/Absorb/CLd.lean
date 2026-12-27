module

public import ProverAsm.Commit.X64.Absorb.C8
public import ProverAsm.Commit.X64.Absorb.HeadGap
public import ProverAsm.Commit.X64.Absorb.ClaimCut
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import ProverAsm.Commit.X64.Absorb.ClaimCut
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the claim's checks, up to the load of the `Once` word

The walk from `c8` to `cLd` (`wLd`), the panics' blocks (`wLdP*`) and the checks of the edge to `cLd`. The walks do not
read the header's `OnceLock` (`headGap`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wLd := run code (jumpTable code) cutsLd c8.i c8.S
sym_walk wLdP274a := run code (jumpTable code) cutsLd 274 wLd.S0
sym_walk wLdP274b := run code (jumpTable code) cutsLd 274 wLd.S1
sym_walk wLdP286 := run code (jumpTable code) cutsLd 286 wLd.S2

/-- The walks re-run without the header's `OnceLock` have the same leaves. -/
theorem wLdGap : runGap headGap code (jumpTable code) cutsLd c8.i c8.S =
    run code (jumpTable code) cutsLd c8.i c8.S := by
  rw [wLd]; decide +kernel
theorem wLdP274aGap : runGap headGap code (jumpTable code) cutsLd 274 wLd.S0 =
    run code (jumpTable code) cutsLd 274 wLd.S0 := by
  rw [wLdP274a]; decide +kernel
theorem wLdP274bGap : runGap headGap code (jumpTable code) cutsLd 274 wLd.S1 =
    run code (jumpTable code) cutsLd 274 wLd.S1 := by
  rw [wLdP274b]; decide +kernel
theorem wLdP286Gap : runGap headGap code (jumpTable code) cutsLd 286 wLd.S2 =
    run code (jumpTable code) cutsLd 286 wLd.S2 := by
  rw [wLdP286]; decide +kernel

/-- The panics' states do not read the return address. -/
theorem wLd_noRet : stFree none wLd.S0 = true ∧ stFree none wLd.S1 = true ∧ stFree none wLd.S2 = true := by
  decide +kernel

theorem eLd_ok : edgeOkF 18 σO c8 cLd 3 wLd.S3 limF = true := by decide +kernel
theorem eLd_ww : writesWithin wLd.S3 limF = true := by decide +kernel
theorem eLd_cov : (c8.dirty ++ limF).all (covered σO [] c8 cLd) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
