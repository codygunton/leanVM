module

public import ProverAsm.Bus.X64.Balance.Decompose.WalkClaimsState
public meta import ProverAsm.Bus.X64.Balance.Decompose.WalkClaimsState
public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges
import ProverAsm.Heavy

/-!
# `decompose_prove`'s blocks loop: the walks of the framework blocks

The walks from the cuts of a framework block's coordinates, the claims' and jobs' scans (`Decompose.Block`), one per side.

The coordinates loop's leaves write nothing: `cK s` steps to the loop's step (`cKs s`, a tag not `1` or `2`) or to
`cKv s` (its column read), `cKs s` to the blocks loop's head (the coordinates' end) or to the next coordinate. The
claims' scans compare a claim's column, then its point with `ζ`'s coordinate by coordinate, limb by limb.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cK0 := run code jumpTargets cutsB (cK 0).i (cK 0).S

sym_walk w_cK1 := run code jumpTargets cutsB (cK 1).i (cK 1).S

sym_walk w_cK2 := run code jumpTargets cutsB (cK 2).i (cK 2).S

sym_walk w_cKs0 := run code jumpTargets cutsB (cKs 0).i (cKs 0).S

sym_walk w_cKs1 := run code jumpTargets cutsB (cKs 1).i (cKs 1).S

sym_walk w_cKs2 := run code jumpTargets cutsB (cKs 2).i (cKs 2).S

theorem w_cK0_ok : cKChk 0 w_cK0.S0 = true := by heavy_decide

theorem w_cK1_ok : cKChk 1 w_cK1.S0 = true := by heavy_decide

theorem w_cK2_ok : cKChk 2 w_cK2.S0 = true := by heavy_decide

theorem w_cKs0_ok : cKsChk 0 w_cKs0.S0 = true := by heavy_decide

theorem w_cKs1_ok : cKsChk 1 w_cKs1.S0 = true := by heavy_decide

theorem w_cKs2_ok : cKsChk 2 w_cKs2.S0 = true := by heavy_decide

sym_walk w_cKv0 := run code jumpTargets cutsB (cKv 0).i (cKv 0).S

sym_walk w_cKv1 := run code jumpTargets cutsB (cKv 1).i (cKv 1).S

sym_walk w_cKv2 := run code jumpTargets cutsB (cKv 2).i (cKv 2).S

theorem w_cKv0_ok : cKvChk 0 w_cKv0.S0 w_cKv0.S1 w_cKv0.S2 = true := by heavy_decide

theorem w_cKv1_ok : cKvChk 1 w_cKv1.S0 w_cKv1.S1 w_cKv1.S2 = true := by heavy_decide

theorem w_cKv2_ok : cKvChk 2 w_cKv2.S0 w_cKv2.S1 w_cKv2.S2 = true := by heavy_decide

sym_walk w_cQ00 := run code jumpTargets cutsB (cQ0 0).i (cQ0 0).S

sym_walk w_cQ01 := run code jumpTargets cutsB (cQ0 1).i (cQ0 1).S

sym_walk w_cQ02 := run code jumpTargets cutsB (cQ0 2).i (cQ0 2).S

sym_walk w_cQ0h0 := run code jumpTargets cutsB (cQ0h 0).i (cQ0h 0).S

sym_walk w_cQ0h1 := run code jumpTargets cutsB (cQ0h 1).i (cQ0h 1).S

sym_walk w_cQ0h2 := run code jumpTargets cutsB (cQ0h 2).i (cQ0h 2).S

sym_walk w_cQ0 := run code jumpTargets cutsB (cQ 0).i (cQ 0).S

sym_walk w_cQ1 := run code jumpTargets cutsB (cQ 1).i (cQ 1).S

sym_walk w_cQ2 := run code jumpTargets cutsB (cQ 2).i (cQ 2).S

sym_walk w_cQh0 := run code jumpTargets cutsB (cQh 0).i (cQh 0).S

sym_walk w_cQh1 := run code jumpTargets cutsB (cQh 1).i (cQh 1).S

sym_walk w_cQh2 := run code jumpTargets cutsB (cQh 2).i (cQh 2).S

sym_walk w_cPt0 := run code jumpTargets cutsB (cPt 0).i (cPt 0).S

sym_walk w_cPt1 := run code jumpTargets cutsB (cPt 1).i (cPt 1).S

sym_walk w_cPt2 := run code jumpTargets cutsB (cPt 2).i (cPt 2).S

sym_walk w_cJ0 := run code jumpTargets cutsB (cJ 0).i (cJ 0).S

sym_walk w_cJ1 := run code jumpTargets cutsB (cJ 1).i (cJ 1).S

sym_walk w_cJ2 := run code jumpTargets cutsB (cJ 2).i (cJ 2).S

sym_walk w_cN0 := run code jumpTargets cutsB (cN 0).i (cN 0).S

sym_walk w_cN1 := run code jumpTargets cutsB (cN 1).i (cN 1).S

sym_walk w_cN2 := run code jumpTargets cutsB (cN 2).i (cN 2).S

sym_walk w_cKc0 := run code jumpTargets cutsB (cKc 0).i (cKc 0).S

sym_walk w_cKc1 := run code jumpTargets cutsB (cKc 1).i (cKc 1).S

sym_walk w_cKc2 := run code jumpTargets cutsB (cKc 2).i (cKc 2).S

theorem w_cN0_ok : cNChk 0 w_cN0.S0 = true := by heavy_decide

theorem w_cN1_ok : cNChk 1 w_cN1.S0 = true := by heavy_decide

theorem w_cN2_ok : cNChk 2 w_cN2.S0 = true := by heavy_decide

theorem w_cQ00_ok : cQ0Chk 0 w_cQ00.S0 w_cQ00.S1 = true := by heavy_decide

theorem w_cQ0h0_ok : cQ0hChk 0 w_cQ0h0.S0 w_cQ0h0.S1 = true := by heavy_decide

theorem w_cJ0_ok : cJChk 0 w_cJ0.S0 w_cJ0.S1 = true := by heavy_decide

theorem w_cQ01_ok : cQ0Chk 1 w_cQ01.S0 w_cQ01.S1 = true := by heavy_decide

theorem w_cQ0h1_ok : cQ0hChk 1 w_cQ0h1.S0 w_cQ0h1.S1 = true := by heavy_decide

theorem w_cJ1_ok : cJChk 1 w_cJ1.S0 w_cJ1.S1 = true := by heavy_decide

theorem w_cQ02_ok : cQ0Chk 2 w_cQ02.S0 w_cQ02.S1 = true := by heavy_decide

theorem w_cQ0h2_ok : cQ0hChk 2 w_cQ0h2.S0 w_cQ0h2.S1 = true := by heavy_decide

theorem w_cJ2_ok : cJChk 2 w_cJ2.S0 w_cJ2.S1 = true := by heavy_decide

theorem w_cQ0_ok : cQChk 0 w_cQ0.S0 w_cQ0.S1 w_cQ0.S2 = true := by heavy_decide

theorem w_cQ1_ok : cQChk 1 w_cQ1.S0 w_cQ1.S1 w_cQ1.S2 = true := by heavy_decide

theorem w_cQ2_ok : cQChk 2 w_cQ2.S0 w_cQ2.S1 w_cQ2.S2 = true := by heavy_decide

theorem w_cQh0_ok : cQhChk 0 w_cQh0.S0 w_cQh0.S1 = true := by heavy_decide

theorem w_cQh1_ok : cQhChk 1 w_cQh1.S0 w_cQh1.S1 = true := by heavy_decide

theorem w_cQh2_ok : cQhChk 2 w_cQh2.S0 w_cQh2.S1 = true := by heavy_decide

theorem w_cPt0_ok : cPtChk 0 w_cPt0.S0 w_cPt0.S1 w_cPt0.S2 w_cPt0.S3 = true := by heavy_decide

theorem w_cPt1_ok : cPtChk 1 w_cPt1.S0 w_cPt1.S1 w_cPt1.S2 w_cPt1.S3 = true := by heavy_decide

theorem w_cPt2_ok : cPtChk 2 w_cPt2.S0 w_cPt2.S1 w_cPt2.S2 w_cPt2.S3 = true := by heavy_decide

end

end ProverAsm.Bus.X64.Balance
