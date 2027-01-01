module

public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldAndMsgLsb
public import ProverX64V3Clmul.Runtime.Witness.SiteEnds.Kit
import ProverAsm.Heavy

/-!
# An experiment: the checks of the dispatch sites in `Whir`

`…_ends`: the check beside the checker of the site's wait, for each site. `…_wait`: that checker, for the sites that have no proof of their dispatch yet. The number is the directive after the call of `drain`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesWhir

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.DrainStep

public section

theorem stackOpenOpenBatchMixedWhirStacked_321_ends : endChecks stopEntries ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 321 21 20 = true := by decide +kernel
theorem stackOpenOpenBatchMixedWhirStacked_321_wait : waitChecks ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 321 20 .r14 [] [] = true := by decide +kernel

theorem stackOpenOpenBatchMixedWhirStacked_663_ends : endChecks stopEntries ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 663 21 20 = true := by decide +kernel
theorem stackOpenOpenBatchMixedWhirStacked_663_wait : waitChecks ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 663 20 .rbp [24] [] = true := by decide +kernel

theorem stackOpenOpenBatchMixedWhirStacked_2398_ends : endChecks stopEntries ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 2398 20 19 = true := by decide +kernel
theorem stackOpenOpenBatchMixedWhirStacked_2398_wait : waitChecks ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 2398 19 .r14 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_315_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 315 19 18 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_315_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 315 18 .rbp [] [(.rbx, 2 ^ 63)] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_1453_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1453 19 18 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_1453_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1453 18 .r13 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_1647_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1647 19 18 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_1647_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1647 18 .r15 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_1988_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1988 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_1988_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 1988 17 .r12 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_3001_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 3001 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_3001_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 3001 17 .r12 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_5004_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 5004 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_5004_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 5004 17 .rbx [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_5986_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 5986 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_5986_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 5986 17 .r13 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_6158_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6158 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_6158_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6158 17 .rbp [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_6441_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6441 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_6441_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6441 17 .r15 [] [] = true := by decide +kernel

theorem whirRecursiveProverWithPreparedBasis_6845_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6845 18 17 = true := by decide +kernel
theorem whirRecursiveProverWithPreparedBasis_6845_wait : waitChecks ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code 6845 17 .r13 [] [] = true := by decide +kernel

theorem whirRoundMsgLsb_307_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirRoundMsgLsb.code 307 20 19 = true := by decide +kernel
theorem whirRoundMsgLsb_307_wait : waitChecks ProverX64V3Clmul.Whir.WhirRoundMsgLsb.code 307 19 .r13 [] [] = true := by decide +kernel

theorem whirFoldLsb_103_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirFoldLsb.code 103 19 18 = true := by decide +kernel
theorem whirFoldLsb_103_wait : waitChecks ProverX64V3Clmul.Whir.WhirFoldLsb.code 103 18 .r12 [] [(.r15, 2 ^ 63)] = true := by decide +kernel

theorem whirFoldAndMsgLsb_364_ends : endChecks stopEntries ProverX64V3Clmul.Whir.WhirFoldAndMsgLsb.code 364 19 18 = true := by decide +kernel
theorem whirFoldAndMsgLsb_364_wait : waitChecks ProverX64V3Clmul.Whir.WhirFoldAndMsgLsb.code 364 18 .rbp [] [(.r13, 2 ^ 63)] = true := by decide +kernel

end

end ProverX64V3Clmul.Runtime.Witness.SiteEnds.SitesWhir
