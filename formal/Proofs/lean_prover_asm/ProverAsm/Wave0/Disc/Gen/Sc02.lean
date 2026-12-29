import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateClosure0
import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateQuaternaryLayerState
import Bridge.ProverX64V3Clmul.Code.Bus.GkrQuaternaryLayerStateShim
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSplitEqSplitEq
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksClosure1
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksClosure12
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksClosure13
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksShim
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksShim2
import Bridge.ProverX64V3Clmul.Code.Bus.GkrSumTasksShim3
import Bridge.ProverX64V3Clmul.Code.Bus.LeafAccumulateForm
import Bridge.ProverX64V3Clmul.Code.Bus.LeafAddTerm
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockGrowOne
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockMap
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockVec
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusFormBusForm
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusFormVec3
import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusProofBusProof
import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGuard
import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimIntoIter
import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimMap
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordInPlaceDrop
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordIntoIter
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordMap
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec2
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec22
import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordVec3
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLayout
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure0
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure02
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure03
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure05
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockGrowOne
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockNext
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockVec
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockVec2
import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockVec3
import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 31 to 73: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 31 ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0.code 693360 sz31
#scan 32 ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateQuaternaryLayerState.code 643536 sz32
#scan 33 ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateShim.code 693152 sz33
#scan 34 ProverX64V3Clmul.Bus.GkrSplitEqSplitEq.code 643664 sz34
#scan 35 ProverX64V3Clmul.Bus.GkrSumTasksClosure1.code 644096 sz35
#scan 36 ProverX64V3Clmul.Bus.GkrSumTasksClosure12.code 684896 sz36
#scan 37 ProverX64V3Clmul.Bus.GkrSumTasksClosure13.code 649168 sz37
#scan 38 ProverX64V3Clmul.Bus.GkrSumTasksShim.code 693616 sz38
#scan 39 ProverX64V3Clmul.Bus.GkrSumTasksShim2.code 691840 sz39
#scan 40 ProverX64V3Clmul.Bus.GkrSumTasksShim3.code 693584 sz40
#scan 41 ProverX64V3Clmul.Bus.LeafAccumulateForm.code 642352 sz41
#scan 42 ProverX64V3Clmul.Bus.LeafAddTerm.code 693648 sz42
#scan 43 ProverX64V3Clmul.Bus.LeafBlockFill.code 584864 sz43
#scan 44 ProverX64V3Clmul.Bus.LeafBlockGrowOne.code 69760 sz44
#scan 45 ProverX64V3Clmul.Bus.LeafBlockMap.code 748304 sz45
#scan 46 ProverX64V3Clmul.Bus.LeafBlockVec.code 743632 sz46
#scan 47 ProverX64V3Clmul.Bus.LeafBusFormBusForm.code 519424 sz47
#scan 48 ProverX64V3Clmul.Bus.LeafBusFormVec3.code 554304 sz48
#scan 49 ProverX64V3Clmul.Bus.LeafBusProofBusProof.code 518176 sz49
#scan 50 ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code 69216 sz50
#scan 51 ProverX64V3Clmul.Bus.LeafColumnClaimGuard.code 551648 sz51
#scan 52 ProverX64V3Clmul.Bus.LeafColumnClaimIntoIter.code 551728 sz52
#scan 53 ProverX64V3Clmul.Bus.LeafColumnClaimMap.code 551520 sz53
#scan 54 ProverX64V3Clmul.Bus.LeafCoordFromIter.code 744000 sz54
#scan 55 ProverX64V3Clmul.Bus.LeafCoordInPlaceDrop.code 749392 sz55
#scan 56 ProverX64V3Clmul.Bus.LeafCoordIntoIter.code 749536 sz56
#scan 57 ProverX64V3Clmul.Bus.LeafCoordMap.code 749200 sz57
#scan 58 ProverX64V3Clmul.Bus.LeafCoordVec.code 746864 sz58
#scan 59 ProverX64V3Clmul.Bus.LeafCoordVec2.code 746688 sz59
#scan 60 ProverX64V3Clmul.Bus.LeafCoordVec22.code 747536 sz60
#scan 61 ProverX64V3Clmul.Bus.LeafCoordVec3.code 743808 sz61
#scan 62 ProverX64V3Clmul.Bus.LeafLayout.code 580464 sz62
#scan 63 ProverX64V3Clmul.Bus.LeafLeafBlockClosure0.code 416496 sz63
#scan 64 ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code 415616 sz64
#scan 65 ProverX64V3Clmul.Bus.LeafLeafBlockClosure03.code 581264 sz65
#scan 66 ProverX64V3Clmul.Bus.LeafLeafBlockClosure04.code 411344 sz66
#scan 67 ProverX64V3Clmul.Bus.LeafLeafBlockClosure05.code 413024 sz67
#scan 68 ProverX64V3Clmul.Bus.LeafLeafBlockGrowOne.code 69536 sz68
#scan 69 ProverX64V3Clmul.Bus.LeafLeafBlockNext.code 581728 sz69
#scan 70 ProverX64V3Clmul.Bus.LeafLeafBlockVec.code 581504 sz70
#scan 71 ProverX64V3Clmul.Bus.LeafLeafBlockVec2.code 581392 sz71
#scan 72 ProverX64V3Clmul.Bus.LeafLeafBlockVec3.code 411088 sz72
#scan 73 ProverX64V3Clmul.Bus.LeafProveBalance.code 487040 sz73

end Wave0.Disc
