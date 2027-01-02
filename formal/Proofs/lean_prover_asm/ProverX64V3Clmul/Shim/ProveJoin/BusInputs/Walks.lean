module

public import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Cuts
import ProverAsm.Heavy

/-!
# From the commitment to the bus: the walks

Each walk of `BusInputs/Cuts.lean`, by the kernel.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Shim.ProveJoin.BusTables

public section

theorem okAl1 : walkOkJ jt [] cAl1 eAl1 = true := by decide +kernel
theorem okNul1 : walkOkJ jt [3758] cNul1 eNul1 = true := by decide +kernel
theorem okAl2 : walkOkJ jt [] cAl2 eAl2 = true := by decide +kernel
theorem okNul2 : walkOkJ jt [3771] cNul2 eNul2 = true := by decide +kernel
theorem okTabs : walkOkJ jt [] cTabs eTabs = true := by decide +kernel
theorem okIter : walkOkJ jt [3801] cIter eIter = true := by decide +kernel
theorem okHead : ∀ t < 6, walkOkJ jt [3823, 4223] (cHead t) (eHead t) = true := by decide +kernel
theorem okPush : ∀ t < 6, walkOkJ jt [3924] (cPush t) (ePush t) = true := by decide +kernel
theorem okPushG : ∀ t < 6, walkOkJ jt [3924] (cPushG t) (ePush t) = true := by decide +kernel
theorem okMid : ∀ t < 6, walkOkJ jt [3931] (cMid t) (eMid t) = true := by decide +kernel
theorem okPull : ∀ t < 6, walkOkJ jt [4033] (cPull t) (ePull t) = true := by decide +kernel
theorem okPullG : ∀ t < 6, walkOkJ jt [4033] (cPullG t) (ePull t) = true := by decide +kernel
theorem okNames : ∀ t < 6, walkOkJ jt [4064] (cNames t) (eNames t) = true := by decide +kernel
theorem okName : walkOkJ jt [4064, 4069] cName eName = true := by decide +kernel
theorem okNamed : walkOkJ jt [4064, 4069] cNamed eNamed = true := by decide +kernel
theorem okCnt : ∀ t < 6, walkOkJ jt [4080] (cCnt t) (eCnt t) = true := by decide +kernel
theorem okCount : ∀ t < 6, walkOkJ jt [4200] (cCount t) (eCount t) = true := by decide +kernel
theorem okCountG : ∀ t < 6, walkOkJ jt [4200] (cCountG t) (eCount t) = true := by decide +kernel
theorem okDrop : ∀ t < 6, walkOkJ jt [4211] (cDrop t) (eDrop t) = true := by decide +kernel
theorem okFree1 : walkOkJ jt [4211, 4093] cFree1 eFree1 = true := by decide +kernel
theorem okFreed1 : walkOkJ jt [4211, 4093] cFreed1 eFreed1 = true := by decide +kernel
theorem okCols : walkOkJ jt [4100] cCols eCols = true := by decide +kernel
theorem okPads : walkOkJ jt [4106] cPads ePads = true := by decide +kernel
theorem okFlush : walkOkJ jt [] cFlush eFlush = true := by decide +kernel
theorem okNext : ∀ t < 6, walkOkJ jt [3801, 4221] (cNext t) (eNext t) = true := by decide +kernel
theorem okRest : walkOkJ jt [] cRest eRest = true := by decide +kernel
theorem okBuf : walkOkJ jt [4234] cBuf eBuf = true := by decide +kernel
theorem okAll : walkOkJ jt [4260] cAll eAll = true := by decide +kernel
theorem okCpy1 : walkOkJ jt [4260] cCpy1 eCpy1 = true := by decide +kernel
theorem okErr : walkOkJ jt [] cErr eErr = true := by decide +kernel
theorem okCpy2 : walkOkJ jt [] cCpy2 eCpy2 = true := by decide +kernel
theorem okCpy3 : walkOkJ jt [] cCpy3 eCpy3 = true := by decide +kernel
theorem okFr1 : walkOkJ jt [4341] cFr1 eFr1 = true := by decide +kernel
theorem okFr2 : walkOkJ jt [4346] cFr2 eFr2 = true := by decide +kernel
theorem okFr3 : walkOkJ jt [4352] cFr3 eFr3 = true := by decide +kernel
theorem okOwn1 : walkOkJ jt [] cOwn1 eOwn1 = true := by decide +kernel
theorem okOwn1' : walkOkJ jt [4401] cOwn1' eOwn1' = true := by decide +kernel
theorem okOwn2 : walkOkJ jt [] cOwn2 eOwn2 = true := by decide +kernel
theorem okOwn2' : walkOkJ jt [4465] cOwn2' eOwn2' = true := by decide +kernel
theorem okOwn3 : walkOkJ jt [] cOwn3 eOwn3 = true := by decide +kernel
theorem okOwn3' : walkOkJ jt [4534] cOwn3' eOwn3' = true := by decide +kernel
theorem okSrcF : walkOkJ jt [] cSrcF eSrcF = true := by decide +kernel
theorem okSpA : walkOkJ jt [] cSpA eSpA = true := by decide +kernel
theorem okSpN : walkOkJ jt [4572] cSpN eSpN = true := by decide +kernel
theorem okSpan1 : walkOkJ jt [4574] (cSpan 4572 ".LCPI325_5" 6 15 21 15) (eSpan 4574 0 6 15 21 15 [] []) = true := by decide +kernel
theorem okSpan2 : walkOkJ jt [4576] (cSpan 4574 ".LCPI325_6" 36 8 44 15) (eSpan 4576 32 36 8 44 15 [] []) = true := by decide +kernel
theorem okSpan3 : walkOkJ jt [4579] (cSpan 4576 ".LCPI325_7" 59 14 73 137) (eSpan 4579 64 59 14 73 137 [fw 96 (.ptr 1 0)] [(96, 104)]) = true := by decide +kernel
theorem okSpans : walkOkJ jt [] cSpans eSpans = true := by decide +kernel
theorem okSlN : walkOkJ jt [4625] cSlN eSlN = true := by decide +kernel
theorem okOutA : walkOkJ jt [4678] cOutA eOutA = true := by decide +kernel
theorem okOutB : walkOkJ jt [4685] cOutB eOutB = true := by decide +kernel
theorem okOutC : walkOkJ jt [4748] cOutC eOutC = true := by decide +kernel
theorem okInA : walkOkJ jt [4761] cInA eInA = true := by decide +kernel
theorem okInB : walkOkJ jt [4768] cInB eInB = true := by decide +kernel
theorem okInC : walkOkJ jt [4831] cInC eInC = true := by decide +kernel
theorem okCallB : walkOkJ jt [] cCallB eCallB = true := by decide +kernel
theorem okBlk1 : ∀ v < 8, walkOkJ jt [4401, 4414, 4417] (cBlk1 v) (eBlk1 v) = true := by decide +kernel
theorem okBlkB : ∀ v < 8, walkOkJ jt [4465, 4478, 4482] (cBlk 1 v) (eBlk 1 v) = true := by decide +kernel
theorem okBlkC : ∀ v < 8, walkOkJ jt [4534, 4547, 4549] (cBlk 2 v) (eBlk 2 v) = true := by decide +kernel

#guard_axioms okPush
#guard_axioms okOutC
#guard_axioms okCallB

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
