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

theorem okAl1 : walkOk [] cAl1 eAl1 jt = true := by decide +kernel
theorem okNul1 : walkOk [3758] cNul1 eNul1 jt = true := by decide +kernel
theorem okAl2 : walkOk [] cAl2 eAl2 jt = true := by decide +kernel
theorem okNul2 : walkOk [3771] cNul2 eNul2 jt = true := by decide +kernel
theorem okTabs : walkOk [] cTabs eTabs jt = true := by decide +kernel
theorem okIter : walkOk [3801] cIter eIter jt = true := by decide +kernel
theorem okHead : ∀ t < 6, walkOk [3823, 4223] (cHead t) (eHead t) jt = true := by decide +kernel
theorem okPush : ∀ t < 6, walkOk [3924] (cPush t) (ePush t) jt = true := by decide +kernel
theorem okPushG : ∀ t < 6, walkOk [3924] (cPushG t) (ePush t) jt = true := by decide +kernel
theorem okMid : ∀ t < 6, walkOk [3931] (cMid t) (eMid t) jt = true := by decide +kernel
theorem okPull : ∀ t < 6, walkOk [4033] (cPull t) (ePull t) jt = true := by decide +kernel
theorem okPullG : ∀ t < 6, walkOk [4033] (cPullG t) (ePull t) jt = true := by decide +kernel
theorem okNames : ∀ t < 6, walkOk [4064] (cNames t) (eNames t) jt = true := by decide +kernel
theorem okName : walkOk [4064, 4069] cName eName jt = true := by decide +kernel
theorem okNamed : walkOk [4064, 4069] cNamed eNamed jt = true := by decide +kernel
theorem okCnt : ∀ t < 6, walkOk [4080] (cCnt t) (eCnt t) jt = true := by decide +kernel
theorem okCount : ∀ t < 6, walkOk [4200] (cCount t) (eCount t) jt = true := by decide +kernel
theorem okCountG : ∀ t < 6, walkOk [4200] (cCountG t) (eCount t) jt = true := by decide +kernel
theorem okDrop : ∀ t < 6, walkOk [4211] (cDrop t) (eDrop t) jt = true := by decide +kernel
theorem okFree1 : walkOk [4211, 4093] cFree1 eFree1 jt = true := by decide +kernel
theorem okFreed1 : walkOk [4211, 4093] cFreed1 eFreed1 jt = true := by decide +kernel
theorem okCols : walkOk [4100] cCols eCols jt = true := by decide +kernel
theorem okPads : walkOk [4106] cPads ePads jt = true := by decide +kernel
theorem okFlush : walkOk [] cFlush eFlush jt = true := by decide +kernel
theorem okNext : ∀ t < 6, walkOk [3801, 4221] (cNext t) (eNext t) jt = true := by decide +kernel
theorem okRest : walkOk [] cRest eRest jt = true := by decide +kernel
theorem okBuf : walkOk [4234] cBuf eBuf jt = true := by decide +kernel
theorem okAll : walkOk [4260] cAll eAll jt = true := by decide +kernel
theorem okCpy1 : walkOk [4260] cCpy1 eCpy1 jt = true := by decide +kernel
theorem okErr : walkOk [] cErr eErr jt = true := by decide +kernel
theorem okCpy2 : walkOk [] cCpy2 eCpy2 jt = true := by decide +kernel
theorem okCpy3 : walkOk [] cCpy3 eCpy3 jt = true := by decide +kernel
theorem okFr1 : walkOk [4341] cFr1 eFr1 jt = true := by decide +kernel
theorem okFr2 : walkOk [4346] cFr2 eFr2 jt = true := by decide +kernel
theorem okFr3 : walkOk [4352] cFr3 eFr3 jt = true := by decide +kernel
theorem okOwn1 : walkOk [] cOwn1 eOwn1 jt = true := by decide +kernel
theorem okOwn1' : walkOk [4401] cOwn1' eOwn1' jt = true := by decide +kernel
theorem okOwn2 : walkOk [] cOwn2 eOwn2 jt = true := by decide +kernel
theorem okOwn2' : walkOk [4465] cOwn2' eOwn2' jt = true := by decide +kernel
theorem okOwn3 : walkOk [] cOwn3 eOwn3 jt = true := by decide +kernel
theorem okOwn3' : walkOk [4534] cOwn3' eOwn3' jt = true := by decide +kernel
theorem okSrcF : walkOk [] cSrcF eSrcF jt = true := by decide +kernel
theorem okSpA : walkOk [] cSpA eSpA jt = true := by decide +kernel
theorem okSpN : walkOk [4572] cSpN eSpN jt = true := by decide +kernel
theorem okSpan1 : walkOk [4574] (cSpan 4572 ".LCPI325_5" 6 15 21 15) (eSpan 4574 0 6 15 21 15 [] []) jt = true := by decide +kernel
theorem okSpan2 : walkOk [4576] (cSpan 4574 ".LCPI325_6" 36 8 44 15) (eSpan 4576 32 36 8 44 15 [] []) jt = true := by decide +kernel
theorem okSpan3 : walkOk [4579] (cSpan 4576 ".LCPI325_7" 59 14 73 137) (eSpan 4579 64 59 14 73 137 [fw 96 (.ptr 1 0)] [(96, 104)]) jt = true := by decide +kernel
theorem okSpans : walkOk [] cSpans eSpans jt = true := by decide +kernel
theorem okSlN : walkOk [4625] cSlN eSlN jt = true := by decide +kernel
theorem okOutA : walkOk [4678] cOutA eOutA jt = true := by decide +kernel
theorem okOutB : walkOk [4685] cOutB eOutB jt = true := by decide +kernel
theorem okOutC : walkOk [4748] cOutC eOutC jt = true := by decide +kernel
theorem okInA : walkOk [4761] cInA eInA jt = true := by decide +kernel
theorem okInB : walkOk [4768] cInB eInB jt = true := by decide +kernel
theorem okInC : walkOk [4831] cInC eInC jt = true := by decide +kernel
theorem okCallB : walkOk [] cCallB eCallB jt = true := by decide +kernel
theorem okBlk1 : ∀ v < 8, walkOk [4401, 4414, 4417] (cBlk1 v) (eBlk1 v) jt = true := by decide +kernel
theorem okBlkB : ∀ v < 8, walkOk [4465, 4478, 4482] (cBlk 1 v) (eBlk 1 v) jt = true := by decide +kernel
theorem okBlkC : ∀ v < 8, walkOk [4534, 4547, 4549] (cBlk 2 v) (eBlk 2 v) jt = true := by decide +kernel

#guard_axioms okPush
#guard_axioms okOutC
#guard_axioms okCallB

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
