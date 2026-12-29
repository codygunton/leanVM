import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived
import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled
import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF
import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2Chain
import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint
import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint2
import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakWeightsOf
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure03
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure04
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesArith
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFlushesFlushes
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormConcat
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormFlatMap
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm2
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormGrowOne
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormIntoIter
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormIntoIter2
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormOnce
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormOption
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormOption2
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormOption3
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec2
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec3
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec4
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormVec5
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutLayoutLimb
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable
import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutTableTable2

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 545 to 580: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 545 ProverX64V3Clmul.Verifier.FlushesPair.code 1515248 sz545
#scan 546 ProverX64V3Clmul.Verifier.FlushesStateDerived.code 1493104 sz546
#scan 547 ProverX64V3Clmul.Verifier.FormAddScaled.code 1453088 sz547
#scan 548 ProverX64V3Clmul.Verifier.HashKeccakF.code 1444048 sz548
#scan 549 ProverX64V3Clmul.Verifier.KeccakColumnsClosure2Chain.code 1492432 sz549
#scan 550 ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code 1491856 sz550
#scan 551 ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code 1517952 sz551
#scan 552 ProverX64V3Clmul.Verifier.KeccakWeightsOf.code 1448768 sz552
#scan 553 ProverX64V3Clmul.Verifier.LayoutCol.code 1490768 sz553
#scan 554 ProverX64V3Clmul.Verifier.LayoutColsClosure0.code 1511744 sz554
#scan 555 ProverX64V3Clmul.Verifier.LayoutColsClosure02.code 1492528 sz555
#scan 556 ProverX64V3Clmul.Verifier.LayoutColsClosure03.code 1511008 sz556
#scan 557 ProverX64V3Clmul.Verifier.LayoutColsClosure04.code 1513648 sz557
#scan 558 ProverX64V3Clmul.Verifier.LayoutFlushesArith.code 1504768 sz558
#scan 559 ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code 1461536 sz559
#scan 560 ProverX64V3Clmul.Verifier.LayoutFormConcat.code 1515024 sz560
#scan 561 ProverX64V3Clmul.Verifier.LayoutFormFlatMap.code 1516368 sz561
#scan 562 ProverX64V3Clmul.Verifier.LayoutFormForm.code 1452896 sz562
#scan 563 ProverX64V3Clmul.Verifier.LayoutFormForm2.code 1445936 sz563
#scan 564 ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code 100128 sz564
#scan 565 ProverX64V3Clmul.Verifier.LayoutFormIntoIter.code 1515744 sz565
#scan 566 ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code 1516880 sz566
#scan 567 ProverX64V3Clmul.Verifier.LayoutFormOnce.code 1516160 sz567
#scan 568 ProverX64V3Clmul.Verifier.LayoutFormOption.code 1517744 sz568
#scan 569 ProverX64V3Clmul.Verifier.LayoutFormOption2.code 1516832 sz569
#scan 570 ProverX64V3Clmul.Verifier.LayoutFormOption3.code 1515952 sz570
#scan 571 ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code 1515440 sz571
#scan 572 ProverX64V3Clmul.Verifier.LayoutFormVec.code 1445584 sz572
#scan 573 ProverX64V3Clmul.Verifier.LayoutFormVec2.code 749712 sz573
#scan 574 ProverX64V3Clmul.Verifier.LayoutFormVec3.code 1446784 sz574
#scan 575 ProverX64V3Clmul.Verifier.LayoutFormVec4.code 749888 sz575
#scan 576 ProverX64V3Clmul.Verifier.LayoutFormVec5.code 1445792 sz576
#scan 577 ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code 1495808 sz577
#scan 578 ProverX64V3Clmul.Verifier.LayoutProd.code 1497728 sz578
#scan 579 ProverX64V3Clmul.Verifier.LayoutTableTable.code 1461936 sz579
#scan 580 ProverX64V3Clmul.Verifier.LayoutTableTable2.code 747120 sz580

end Wave0.Disc
