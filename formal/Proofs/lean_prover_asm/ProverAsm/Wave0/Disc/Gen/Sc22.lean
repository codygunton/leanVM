import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Vec
import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1
import Bridge.ProverX64V3Clmul.Code.Whir.BasisExtendTable
import Bridge.ProverX64V3Clmul.Code.Whir.BasisFlush
import Bridge.ProverX64V3Clmul.Code.Whir.BasisPatternPattern
import Bridge.ProverX64V3Clmul.Code.Whir.BasisPatternVec
import Bridge.ProverX64V3Clmul.Code.Whir.BasisProjectionProjection
import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingGrowOne
import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingRing
import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingVec
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure02
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsShim
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsShim2
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsShim3
import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsTerms
import Bridge.ProverX64V3Clmul.Code.Whir.CallOnceShim
import Bridge.ProverX64V3Clmul.Code.Whir.CallOnceShim2
import Bridge.ProverX64V3Clmul.Code.Whir.CallOnceShim3
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure02
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure02
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Shim
import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Shim2
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Closure02
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Shim
import Bridge.ProverX64V3Clmul.Code.Whir.Closure1Closure0Shim2
import Bridge.ProverX64V3Clmul.Code.Whir.Closure3Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Closure0
import Bridge.ProverX64V3Clmul.Code.Whir.EqualBlocksClosure0Shim
import Bridge.ProverX64V3Clmul.Code.Whir.Fold1bRowsClosure0Closure1
import Bridge.ProverX64V3Clmul.Code.Whir.Fold1bRowsClosure0Shim
import Bridge.ProverX64V3Clmul.Code.Whir.FoldAndMsgLsbClosure0
import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 594 to 630: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 594 ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code 1437056 sz594
#scan 595 ProverX64V3Clmul.Verifier.TablesClosure1.code 1504432 sz595
#scan 596 ProverX64V3Clmul.Whir.BasisExtendTable.code 1053760 sz596
#scan 597 ProverX64V3Clmul.Whir.BasisFlush.code 1225520 sz597
#scan 598 ProverX64V3Clmul.Whir.BasisPatternPattern.code 1055152 sz598
#scan 599 ProverX64V3Clmul.Whir.BasisPatternVec.code 1053536 sz599
#scan 600 ProverX64V3Clmul.Whir.BasisProjectionProjection.code 1226976 sz600
#scan 601 ProverX64V3Clmul.Whir.BasisRingGrowOne.code 78320 sz601
#scan 602 ProverX64V3Clmul.Whir.BasisRingRing.code 1055072 sz602
#scan 603 ProverX64V3Clmul.Whir.BasisRingVec.code 1053376 sz603
#scan 604 ProverX64V3Clmul.Whir.BasisTermsClosure0.code 1227200 sz604
#scan 605 ProverX64V3Clmul.Whir.BasisTermsClosure02.code 1132672 sz605
#scan 606 ProverX64V3Clmul.Whir.BasisTermsClosure03.code 1131536 sz606
#scan 607 ProverX64V3Clmul.Whir.BasisTermsShim.code 1227072 sz607
#scan 608 ProverX64V3Clmul.Whir.BasisTermsShim2.code 1225456 sz608
#scan 609 ProverX64V3Clmul.Whir.BasisTermsShim3.code 1225488 sz609
#scan 610 ProverX64V3Clmul.Whir.BasisTermsTerms.code 1055248 sz610
#scan 611 ProverX64V3Clmul.Whir.CallOnceShim.code 1228880 sz611
#scan 612 ProverX64V3Clmul.Whir.CallOnceShim2.code 1201760 sz612
#scan 613 ProverX64V3Clmul.Whir.CallOnceShim3.code 1201776 sz613
#scan 614 ProverX64V3Clmul.Whir.Closure0Closure0.code 1228896 sz614
#scan 615 ProverX64V3Clmul.Whir.Closure0Closure02.code 1212368 sz615
#scan 616 ProverX64V3Clmul.Whir.Closure0Closure0Closure0.code 1221568 sz616
#scan 617 ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code 1176784 sz617
#scan 618 ProverX64V3Clmul.Whir.Closure0Closure0Shim.code 1224176 sz618
#scan 619 ProverX64V3Clmul.Whir.Closure0Closure0Shim2.code 1201824 sz619
#scan 620 ProverX64V3Clmul.Whir.Closure1Closure0Closure0.code 1140800 sz620
#scan 621 ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code 1178928 sz621
#scan 622 ProverX64V3Clmul.Whir.Closure1Closure0Shim.code 1225136 sz622
#scan 623 ProverX64V3Clmul.Whir.Closure1Closure0Shim2.code 1201792 sz623
#scan 624 ProverX64V3Clmul.Whir.Closure3Closure0.code 1198496 sz624
#scan 625 ProverX64V3Clmul.Whir.EqualBlocksClosure0Closure0.code 1227488 sz625
#scan 626 ProverX64V3Clmul.Whir.EqualBlocksClosure0Shim.code 1227328 sz626
#scan 627 ProverX64V3Clmul.Whir.Fold1bRowsClosure0Closure1.code 1227648 sz627
#scan 628 ProverX64V3Clmul.Whir.Fold1bRowsClosure0Shim.code 1227968 sz628
#scan 629 ProverX64V3Clmul.Whir.FoldAndMsgLsbClosure0.code 1210944 sz629
#scan 630 ProverX64V3Clmul.Whir.LigeroWitnessOpen.code 1155376 sz630

end Wave0.Disc
