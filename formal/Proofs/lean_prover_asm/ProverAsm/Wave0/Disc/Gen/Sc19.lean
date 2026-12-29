import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt3
import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt4
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt2
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt3
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt4
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt5
import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6
import Bridge.ProverX64V3Clmul.Code.Std.VecVec
import Bridge.ProverX64V3Clmul.Code.Std.VecVec2
import Bridge.ProverX64V3Clmul.Code.Std.VecVec3
import Bridge.ProverX64V3Clmul.Code.Std.VecVec4
import Bridge.ProverX64V3Clmul.Code.Std.VecVec5
import Bridge.ProverX64V3Clmul.Code.Std.VecVec6
import Bridge.ProverX64V3Clmul.Code.Std.WriteWriteAll
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateShim
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddMerkleOpening
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddScalar
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec
import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSend
import Bridge.ProverX64V3Clmul.Code.Transcript.TranscriptProverStateProverState
import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd
import Bridge.ProverX64V3Clmul.Code.Verifier.CountedClosure0
import Bridge.ProverX64V3Clmul.Code.Verifier.ESquare
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEBTreeMap
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesBytecode
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure6
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesKeccakClosure8
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemory
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryCols
import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryIfAny

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 505 to 544: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 505 ProverX64V3Clmul.Std.UsizeLt3.code 970880 sz505
#scan 506 ProverX64V3Clmul.Std.UsizeLt4.code 968288 sz506
#scan 507 ProverX64V3Clmul.Std.UsizeUsizeLt.code 427888 sz507
#scan 508 ProverX64V3Clmul.Std.UsizeUsizeLt2.code 432624 sz508
#scan 509 ProverX64V3Clmul.Std.UsizeUsizeLt3.code 431024 sz509
#scan 510 ProverX64V3Clmul.Std.UsizeUsizeLt4.code 581072 sz510
#scan 511 ProverX64V3Clmul.Std.UsizeUsizeLt5.code 432304 sz511
#scan 512 ProverX64V3Clmul.Std.UsizeUsizeLt6.code 428272 sz512
#scan 513 ProverX64V3Clmul.Std.VecVec.code 964224 sz513
#scan 514 ProverX64V3Clmul.Std.VecVec2.code 1210144 sz514
#scan 515 ProverX64V3Clmul.Std.VecVec3.code 486976 sz515
#scan 516 ProverX64V3Clmul.Std.VecVec4.code 769664 sz516
#scan 517 ProverX64V3Clmul.Std.VecVec5.code 418528 sz517
#scan 518 ProverX64V3Clmul.Std.VecVec6.code 1203792 sz518
#scan 519 ProverX64V3Clmul.Std.WriteWriteAll.code 964768 sz519
#scan 520 ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0.code 161200 sz520
#scan 521 ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateShim.code 161024 sz521
#scan 522 ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code 155008 sz522
#scan 523 ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code 161728 sz523
#scan 524 ProverX64V3Clmul.Transcript.ProverStateAddMerkleOpening.code 158240 sz524
#scan 525 ProverX64V3Clmul.Transcript.ProverStateAddRoot.code 161376 sz525
#scan 526 ProverX64V3Clmul.Transcript.ProverStateAddScalar.code 157984 sz526
#scan 527 ProverX64V3Clmul.Transcript.ProverStateGrind.code 158480 sz527
#scan 528 ProverX64V3Clmul.Transcript.ProverStateIntoProof.code 157136 sz528
#scan 529 ProverX64V3Clmul.Transcript.ProverStateSampleVec.code 157680 sz529
#scan 530 ProverX64V3Clmul.Transcript.ProverStateSend.code 158352 sz530
#scan 531 ProverX64V3Clmul.Transcript.TranscriptProverStateProverState.code 157536 sz531
#scan 532 ProverX64V3Clmul.Verifier.AddAdd.code 1513392 sz532
#scan 533 ProverX64V3Clmul.Verifier.CountedClosure0.code 1516496 sz533
#scan 534 ProverX64V3Clmul.Verifier.ESquare.code 1452256 sz534
#scan 535 ProverX64V3Clmul.Verifier.FieldClmul.code 1447296 sz535
#scan 536 ProverX64V3Clmul.Verifier.FieldEBTreeMap.code 1460080 sz536
#scan 537 ProverX64V3Clmul.Verifier.FieldEDyingNext.code 1457856 sz537
#scan 538 ProverX64V3Clmul.Verifier.FieldEGlobal.code 1458720 sz538
#scan 539 ProverX64V3Clmul.Verifier.FlushesBytecode.code 1494048 sz539
#scan 540 ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code 1503424 sz540
#scan 541 ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code 1498128 sz541
#scan 542 ProverX64V3Clmul.Verifier.FlushesMemory.code 1500384 sz542
#scan 543 ProverX64V3Clmul.Verifier.FlushesMemoryCols.code 1512176 sz543
#scan 544 ProverX64V3Clmul.Verifier.FlushesMemoryIfAny.code 1500928 sz544

end Wave0.Disc
