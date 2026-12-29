import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Runtime.PathNext
import Bridge.ProverX64V3Clmul.Code.Runtime.PathNextBack
import Bridge.ProverX64V3Clmul.Code.Runtime.PathParseBack
import Bridge.ProverX64V3Clmul.Code.Runtime.PathStartsWith
import Bridge.ProverX64V3Clmul.Code.Runtime.PathStripPrefix
import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToEnd
import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToStringInner
import Bridge.ProverX64V3Clmul.Code.Runtime.Register
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveIsa
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveStd
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveVerifier
import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeFile
import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeRef
import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
import Bridge.ProverX64V3Clmul.Code.Runtime.SplitNextBack
import Bridge.ProverX64V3Clmul.Code.Runtime.StdioEprint
import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
import Bridge.ProverX64V3Clmul.Code.Runtime.ToVecU8
import Bridge.ProverX64V3Clmul.Code.Runtime.TrimStd
import Bridge.ProverX64V3Clmul.Code.Runtime.TryStatx
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal3
import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal4
import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow
import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow2
import Bridge.ProverX64V3Clmul.Code.Std.ArrayGuard
import Bridge.ProverX64V3Clmul.Code.Std.ArrayGuard2
import Bridge.ProverX64V3Clmul.Code.Std.BoxedBox
import Bridge.ProverX64V3Clmul.Code.Std.BoxedBox2
import Bridge.ProverX64V3Clmul.Code.Std.CellUnsafeCell
import Bridge.ProverX64V3Clmul.Code.Std.DrainDrain
import Bridge.ProverX64V3Clmul.Code.Std.FlattenFlatten
import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
import Bridge.ProverX64V3Clmul.Code.Std.HasherWrite
import Bridge.ProverX64V3Clmul.Code.Std.IntoIterIntoIter
import Bridge.ProverX64V3Clmul.Code.Std.LifecyclePacket
import Bridge.ProverX64V3Clmul.Code.Std.MakeHasherClosure0
import Bridge.ProverX64V3Clmul.Code.Std.MapIntoIter
import Bridge.ProverX64V3Clmul.Code.Std.MutexMutexGuard
import Bridge.ProverX64V3Clmul.Code.Std.OnceLockOnceLock
import Bridge.ProverX64V3Clmul.Code.Std.PoisonPoisonError
import Bridge.ProverX64V3Clmul.Code.Std.PoisonPoisonError2
import Bridge.ProverX64V3Clmul.Code.Std.PoisonPoisonError3
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne2
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne3
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne5
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow3
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow4
import Bridge.ProverX64V3Clmul.Code.Std.ResultExpect
import Bridge.ProverX64V3Clmul.Code.Std.ResultResult
import Bridge.ProverX64V3Clmul.Code.Std.ResultResult2
import Bridge.ProverX64V3Clmul.Code.Std.SetHashSet
import Bridge.ProverX64V3Clmul.Code.Std.SpawnhookChildSpawnHooks
import Bridge.ProverX64V3Clmul.Code.Std.SpecFromIterNestedFromIter
import Bridge.ProverX64V3Clmul.Code.Std.StringString
import Bridge.ProverX64V3Clmul.Code.Std.StringString2
import Bridge.ProverX64V3Clmul.Code.Std.TrimMatchesIsWhitespace
import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt
import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt2

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 435 to 504: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 435 ProverX64V3Clmul.Runtime.PathNext.code 1394560 sz435
#scan 436 ProverX64V3Clmul.Runtime.PathNextBack.code 1302880 sz436
#scan 437 ProverX64V3Clmul.Runtime.PathParseBack.code 1396624 sz437
#scan 438 ProverX64V3Clmul.Runtime.PathStartsWith.code 1412992 sz438
#scan 439 ProverX64V3Clmul.Runtime.PathStripPrefix.code 1305248 sz439
#scan 440 ProverX64V3Clmul.Runtime.ReadToEnd.code 1398256 sz440
#scan 441 ProverX64V3Clmul.Runtime.ReadToStringInner.code 1424320 sz441
#scan 442 ProverX64V3Clmul.Runtime.Register.code 1405856 sz442
#scan 443 ProverX64V3Clmul.Runtime.ReserveAlloc.code 48288 sz443
#scan 444 ProverX64V3Clmul.Runtime.ReserveCore.code 57616 sz444
#scan 445 ProverX64V3Clmul.Runtime.ReserveFiatShamir.code 49888 sz445
#scan 446 ProverX64V3Clmul.Runtime.ReserveIsa.code 50336 sz446
#scan 447 ProverX64V3Clmul.Runtime.ReserveStd.code 79520 sz447
#scan 448 ProverX64V3Clmul.Runtime.ReserveVerifier.code 99568 sz448
#scan 449 ProverX64V3Clmul.Runtime.SmallProbeFile.code 1426208 sz449
#scan 450 ProverX64V3Clmul.Runtime.SmallProbeRef.code 1399152 sz450
#scan 451 ProverX64V3Clmul.Runtime.SpawnHooksDrop.code 1413776 sz451
#scan 452 ProverX64V3Clmul.Runtime.SplitNextBack.code 1421488 sz452
#scan 453 ProverX64V3Clmul.Runtime.StdioEprint.code 1415632 sz453
#scan 454 ProverX64V3Clmul.Runtime.StringWriteStr.code 118448 sz454
#scan 455 ProverX64V3Clmul.Runtime.ThreadNew.code 1409840 sz455
#scan 456 ProverX64V3Clmul.Runtime.ToVecU8.code 1397808 sz456
#scan 457 ProverX64V3Clmul.Runtime.TrimStd.code 1417664 sz457
#scan 458 ProverX64V3Clmul.Runtime.TryStatx.code 1395472 sz458
#scan 459 ProverX64V3Clmul.Std.AllocGlobal.code 409568 sz459
#scan 460 ProverX64V3Clmul.Std.AllocGlobal2.code 77472 sz460
#scan 461 ProverX64V3Clmul.Std.AllocGlobal3.code 77136 sz461
#scan 462 ProverX64V3Clmul.Std.AllocGlobal4.code 51328 sz462
#scan 463 ProverX64V3Clmul.Std.ArcDropSlow.code 964016 sz463
#scan 464 ProverX64V3Clmul.Std.ArcDropSlow2.code 965104 sz464
#scan 465 ProverX64V3Clmul.Std.ArrayGuard.code 643168 sz465
#scan 466 ProverX64V3Clmul.Std.ArrayGuard2.code 380816 sz466
#scan 467 ProverX64V3Clmul.Std.BoxedBox.code 963936 sz467
#scan 468 ProverX64V3Clmul.Std.BoxedBox2.code 1207808 sz468
#scan 469 ProverX64V3Clmul.Std.CellUnsafeCell.code 965152 sz469
#scan 470 ProverX64V3Clmul.Std.DrainDrain.code 920160 sz470
#scan 471 ProverX64V3Clmul.Std.FlattenFlatten.code 1201856 sz471
#scan 472 ProverX64V3Clmul.Std.GetOrInitClosure0.code 76992 sz472
#scan 473 ProverX64V3Clmul.Std.HasherWrite.code 944624 sz473
#scan 474 ProverX64V3Clmul.Std.IntoIterIntoIter.code 769792 sz474
#scan 475 ProverX64V3Clmul.Std.LifecyclePacket.code 963536 sz475
#scan 476 ProverX64V3Clmul.Std.MakeHasherClosure0.code 75472 sz476
#scan 477 ProverX64V3Clmul.Std.MapIntoIter.code 845264 sz477
#scan 478 ProverX64V3Clmul.Std.MutexMutexGuard.code 984960 sz478
#scan 479 ProverX64V3Clmul.Std.OnceLockOnceLock.code 1210256 sz479
#scan 480 ProverX64V3Clmul.Std.PoisonPoisonError.code 984880 sz480
#scan 481 ProverX64V3Clmul.Std.PoisonPoisonError2.code 947456 sz481
#scan 482 ProverX64V3Clmul.Std.PoisonPoisonError3.code 984800 sz482
#scan 483 ProverX64V3Clmul.Std.RawVecGrowOne.code 78496 sz483
#scan 484 ProverX64V3Clmul.Std.RawVecGrowOne2.code 74736 sz484
#scan 485 ProverX64V3Clmul.Std.RawVecGrowOne3.code 78096 sz485
#scan 486 ProverX64V3Clmul.Std.RawVecGrowOne4.code 73072 sz486
#scan 487 ProverX64V3Clmul.Std.RawVecGrowOne5.code 51232 sz487
#scan 488 ProverX64V3Clmul.Std.RawVecGrowOne6.code 69648 sz488
#scan 489 ProverX64V3Clmul.Std.RawVecGrowOne7.code 72848 sz489
#scan 490 ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code 77712 sz490
#scan 491 ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code 78608 sz491
#scan 492 ProverX64V3Clmul.Std.RawVecInnerFinishGrow3.code 77248 sz492
#scan 493 ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code 51024 sz493
#scan 494 ProverX64V3Clmul.Std.ResultExpect.code 838512 sz494
#scan 495 ProverX64V3Clmul.Std.ResultResult.code 964976 sz495
#scan 496 ProverX64V3Clmul.Std.ResultResult2.code 965056 sz496
#scan 497 ProverX64V3Clmul.Std.SetHashSet.code 959104 sz497
#scan 498 ProverX64V3Clmul.Std.SpawnhookChildSpawnHooks.code 964112 sz498
#scan 499 ProverX64V3Clmul.Std.SpecFromIterNestedFromIter.code 1172752 sz499
#scan 500 ProverX64V3Clmul.Std.StringString.code 837776 sz500
#scan 501 ProverX64V3Clmul.Std.StringString2.code 944256 sz501
#scan 502 ProverX64V3Clmul.Std.TrimMatchesIsWhitespace.code 958432 sz502
#scan 503 ProverX64V3Clmul.Std.UsizeLt.code 967952 sz503
#scan 504 ProverX64V3Clmul.Std.UsizeLt2.code 971040 sz504

end Wave0.Disc
