import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Prove.DecodeClosure7Map
import Bridge.ProverX64V3Clmul.Code.Prove.IsaOp
import Bridge.ProverX64V3Clmul.Code.Prove.IsaRHint
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStart
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
import Bridge.ProverX64V3Clmul.Code.Prove.VecVec
import Bridge.ProverX64V3Clmul.Code.Prove.VecWithU32
import Bridge.ProverX64V3Clmul.Code.Runtime.BufferCapacity
import Bridge.ProverX64V3Clmul.Code.Runtime.CStrOpen
import Bridge.ProverX64V3Clmul.Code.Runtime.CStrStat
import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount0
import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount1
import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
import Bridge.ProverX64V3Clmul.Code.Runtime.DecodeErrorKind
import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
import Bridge.ProverX64V3Clmul.Code.Runtime.FileReadToString
import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
import Bridge.ProverX64V3Clmul.Code.Runtime.FsExists
import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
import Bridge.ProverX64V3Clmul.Code.Runtime.IoErrorNew
import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
import Bridge.ProverX64V3Clmul.Code.Runtime.MemchrAligned
import Bridge.ProverX64V3Clmul.Code.Runtime.OsStrBoundary
import Bridge.ProverX64V3Clmul.Code.Runtime.PathAsPath
import Bridge.ProverX64V3Clmul.Code.Runtime.PathBufPop
import Bridge.ProverX64V3Clmul.Code.Runtime.PathComponentEq

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 386 to 434: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 386 ProverX64V3Clmul.Prove.DecodeClosure7Map.code 102096 sz386
#scan 387 ProverX64V3Clmul.Prove.IsaOp.code 101648 sz387
#scan 388 ProverX64V3Clmul.Prove.IsaRHint.code 101776 sz388
#scan 389 ProverX64V3Clmul.Prove.LeanvmProverExecute.code 113088 sz389
#scan 390 ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code 104720 sz390
#scan 391 ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code 110816 sz391
#scan 392 ProverX64V3Clmul.Prove.LeanvmProverPinStart.code 106928 sz392
#scan 393 ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code 111872 sz393
#scan 394 ProverX64V3Clmul.Prove.LeanvmProverProve.code 114960 sz394
#scan 395 ProverX64V3Clmul.Prove.VecVec.code 101520 sz395
#scan 396 ProverX64V3Clmul.Prove.VecWithU32.code 101904 sz396
#scan 397 ProverX64V3Clmul.Runtime.BufferCapacity.code 1397936 sz397
#scan 398 ProverX64V3Clmul.Runtime.CStrOpen.code 96928 sz398
#scan 399 ProverX64V3Clmul.Runtime.CStrStat.code 96464 sz399
#scan 400 ProverX64V3Clmul.Runtime.CStringFromVec.code 117616 sz400
#scan 401 ProverX64V3Clmul.Runtime.CStringNew.code 118896 sz401
#scan 402 ProverX64V3Clmul.Runtime.CgroupMount0.code 1418384 sz402
#scan 403 ProverX64V3Clmul.Runtime.CgroupMount1.code 1418432 sz403
#scan 404 ProverX64V3Clmul.Runtime.CgroupQuotaV1.code 1416496 sz404
#scan 405 ProverX64V3Clmul.Runtime.DecodeErrorKind.code 1396544 sz405
#scan 406 ProverX64V3Clmul.Runtime.DeviceInit.code 1424000 sz406
#scan 407 ProverX64V3Clmul.Runtime.FileOpenC.code 1293760 sz407
#scan 408 ProverX64V3Clmul.Runtime.FileReadToString.code 1294208 sz408
#scan 409 ProverX64V3Clmul.Runtime.FindMountpoint.code 1418480 sz409
#scan 410 ProverX64V3Clmul.Runtime.FinishGrowCore.code 57744 sz410
#scan 411 ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code 50000 sz411
#scan 412 ProverX64V3Clmul.Runtime.FinishGrowIsa.code 50464 sz412
#scan 413 ProverX64V3Clmul.Runtime.FinishGrowStd.code 79648 sz413
#scan 414 ProverX64V3Clmul.Runtime.FmtPad.code 119824 sz414
#scan 415 ProverX64V3Clmul.Runtime.FmtPadIntegral.code 122432 sz415
#scan 416 ProverX64V3Clmul.Runtime.FmtStrCore.code 930576 sz416
#scan 417 ProverX64V3Clmul.Runtime.FmtStrVerifier.code 1492320 sz417
#scan 418 ProverX64V3Clmul.Runtime.FmtString.code 439824 sz418
#scan 419 ProverX64V3Clmul.Runtime.FmtU32.code 131760 sz419
#scan 420 ProverX64V3Clmul.Runtime.FmtUsize.code 154528 sz420
#scan 421 ProverX64V3Clmul.Runtime.FmtWrite.code 119376 sz421
#scan 422 ProverX64V3Clmul.Runtime.FmtWritePrefix.code 123072 sz422
#scan 423 ProverX64V3Clmul.Runtime.FormatInner.code 117984 sz423
#scan 424 ProverX64V3Clmul.Runtime.FsExists.code 1416272 sz424
#scan 425 ProverX64V3Clmul.Runtime.FsMetadata.code 1304560 sz425
#scan 426 ProverX64V3Clmul.Runtime.Getenv0.code 1406512 sz426
#scan 427 ProverX64V3Clmul.Runtime.GrowOneVerifier.code 100016 sz427
#scan 428 ProverX64V3Clmul.Runtime.IoErrorNew.code 1399440 sz428
#scan 429 ProverX64V3Clmul.Runtime.IsInterrupted.code 1396576 sz429
#scan 430 ProverX64V3Clmul.Runtime.MemchrAligned.code 133184 sz430
#scan 431 ProverX64V3Clmul.Runtime.OsStrBoundary.code 1394080 sz431
#scan 432 ProverX64V3Clmul.Runtime.PathAsPath.code 1303872 sz432
#scan 433 ProverX64V3Clmul.Runtime.PathBufPop.code 1413440 sz433
#scan 434 ProverX64V3Clmul.Runtime.PathComponentEq.code 1395280 sz434

end Wave0.Disc
