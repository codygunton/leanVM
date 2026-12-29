import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec2
import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
import Bridge.ProverX64V3Clmul.Code.Isa.IndexSliceIndexFail
import Bridge.ProverX64V3Clmul.Code.Isa.IntoIterDyingNext
import Bridge.ProverX64V3Clmul.Code.Isa.IsaCompiledProgramCompiledProgram
import Bridge.ProverX64V3Clmul.Code.Isa.IsaOpGrowOne
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintGrowOne
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintInsert
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintOption
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintPushMut
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint
import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintVec
import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
import Bridge.ProverX64V3Clmul.Code.Isa.MapIntoIter
import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import Bridge.ProverX64V3Clmul.Code.Isa.OptionUnwrapFailed
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import Bridge.ProverX64V3Clmul.Code.Isa.ProgramProgramProgram
import Bridge.ProverX64V3Clmul.Code.Isa.RandomRandomState
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecCapacityOverflow
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecHandleError
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3
import Bridge.ProverX64V3Clmul.Code.Isa.ResultResult
import Bridge.ProverX64V3Clmul.Code.Isa.ResultUnwrapFailed
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAllocErrorHandler
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAllocZeroed
import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustRealloc
import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
import Bridge.ProverX64V3Clmul.Code.Keccak.LanesFirstNonce

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 227 to 267: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 227 ProverX64V3Clmul.Isa.FieldKClosure04.code 1428896 sz227
#scan 228 ProverX64V3Clmul.Isa.FieldKClosure05.code 183328 sz228
#scan 229 ProverX64V3Clmul.Isa.FieldKFromIter.code 183712 sz229
#scan 230 ProverX64V3Clmul.Isa.FieldKVec.code 1428784 sz230
#scan 231 ProverX64V3Clmul.Isa.FieldKVec2.code 1426944 sz231
#scan 232 ProverX64V3Clmul.Isa.HashKeccakHash.code 1448064 sz232
#scan 233 ProverX64V3Clmul.Isa.IndexSliceIndexFail.code 48960 sz233
#scan 234 ProverX64V3Clmul.Isa.IntoIterDyingNext.code 1518528 sz234
#scan 235 ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code 182768 sz235
#scan 236 ProverX64V3Clmul.Isa.IsaOpGrowOne.code 47488 sz236
#scan 237 ProverX64V3Clmul.Isa.IsaRHintClosure0.code 45280 sz237
#scan 238 ProverX64V3Clmul.Isa.IsaRHintGrowOne.code 47600 sz238
#scan 239 ProverX64V3Clmul.Isa.IsaRHintHashMap.code 103088 sz239
#scan 240 ProverX64V3Clmul.Isa.IsaRHintInsert.code 112048 sz240
#scan 241 ProverX64V3Clmul.Isa.IsaRHintOption.code 102528 sz241
#scan 242 ProverX64V3Clmul.Isa.IsaRHintPushMut.code 112896 sz242
#scan 243 ProverX64V3Clmul.Isa.IsaRHintRHint.code 103472 sz243
#scan 244 ProverX64V3Clmul.Isa.IsaRHintVec.code 102752 sz244
#scan 245 ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code 1422240 sz245
#scan 246 ProverX64V3Clmul.Isa.MapIntoIter.code 1518416 sz246
#scan 247 ProverX64V3Clmul.Isa.OnceCall.code 98832 sz247
#scan 248 ProverX64V3Clmul.Isa.OptionUnwrapFailed.code 49312 sz248
#scan 249 ProverX64V3Clmul.Isa.ProgramGPow.code 182528 sz249
#scan 250 ProverX64V3Clmul.Isa.ProgramNew.code 171632 sz250
#scan 251 ProverX64V3Clmul.Isa.ProgramProgramProgram.code 103536 sz251
#scan 252 ProverX64V3Clmul.Isa.RandomRandomState.code 102032 sz252
#scan 253 ProverX64V3Clmul.Isa.RawVecCapacityOverflow.code 48256 sz253
#scan 254 ProverX64V3Clmul.Isa.RawVecGrowOne.code 47712 sz254
#scan 255 ProverX64V3Clmul.Isa.RawVecGrowOne2.code 100240 sz255
#scan 256 ProverX64V3Clmul.Isa.RawVecHandleError.code 48192 sz256
#scan 257 ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code 48400 sz257
#scan 258 ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code 99696 sz258
#scan 259 ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code 47824 sz259
#scan 260 ProverX64V3Clmul.Isa.ResultResult.code 1271760 sz260
#scan 261 ProverX64V3Clmul.Isa.ResultUnwrapFailed.code 49456 sz261
#scan 262 ProverX64V3Clmul.Isa.RustcRustAlloc.code 116208 sz262
#scan 263 ProverX64V3Clmul.Isa.RustcRustAllocErrorHandler.code 98384 sz263
#scan 264 ProverX64V3Clmul.Isa.RustcRustAllocZeroed.code 116448 sz264
#scan 265 ProverX64V3Clmul.Isa.RustcRustRealloc.code 116288 sz265
#scan 266 ProverX64V3Clmul.Keccak.Keccak256KeccakF.code 189056 sz266
#scan 267 ProverX64V3Clmul.Keccak.LanesFirstNonce.code 191184 sz267

end Wave0.Disc
