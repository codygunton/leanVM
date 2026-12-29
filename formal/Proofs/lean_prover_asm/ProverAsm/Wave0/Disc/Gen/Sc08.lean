import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment
import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceDrowGrowOne2
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceKrowPushMut
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsClosure03
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsRows
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsShim
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsShim2
import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsShim3
import Bridge.ProverX64V3Clmul.Code.Execute.TraceSrowGrowOne
import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace
import Bridge.ProverX64V3Clmul.Code.Execute.TraceTraceTrace2
import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldBitFold
import Bridge.ProverX64V3Clmul.Code.Field.BitFoldBitFoldVec
import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64GrowOne
import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec
import Bridge.ProverX64V3Clmul.Code.Field.Gf264F64Vec2
import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Enumerate
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192F192
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Fmt
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne2
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192GrowOne3
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut2
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec2
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec4
import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec5
import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTable
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqTableSerial
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
import Bridge.ProverX64V3Clmul.Code.Field.PrimitivesLog2StrictUsize
import Bridge.ProverX64V3Clmul.Code.Isa.AllocHandleAllocError
import Bridge.ProverX64V3Clmul.Code.Isa.AllocRustOom
import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure02
import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 169 to 226: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 169 ProverX64V3Clmul.Execute.SegmentsSegment2.code 922912 sz169
#scan 170 ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code 869248 sz170
#scan 171 ProverX64V3Clmul.Execute.StreamPop.code 923808 sz171
#scan 172 ProverX64V3Clmul.Execute.TraceDrowGrowOne.code 74512 sz172
#scan 173 ProverX64V3Clmul.Execute.TraceDrowGrowOne2.code 74624 sz173
#scan 174 ProverX64V3Clmul.Execute.TraceKrowGrowOne.code 74848 sz174
#scan 175 ProverX64V3Clmul.Execute.TraceKrowPushMut.code 922816 sz175
#scan 176 ProverX64V3Clmul.Execute.TraceRowSetRowSet.code 837264 sz176
#scan 177 ProverX64V3Clmul.Execute.TraceRowsClosure0.code 867376 sz177
#scan 178 ProverX64V3Clmul.Execute.TraceRowsClosure02.code 866640 sz178
#scan 179 ProverX64V3Clmul.Execute.TraceRowsClosure03.code 867968 sz179
#scan 180 ProverX64V3Clmul.Execute.TraceRowsRows.code 928208 sz180
#scan 181 ProverX64V3Clmul.Execute.TraceRowsShim.code 867056 sz181
#scan 182 ProverX64V3Clmul.Execute.TraceRowsShim2.code 866208 sz182
#scan 183 ProverX64V3Clmul.Execute.TraceRowsShim3.code 867696 sz183
#scan 184 ProverX64V3Clmul.Execute.TraceSrowGrowOne.code 74400 sz184
#scan 185 ProverX64V3Clmul.Execute.TraceTraceTrace.code 483504 sz185
#scan 186 ProverX64V3Clmul.Execute.TraceTraceTrace2.code 103920 sz186
#scan 187 ProverX64V3Clmul.Field.BitFoldBitFoldBitFold.code 1131488 sz187
#scan 188 ProverX64V3Clmul.Field.BitFoldBitFoldVec.code 250144 sz188
#scan 189 ProverX64V3Clmul.Field.BitFoldNew.code 1228992 sz189
#scan 190 ProverX64V3Clmul.Field.F64Inv.code 1230352 sz190
#scan 191 ProverX64V3Clmul.Field.FieldPowers.code 1244032 sz191
#scan 192 ProverX64V3Clmul.Field.Gf264F64GrowOne.code 77600 sz192
#scan 193 ProverX64V3Clmul.Field.Gf264F64Vec.code 486864 sz193
#scan 194 ProverX64V3Clmul.Field.Gf264F64Vec2.code 551232 sz194
#scan 195 ProverX64V3Clmul.Field.Gf264Frobenius.code 1231440 sz195
#scan 196 ProverX64V3Clmul.Field.Gf264x3F192Enumerate.code 584640 sz196
#scan 197 ProverX64V3Clmul.Field.Gf264x3F192F192.code 57552 sz197
#scan 198 ProverX64V3Clmul.Field.Gf264x3F192Fmt.code 409936 sz198
#scan 199 ProverX64V3Clmul.Field.Gf264x3F192GrowOne.code 50928 sz199
#scan 200 ProverX64V3Clmul.Field.Gf264x3F192GrowOne2.code 47376 sz200
#scan 201 ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.code 78800 sz201
#scan 202 ProverX64V3Clmul.Field.Gf264x3F192PushMut.code 112800 sz202
#scan 203 ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code 112992 sz203
#scan 204 ProverX64V3Clmul.Field.Gf264x3F192Vec.code 102640 sz204
#scan 205 ProverX64V3Clmul.Field.Gf264x3F192Vec2.code 396976 sz205
#scan 206 ProverX64V3Clmul.Field.Gf264x3F192Vec3.code 643264 sz206
#scan 207 ProverX64V3Clmul.Field.Gf264x3F192Vec4.code 102848 sz207
#scan 208 ProverX64V3Clmul.Field.Gf264x3F192Vec5.code 104592 sz208
#scan 209 ProverX64V3Clmul.Field.MleEvalParClosure0.code 1239392 sz209
#scan 210 ProverX64V3Clmul.Field.MultilinearEqEval.code 1243680 sz210
#scan 211 ProverX64V3Clmul.Field.MultilinearEqTable.code 1236800 sz211
#scan 212 ProverX64V3Clmul.Field.MultilinearEqTableSerial.code 1243520 sz212
#scan 213 ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code 1240240 sz213
#scan 214 ProverX64V3Clmul.Field.MultilinearFillEqTable.code 1236960 sz214
#scan 215 ProverX64V3Clmul.Field.MultilinearFoldLadder.code 1242928 sz215
#scan 216 ProverX64V3Clmul.Field.MultilinearMleEval.code 1234928 sz216
#scan 217 ProverX64V3Clmul.Field.MultilinearMleEvalPar.code 1232192 sz217
#scan 218 ProverX64V3Clmul.Field.MultilinearPackedEq.code 1236336 sz218
#scan 219 ProverX64V3Clmul.Field.PrimitivesLog2StrictUsize.code 1228912 sz219
#scan 220 ProverX64V3Clmul.Isa.AllocHandleAllocError.code 48224 sz220
#scan 221 ProverX64V3Clmul.Isa.AllocRustOom.code 98416 sz221
#scan 222 ProverX64V3Clmul.Isa.ConvertsFromUtf8.code 126208 sz222
#scan 223 ProverX64V3Clmul.Isa.ErrorError.code 99344 sz223
#scan 224 ProverX64V3Clmul.Isa.FieldKClosure0.code 50784 sz224
#scan 225 ProverX64V3Clmul.Isa.FieldKClosure02.code 1431168 sz225
#scan 226 ProverX64V3Clmul.Isa.FieldKClosure03.code 1427232 sz226

end Wave0.Disc
