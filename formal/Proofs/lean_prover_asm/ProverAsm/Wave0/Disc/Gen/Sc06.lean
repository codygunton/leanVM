import ProverAsm.Wave0.Disc.ScanCert
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Closure03
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteOnceClosure3Vec
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanPlan
import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunRun
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunVec2
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Closure0
import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Shim
import Bridge.ProverX64V3Clmul.Code.Execute.GPowExtend
import Bridge.ProverX64V3Clmul.Code.Execute.GPowFind
import Bridge.ProverX64V3Clmul.Code.Execute.GPowLogMiss
import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
import Bridge.ProverX64V3Clmul.Code.Execute.HintsBoundedDlog
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowShim
import Bridge.ProverX64V3Clmul.Code.Execute.HintsIndexIndex
import Bridge.ProverX64V3Clmul.Code.Execute.IndexInsert
import Bridge.ProverX64V3Clmul.Code.Execute.IndexNew
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakKeccakInput
import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
import Bridge.ProverX64V3Clmul.Code.Execute.MemClosure20
import Bridge.ProverX64V3Clmul.Code.Execute.MemConflict
import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
import Bridge.ProverX64V3Clmul.Code.Execute.MemLink
import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread
import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend

/-! Written by `w0-discover/gen.py`; do not edit. The scans of the functions 117 to 159: the image and the code alone. -/

namespace Wave0.Disc

open Wave0.Cert

#scan 117 ProverX64V3Clmul.Execute.ExecuteMem2.code 930688 sz117
#scan 118 ProverX64V3Clmul.Execute.ExecuteMemMem.code 838976 sz118
#scan 119 ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure0.code 420960 sz119
#scan 120 ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure02.code 416976 sz120
#scan 121 ProverX64V3Clmul.Execute.ExecuteOnceClosure3Closure03.code 418640 sz121
#scan 122 ProverX64V3Clmul.Execute.ExecuteOnceClosure3Vec.code 416688 sz122
#scan 123 ProverX64V3Clmul.Execute.ExecutePlanClosure0.code 768400 sz123
#scan 124 ProverX64V3Clmul.Execute.ExecutePlanNext.code 931824 sz124
#scan 125 ProverX64V3Clmul.Execute.ExecutePlanPlan.code 839376 sz125
#scan 126 ProverX64V3Clmul.Execute.ExecutePlanShim.code 932880 sz126
#scan 127 ProverX64V3Clmul.Execute.ExecuteRunClosure0.code 840592 sz127
#scan 128 ProverX64V3Clmul.Execute.ExecuteRunClosure02.code 846656 sz128
#scan 129 ProverX64V3Clmul.Execute.ExecuteRunRun.code 919232 sz129
#scan 130 ProverX64V3Clmul.Execute.ExecuteRunShim.code 930656 sz130
#scan 131 ProverX64V3Clmul.Execute.ExecuteRunShim2.code 869216 sz131
#scan 132 ProverX64V3Clmul.Execute.ExecuteRunVec.code 843984 sz132
#scan 133 ProverX64V3Clmul.Execute.ExecuteRunVec2.code 844096 sz133
#scan 134 ProverX64V3Clmul.Execute.ExecuteWalkNext.code 931088 sz134
#scan 135 ProverX64V3Clmul.Execute.FinishClosure2Closure0.code 868752 sz135
#scan 136 ProverX64V3Clmul.Execute.FinishClosure2Shim.code 868256 sz136
#scan 137 ProverX64V3Clmul.Execute.GPowExtend.code 72496 sz137
#scan 138 ProverX64V3Clmul.Execute.GPowFind.code 920256 sz138
#scan 139 ProverX64V3Clmul.Execute.GPowLogMiss.code 75040 sz139
#scan 140 ProverX64V3Clmul.Execute.GPowNew.code 769936 sz140
#scan 141 ProverX64V3Clmul.Execute.HintsBoundedDlog.code 924400 sz141
#scan 142 ProverX64V3Clmul.Execute.HintsGPowClosure0.code 74960 sz142
#scan 143 ProverX64V3Clmul.Execute.HintsGPowClosure02.code 929056 sz143
#scan 144 ProverX64V3Clmul.Execute.HintsGPowGPow.code 838880 sz144
#scan 145 ProverX64V3Clmul.Execute.HintsGPowShim.code 928320 sz145
#scan 146 ProverX64V3Clmul.Execute.HintsIndexIndex.code 931776 sz146
#scan 147 ProverX64V3Clmul.Execute.IndexInsert.code 929792 sz147
#scan 148 ProverX64V3Clmul.Execute.IndexNew.code 931328 sz148
#scan 149 ProverX64V3Clmul.Execute.KeccakKeccakInput.code 185936 sz149
#scan 150 ProverX64V3Clmul.Execute.KeccakPlaceValue.code 184272 sz150
#scan 151 ProverX64V3Clmul.Execute.MemClosure20.code 75408 sz151
#scan 152 ProverX64V3Clmul.Execute.MemConflict.code 71088 sz152
#scan 153 ProverX64V3Clmul.Execute.MemGrow.code 70928 sz153
#scan 154 ProverX64V3Clmul.Execute.MemLink.code 845520 sz154
#scan 155 ProverX64V3Clmul.Execute.MemSpread.code 71264 sz155
#scan 156 ProverX64V3Clmul.Execute.MemoryWord.code 932912 sz156
#scan 157 ProverX64V3Clmul.Execute.PredictionArgs.code 844208 sz157
#scan 158 ProverX64V3Clmul.Execute.PredictionOwn.code 839808 sz158
#scan 159 ProverX64V3Clmul.Execute.RowSetAppend.code 848112 sz159

end Wave0.Disc
