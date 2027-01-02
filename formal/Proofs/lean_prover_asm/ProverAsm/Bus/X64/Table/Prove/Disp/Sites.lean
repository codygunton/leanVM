module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
import ProverAsm.Heavy

/-!
# The two dispatches inlined in `table_sumcheck::prove` (x86-64): their code

`foldSite`: `fold_and_message`'s dispatch, from the test of `POOL` at 4224 to the clear of `IN_TASK` at 4346. The pool is in RCX where the site opens `Pool::entry`, and in RBX at the call of `drain`; the
frame's word 256 holds it in between, and in the release. `evalsSite`: the dispatch of the final values, from 5147 to 5258; the count of the tasks is the frame's word 256.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.TableSumcheckProve (code)

@[expose] public section

/-- The jumps from 3445 to 4700, the loop that binds the challenge: `(directive, target)`. -/
def bindJt : List (Nat × Nat) :=
    [(3498, 4697), (3506, 3445), (3552, 3495), (3556, 3559), (3558, 3562), (3570, 5609), (3574, 3785), (3576, 3853), (3585, 3782), (3781, 3607), (3784,
    4135), (3804, 5621), (3809, 5624), (3811, 5627), (3848, 4052), (3852, 4056), (3857, 4133), (3955, 5641), (4009, 3953), (4042, 3879), (4051, 4135),
    (4062, 4068), (4067, 4073), (4081, 4087), (4086, 4092), (4108, 4609), (4115, 5059), (4120, 4145), (4130, 4150), (4132, 4152), (4144, 4560), (4149,
    4160), (4159, 5061), (4162, 4201), (4171, 4174), (4173, 4191), (4188, 4180), (4190, 4201), (4200, 4196), (4212, 5648), (4216, 4613), (4219, 4338),
    (4223, 4338), (4226, 4617), (4234, 4621), (4240, 4626), (4247, 5661), (4259, 5674), (4264, 4578), (4277, 4273), (4282, 4289), (4288, 4284), (4295,
    4632), (4301, 4638), (4308, 5682), (4313, 4318), (4317, 4672), (4322, 4644), (4324, 4330), (4329, 4685), (4334, 4658), (4336, 4346), (4337, 5819),
    (4340, 4346), (4350, 4567), (4380, 4386), (4385, 4451), (4388, 4382), (4450, 4382), (4474, 4489), (4492, 4494), (4566, 3495), (4576, 4475), (4577,
    4489), (4583, 4589), (4588, 4265), (4592, 4585), (4595, 4585), (4600, 4585), (4608, 4585), (4612, 4109), (4616, 4217), (4620, 4227), (4625, 4235),
    (4631, 4242), (4637, 4296), (4643, 4303), (4656, 4325), (4657, 4330), (4670, 4346), (4671, 5819), (4681, 4318), (4684, 4318), (4692, 4330), (4695,
    4330)]

/-- The jumps from 5090 to 5480, a table's values. -/
def evalsJt : List (Nat × Nat) :=
    [(5094, 5655), (5108, 5515), (5110, 5120), (5114, 5827), (5119, 5123), (5134, 5692), (5138, 5430), (5142, 5264), (5146, 5264), (5149, 5433), (5157,
    5436), (5161, 5443), (5166, 5698), (5182, 5709), (5186, 5360), (5198, 5194), (5204, 5211), (5210, 5206), (5217, 5451), (5221, 5459), (5226, 5716),
    (5232, 5237), (5236, 5494), (5241, 5467), (5243, 5249), (5248, 5505), (5254, 5480), (5257, 5840), (5261, 5392), (5263, 5302), (5266, 5389), (5278,
    5810), (5297, 5274), (5309, 5603), (5315, 5323), (5326, 5589), (5337, 5353), (5351, 5307), (5352, 5392), (5359, 5338), (5364, 5370), (5369, 5187),
    (5373, 5366), (5376, 5366), (5381, 5366), (5388, 5366), (5395, 5408), (5401, 5835), (5407, 5410), (5428, 5090), (5429, 5586), (5432, 5139), (5435,
    5150), (5442, 5162), (5449, 5167), (5450, 5698), (5458, 5222), (5465, 5227), (5466, 5716), (5478, 5244), (5479, 5249)]

/-- **The dispatch of the job that folds**: the pool in RCX, then in the frame's word 256 and in RBX; the slots in R14; the count of the tasks in R13, the environment at 688. -/
def foldSite : SiteC where
  code := code
  jt := bindJt
  N := 3840
  tk := .r13
  kn := []
  start := 4224
  openI := 4255
  ret := 4270
  out := 19
  fin := 4346
  pR := .rbx
  slots := [256]
  regs := [(.rbp, .kept), (.r14, .kept), (.r12, .sav 1312), (.r15, .via .r12)]
  lk := none
  lslot := none
  frW := [(256, 8), (224, 8), (576, 4), (1312, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.11"
  env := 688
  cert := ⟨4269, 4590, [.rbx], [256], [], [(".LTableSumcheckProve_462", 4265), (".LTableSumcheckProve_492", 4578), (".LTableSumcheckProve_493", 4585),
    (".LTableSumcheckProve_494", 4589), (".LTableSumcheckProve_646", 5674)]⟩
  pubX := [4617, 4621, 4626, 5661, 5674]
  relX := [4632, 4638, 4644, 4658, 4672, 4685, 5682, 5819]
  pO := .rcx
  pslot := some 256

/-- **The dispatch of the job that evaluates the columns**: the pool in R14; the count of the tasks in the frame's word 256, the environment at 1488. -/
def evalsSite : SiteC where
  code := code
  jt := evalsJt
  N := 3840
  tk := .rax
  kn := []
  start := 5147
  openI := 5178
  ret := 5190
  out := 21
  fin := 5258
  pR := .r14
  slots := [632, 192]
  regs := [(.rbp, .kept), (.r13, .kept), (.rbx, .wait 0), (.r12, .wsav 192 1), (.r15, .rel 480), (.rax, .rel 32)]
  lk := none
  lslot := some 384
  frW := [(384, 8), (1312, 4), (192, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.15"
  env := 1488
  cert := ⟨5189, 5371, [.r12], [], [], [(".LTableSumcheckProve_558", 5187), (".LTableSumcheckProve_590", 5360), (".LTableSumcheckProve_591", 5366),
    (".LTableSumcheckProve_592", 5370), (".LTableSumcheckProve_650", 5709)]⟩
  pubX := [5433, 5436, 5443, 5698, 5709]
  relX := [5451, 5459, 5467, 5480, 5494, 5505, 5716, 5840]
  tkO := some 256

end

end ProverAsm.Bus.X64.Table.Prove.Disp
