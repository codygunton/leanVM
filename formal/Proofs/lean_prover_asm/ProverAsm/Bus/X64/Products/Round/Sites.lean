module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# The dispatches of a round of `prove_products_with` (x86-64): their code

Each site goes from the test of `POOL` to the clear of `IN_TASK`.

| site | from | to | job | vtable of `gkrVtables` |
|---|---|---|---|---|
| `lastSite` | 5732 | 5890 | the last round: a tree's rows folded | 4, `fold_scalar` |
| `scalarSite` | 6788 | 6901 | a tree's rows folded, with its next message | 2, `fold_and_message_scalar` |
| `verticalSite` | 8018 | 8130 | the three trees' groups folded, with their next messages | 0, `vertical::fold` |
-/

namespace ProverAsm.Bus.X64.Products.Round.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

/-- The jumps of `lastSite`: `(directive, target)`. -/
def lastJt : List (Nat × Nat) :=
    [(5734, 6112), (5741, 6115), (5745, 6122), (5750, 9063), (5764, 9074), (5768, 6078), (5779, 5775), (5784, 5790), (5789, 5785), (5795, 6130), (5799, 6137), (5804, 9081), (5810,
    5815), (5814, 6168), (5819, 6144), (5821, 5827), (5826, 6176), (5831, 6156), (5833, 5890), (5834, 9241), (6082, 6087), (6086, 5769), (6090, 6083), (6093, 6083), (6098, 6083), (6105, 6083),
    (6108, 5638), (6111, 5725), (6114, 5735), (6121, 5746), (6128, 5751), (6129, 9063), (6136, 5800), (6142, 5805), (6143, 9081), (6154, 5822), (6155, 5827), (6166, 5890), (6167,
    9241), (6173, 5815), (6175, 5815), (6181, 5827), (6183, 5827), (6186, 6228), (6191, 9287)]

/-- The jumps of `scalarSite`. -/
def scalarJt : List (Nat × Nat) :=
    [(6790, 7112), (6797, 7116), (6801, 7124), (6806, 9141), (6821, 9153), (6825, 7075), (6837, 6833), (6842, 6848), (6847, 6843), (6854, 7133), (6858, 7142), (6863, 9161), (6869,
    6874), (6873, 7176), (6878, 7151), (6880, 6886), (6885, 7185), (6890, 7163), (6893, 6901), (6894, 9312), (7079, 7084), (7083, 6826), (7087, 7080), (7090, 7080), (7095, 7080),
    (7103, 7080), (7107, 6632), (7111, 6781), (7115, 6791), (7123, 6802), (7131, 6807), (7132, 9141), (7141, 6859), (7149, 6864), (7150, 9161), (7161, 6881), (7162, 6886), (7174,
    6901), (7175, 9312), (7182, 6874), (7184, 6874), (7190, 6886), (7192, 6886)]

/-- The jumps of `verticalSite`. -/
def verticalJt : List (Nat × Nat) :=
    [(8020, 8536), (8028, 8540), (8032, 8548), (8037, 9253), (8050, 9245), (8054, 8499), (8065, 8061), (8070, 8076), (8075, 8071), (8081, 8557), (8085, 8564), (8090, 9266), (8096,
    8101), (8100, 8591), (8105, 8571), (8107, 8113), (8112, 8597), (8118, 8581), (8120, 8130), (8121, 9324), (8124, 8130), (8503, 8508), (8507, 8055), (8511, 8504), (8514, 8504),
    (8519, 8504), (8527, 8504), (8531, 7692), (8535, 8011), (8539, 8021), (8547, 8033), (8555, 8038), (8556, 9253), (8563, 8086), (8569, 8091), (8570, 9266), (8579, 8108), (8580,
    8113), (8589, 8130), (8590, 9324), (8594, 8101), (8596, 8101), (8600, 8113), (8602, 8113)]

/-- **The dispatch of the last round's fold**: the pool in RBX, the count of the tasks in R12, the environment at 648. The window puts the lock's address into R14. -/
def lastSite : SiteC where
  code := code
  jt := lastJt
  N := 3072
  tk := .r12
  kn := []
  start := 5732
  openI := 5760
  ret := 5772
  out := 18
  fin := 5890
  pR := .rbx
  slots := []
  regs := [(.r13, .kept)]
  lk := none
  lslot := none
  frW := [(128, 4), (336, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.19"
  env := 648
  cert := ⟨5771, 6088, [.r12], [], [], [(".LGkrProveProductsWith_653", 5769), (".LGkrProveProductsWith_692", 6078), (".LGkrProveProductsWith_693", 6083), (".LGkrProveProductsWith_694", 6087), (".LGkrProveProductsWith_1107", 9074)]⟩
  pubX := [6112, 6115, 6122, 9063, 9074]
  relX := [6130, 6137, 9081, 6168, 6144, 6176, 6156, 9241]
  lkW := [.r14]

/-- **The dispatch of the fold with the next message**: the pool in R15, the count of the tasks in R12, the environment at 2312. RBX goes through the frame's word 512, and R15 comes back from 128. -/
def scalarSite : SiteC where
  code := code
  jt := scalarJt
  N := 3072
  tk := .r12
  kn := []
  start := 6788
  openI := 6817
  ret := 6830
  out := 18
  fin := 6901
  pR := .r15
  slots := [512]
  regs := [(.r13, .kept), (.rbx, .wsav 512 0), (.r15, .rel 128)]
  lk := none
  lslot := none
  frW := [(224, 4), (352, 8), (512, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.8"
  env := 2312
  cert := ⟨6829, 7085, [.r12], [], [], [(".LGkrProveProductsWith_799", 6826), (".LGkrProveProductsWith_831", 7075), (".LGkrProveProductsWith_832", 7080), (".LGkrProveProductsWith_833", 7084), (".LGkrProveProductsWith_1127", 9153)]⟩
  pubX := [7112, 7116, 7124, 9141, 9153]
  relX := [7133, 7142, 9161, 7176, 7151, 7185, 7163, 9312]

/-- **The dispatch of the vertical fold**: the pool in R15, the count of the tasks in R14, the environment at 1680, the lock's address at 48; R13 is the address of the workers' slots. -/
def verticalSite : SiteC where
  code := code
  jt := verticalJt
  N := 3072
  tk := .r14
  kn := []
  start := 8018
  openI := 8046
  ret := 8059
  out := 17
  fin := 8130
  pR := .r15
  slots := []
  regs := [(.rbp, .kept), (.r13, .kept)]
  lk := none
  lslot := some 48
  frW := [(48, 8), (40, 4)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.2"
  env := 1680
  cert := ⟨8058, 8509, [.rbx], [], [], [(".LGkrProveProductsWith_952", 8055), (".LGkrProveProductsWith_1009", 8499), (".LGkrProveProductsWith_1010", 8504), (".LGkrProveProductsWith_1011", 8508), (".LGkrProveProductsWith_1147", 9245)]⟩
  pubX := [8536, 8540, 8548, 9253, 9245]
  relX := [8557, 8564, 9266, 8591, 8571, 8597, 8581, 9324]

end

end ProverAsm.Bus.X64.Products.Round.Disp
