module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# The dispatches of the first messages in `prove_products_with` (x86-64): their code

Each site goes from the test of `POOL` to the clear of `IN_TASK`.

| site | from | to | job | vtable of `gkrVtables` |
|---|---|---|---|---|
| `vmsgSite` | 3535 | 3651 | a tree's message from its rows as groups | 3, `vertical::message` |
| `rmsSite` | 3851 | 3965 | a tree's message from its rows one by one | 1, `round_message_scalar` |
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

/-- The jumps of `vmsgSite`: `(directive, target)`. -/
def vmsgJt : List (Nat × Nat) :=
    [(3537, 4905), (3545, 4909), (3549, 4917), (3554, 8981), (3569, 9005), (3573, 4831), (3585, 3581), (3590, 3596), (3595, 3591), (3602, 4944), (3606, 4951), 
(3611, 9020), (3617, 3622), (3621, 5027), (3626, 4972), (3628, 3634), (3633, 5037), (3639, 4986), (3641, 3651), (3642, 9195), (4835, 4840), (4839, 3574), 
(4843, 4836), (4846, 4836), (4851, 4836), (4859, 4836), (4908, 3538), (4916, 3550), (4924, 3555), (4925, 8981), (4950, 3607), (4956, 3612), (4957, 9020), 
(4984, 3629), (4985, 3634), (4997, 3651), (4998, 9195), (5034, 3622), (5036, 3622), (5044, 3634), (5046, 3634)]

/-- The jumps of `rmsSite`. -/
def rmsJt : List (Nat × Nat) :=
    [(3853, 4926), (3860, 4929), (3864, 4936), (3869, 8994), (3885, 9013), (3889, 4860), (3899, 3895), (3904, 3910), (3909, 3905), (3916, 4958), (3920, 4965), 
(3925, 9030), (3931, 3936), (3935, 5047), (3940, 4999), (3942, 3948), (3947, 5057), (3953, 5013), (3956, 3965), (3957, 9199), (4864, 4869), (4868, 3890), 
(4872, 4865), (4875, 4865), (4880, 4865), (4887, 4865), (4928, 3854), (4935, 3865), (4942, 3870), (4943, 8994), (4964, 3921), (4970, 3926), (4971, 9030), 
(5011, 3943), (5012, 3948), (5025, 3965), (5026, 9199), (5054, 3936), (5056, 3936), (5064, 3948), (5066, 3948)]

/-- **The dispatch of `vertical::message`**: the pool in R15, the count of the tasks in R12, the environment at 992, the lock's address at 160. RBX goes through the frame's word 40, which the wait reads back, and
R14, the number of the threads, through 56. -/
def vmsgSite : SiteC where
  code := code
  jt := vmsgJt
  N := 3072
  tk := .r12
  kn := []
  start := 3535
  openI := 3565
  ret := 3578
  out := 18
  fin := 3651
  pR := .r15
  slots := [40]
  regs := [(.rbp, .kept), (.r13, .kept), (.rbx, .wsav 40 0), (.r14, .sav 56)]
  lk := none
  lslot := some 160
  frW := [(160, 8), (48, 4), (56, 8), (40, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.9"
  env := 992
  cert := ⟨3577, 4841, [.r14], [], [], [(".LGkrProveProductsWith_454", 3574), (".LGkrProveProductsWith_543", 4831), (".LGkrProveProductsWith_544", 4836), (".LGkrProveProductsWith_545", 4840), (".LGkrProveProductsWith_1099", 9005)]⟩
  pubX := [4905, 4909, 4917, 8981, 9005]
  relX := [4944, 4951, 9020, 5027, 4972, 5037, 4986, 9195]

/-- **The dispatch of `round_message_scalar`**: the pool in R15, the count of the tasks in the frame's word 128, the environment at 2128, the lock's address at 1440. R14 goes through the frame's word 464, and R15
comes back from 160. -/
def rmsSite : SiteC where
  code := code
  jt := rmsJt
  N := 3072
  tk := .r12
  tkO := some 128
  kn := []
  start := 3851
  openI := 3881
  ret := 3893
  out := 17
  fin := 3965
  pR := .r15
  slots := []
  regs := [(.rbp, .kept), (.r13, .kept), (.r14, .sav 464), (.r15, .rel 160)]
  lk := none
  lslot := some 1440
  frW := [(40, 4), (1440, 8), (464, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.7"
  env := 2128
  cert := ⟨3892, 4870, [.rbx], [], [], [(".LGkrProveProductsWith_500", 3890), (".LGkrProveProductsWith_549", 4860), (".LGkrProveProductsWith_550", 4865), (".LGkrProveProductsWith_551", 4869), (".LGkrProveProductsWith_1100", 9013)]⟩
  pubX := [4926, 4929, 4936, 8994, 9013]
  relX := [4958, 4965, 9030, 5047, 4999, 5057, 5013, 9199]

end

end ProverAsm.Bus.X64.Products.Two
