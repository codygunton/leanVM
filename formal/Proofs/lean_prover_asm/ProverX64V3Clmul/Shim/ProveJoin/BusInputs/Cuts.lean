module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Cuts
import ProverAsm.Heavy

/-!
# From the commitment to the bus: the templates of the walks

The stretch 3748 to 4853 makes the three sides' owners, the tables' spans and the columns' slices. The verifier's `tables()` gives six tables, so the numbers of blocks are known for each table `t` (`nB`, `nC`, `nS`), and
a walk unrolls the loops that fill a list. Region `0` is the frame, as in `BusTables/Cuts.lean`; the other regions' bases are ghosts from 40 on.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

/-- The jumps of the stretch: each one's directive and its target's. -/
def jt : List (Nat × Nat) := [(3757, 7235), (3770, 7858), (3798, 4218), (3805, 4223), (3822, 3831), (3824, 3924), (3826, 3844), (3830, 3906), (3843, 3827), (3846, 3849), (3848, 3883), (3878, 3867),
  (3880, 3921), (3882, 3906), (3903, 3898), (3905, 3921), (3919, 3914), (3930, 3940), (3932, 4033), (3935, 3953), (3939, 4016), (3952, 3936), (3955, 3958), (3957, 3992), (3987, 3976), (3989, 4031),
  (3991, 4016), (4012, 4007), (4015, 4033), (4029, 4024), (4038, 4088), (4047, 4064), (4063, 4069), (4066, 4049), (4068, 4058), (4074, 4115), (4079, 4200), (4083, 4129), (4087, 4184), (4096, 4100),
  (4102, 4106), (4113, 3801), (4114, 4221), (4128, 4084), (4131, 4134), (4133, 4162), (4157, 4146), (4159, 4198), (4161, 4184), (4180, 4175), (4183, 4200), (4196, 4191), (4205, 4211), (4210, 4093),
  (4213, 4207), (4217, 4207), (4220, 4223), (4231, 4234), (4258, 4263), (4262, 8023), (4267, 4278), (4273, 4281), (4277, 4260), (4287, 7377), (4290, 4299), (4306, 7388), (4308, 4317), (4322, 7400),
  (4324, 4333), (4338, 4341), (4343, 4346), (4349, 4352), (4360, 4376), (4365, 4381), (4373, 4384), (4375, 4506), (4380, 4419), (4388, 4401), (4400, 4417), (4403, 4414), (4406, 4389), (4409, 7606),
  (4413, 4391), (4416, 4419), (4426, 4443), (4433, 4447), (4440, 4450), (4442, 4506), (4446, 4485), (4453, 4465), (4464, 4482), (4467, 4478), (4470, 4454), (4473, 7610), (4477, 4456), (4481, 4485),
  (4490, 4511), (4497, 4516), (4504, 4519), (4510, 8023), (4515, 4549), (4522, 4534), (4533, 4547), (4536, 4549), (4539, 4523), (4542, 7614), (4546, 4525), (4563, 4566), (4571, 7874), (4588, 7879),
  (4591, 7409), (4600, 7886), (4613, 4625), (4624, 4661), (4627, 4640), (4630, 4614), (4634, 6835), (4638, 4658), (4639, 6817), (4642, 4647), (4645, 4628), (4646, 4649), (4654, 6830), (4657, 6814),
  (4660, 4617), (4668, 4748), (4682, 4725), (4692, 4701), (4697, 4701), (4700, 4725), (4724, 4712), (4740, 7537), (4747, 4737), (4751, 4831), (4765, 4808), (4775, 4784), (4780, 4784), (4783, 4808),
  (4807, 4795), (4823, 7537), (4830, 4820), (7415, 8023), (7418, 7435)]

/-! ## The tables' numbers -/

/-- The blocks that table `t` adds to the push side, and to the pull side. -/
def nB (t : Nat) : Nat := [5, 5, 3, 5, 6, 32].getD t 0
/-- The blocks that it adds to the count side: its columns with a name from `cnt`. -/
def nC (t : Nat) : Nat := [4, 4, 2, 4, 4, 31].getD t 0
/-- Its columns. -/
def nS (t : Nat) : Nat := [15, 15, 8, 15, 14, 137].getD t 0
/-- The blocks of the push side before table `t`; the framework has three. -/
def aB (t : Nat) : Nat := [3, 8, 13, 16, 21, 27, 59].getD t 0
/-- The blocks of the count side before table `t`. -/
def aC (t : Nat) : Nat := [0, 4, 8, 10, 14, 18, 49].getD t 0

/-- The slot of `l` in the GOT, as region `r`. -/
abbrev got (r : Nat) (l : Label) : Write := ⟨r, 0, 8, .label l⟩
abbrev L (n : Nat) : Sym := .lit n

/-! ## The first two lists, and the call of `tables` -/

abbrev cAl1 : Cut2 := tm 3748 3756 [(.rbp, .var 18)] [fw 1912 (L 59), fw 1936 (L 59), fw 1960 (L 49), got 1 "malloc"] [(40, 8)] [1] [(gotLabel "malloc", 1)]
abbrev cNul1 : Cut2 := tm 3756 7239 [(.rbp, .var 18), (.rbx, L 59), (.rax, .var 19)] []
abbrev cAl2 : Cut2 := tm 3758 3769 [(.rbp, .var 18), (.rbx, L 59), (.rax, .ptr 1 0)] [got 2 "malloc"] [(40, 48), (41, 8)] [2] [(gotLabel "malloc", 2)]
abbrev cNul2 : Cut2 := tm 3769 7862 [(.r13, .var 20), (.rbx, L 59), (.rax, .var 19)] []
abbrev cTabs : Cut2 := tm 3771 3784 [(.r13, .ptr 2 0), (.rbx, L 59), (.rax, .ptr 1 0)] (rws 2 0 20 6) [(40, 48), (41, 48)] [2]
abbrev cIter : Cut2 := tm 3784 0 [(.r13, .var 20), (.rbx, L 59)] [fw 480 (.var 21), fw 488 (.ptr 1 0), fw 496 (L 6)] [(40, 624)]

/-! ## A table: the push and the pull side -/

/-- The thirteen words of table `t`, at offset `o` of region `r`: ghosts from 23, but the lengths and the opcode. -/
abbrev tabW (r o t : Nat) : List Write := [⟨r, o, 8, .var 23⟩, ⟨r, o + 8, 8, .var 24⟩, ⟨r, o + 16, 8, L (nS t)⟩, ⟨r, o + 24, 8, .var 26⟩, ⟨r, o + 32, 8, .var 27⟩, ⟨r, o + 40, 8, .var 28⟩, ⟨r, o + 48, 8, .var 29⟩,
  ⟨r, o + 56, 8, .var 30⟩, ⟨r, o + 64, 8, L (nB t)⟩, ⟨r, o + 72, 8, .var 32⟩, ⟨r, o + 80, 8, .var 33⟩, ⟨r, o + 88, 8, L (nB t)⟩, ⟨r, o + 96, 8, L t⟩]

abbrev cHead (t : Nat) : Cut2 := tm 3801 3839 [(.rax, .ptr 1 (104 * t : Nat)), (.r13, .var 20), (.rbp, L (aB t)), (.r14, L (aB t)), (.r12, .var 21)] (fw 1264 (.var 22) :: tabW 1 (104 * t) t) [(40, 624)] [1]
abbrev cPush (t : Nat) : Cut2 := tm 3823 0 [(.rbx, L (nB t)), (.r10, L (t + 2)), (.r13, .ptr 1 0), (.rbp, L (aB t))] [fw 1728 (L (aB t))] [(40, 16 * (aB t + nB t))]
abbrev cPushG (t : Nat) : Cut2 := tm 3839 0 [(.rbx, L (nB t)), (.r14, L (t + 2))] [fw 1272 (.ptr 1 0), fw 1280 (L (aB t)), fw 1728 (L (aB t))] [(40, 16 * (aB t + nB t))]
abbrev cMid (t : Nat) : Cut2 := tm 3924 3948 [(.r10, L (t + 2)), (.r13, .var 20), (.rbp, L (aB (t + 1))), (.r14, L (aB t))] [fw 568 (L (nB t)), fw 1712 (.var 22)]
abbrev cPull (t : Nat) : Cut2 := tm 3931 0 [(.rbx, L (nB t)), (.r10, L (t + 2)), (.r13, .var 20), (.rbp, L (aB (t + 1))), (.r14, L (aB t))] [fw 1720 (.ptr 1 0)] [(40, 16 * (aB t + nB t))]
abbrev cPullG (t : Nat) : Cut2 := tm 3948 0 [(.rbx, L (nB t)), (.r15, L (t + 2)), (.r13, .var 20), (.rbp, L (aB (t + 1)))] [fw 1720 (.ptr 1 0), fw 1728 (L (aB t))] [(40, 16 * (aB t + nB t))]

/-! ## A table: the count side -/

abbrev cNames (t : Nat) : Cut2 := tm 4033 0 [(.r10, L (t + 2)), (.r13, .var 20), (.rbp, L (aB (t + 1))), (.r14, L (aB (t + 1)))] [fw 488 (.var 24), fw 496 (L (nS t))]
/-- One name: region 1 is its `String`. -/
abbrev cName : Cut2 := tm 4064 4055 [(.r12, .var 20), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23), (.r14, .var 24), (.rbp, .ptr 1 16)] [⟨1, 8, 8, .var 25⟩, ⟨1, 16, 8, .var 26⟩, got 2 "bcmp"] [(40, 24), (41, 8)] [1, 2]
  [(gotLabel "bcmp", 2)]
abbrev cNamed : Cut2 := tm 4055 0 [(.r12, .var 20), (.r13, .var 21), (.r15, .var 22), (.rbx, .var 23), (.r14, .var 24), (.rbp, .var 25), (.rax, .var 26)] []
abbrev cCnt (t : Nat) : Cut2 := tm 4069 4121 [(.r12, .var 20), (.r13, L (aB (t + 1))), (.r15, L (nS t)), (.rbx, L (nC t))] [fw 320 (.var 21), fw 336 (L (aC t)), got 1 "free"] [(40, 8)] [1] [(gotLabel "free", 1)]
abbrev cCount (t : Nat) : Cut2 := tm 4080 0 [(.r13, .var 20), (.rbp, L (aB (t + 1))), (.r15, L (nS t)), (.r14, .label "free"), (.rsi, L (aC t)), (.rbx, L (nC t))] [fw 120 (L (t + 2)), fw 328 (.ptr 1 0)] [(40, 16 * (aC t + nC t))]
abbrev cCountG (t : Nat) : Cut2 := tm 4121 0 [(.r12, .var 20), (.r13, L (aB (t + 1))), (.r15, L (nS t)), (.rbx, L (nC t))] [fw 120 (L (t + 2)), fw 328 (.ptr 1 0), fw 336 (L (aC t)), got 2 "free"]
  [(40, 16 * (aC t + nC t)), (41, 8)] [2] [(gotLabel "free", 2)]

/-! ## A table: its drop -/

abbrev keepD : List (Reg64 × Sym) := [(.r14, .label "free"), (.r13, .var 20), (.rbp, .var 21)]
abbrev cDrop (t : Nat) : Cut2 := tm 4200 0 (keepD ++ [(.r15, L (nS t)), (.rsi, L (aC (t + 1)))]) [fw 192 (.var 24), fw 96 (.var 22)]
/-- One name's buffer. -/
abbrev cFree1 : Cut2 := tm 4211 4217 (keepD ++ [(.r12, .var 22), (.r15, .var 23), (.rbx, .ptr 1 8)]) [⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩] [(40, 24)] [1]
abbrev cFreed1 : Cut2 := tm 4217 0 (keepD ++ [(.r12, .var 22), (.r15, .var 23), (.rbx, .var 24)]) []
abbrev cCols : Cut2 := tm 4093 4100 (keepD ++ [(.r12, .var 22)]) [fw 160 (.var 23), fw 192 (.var 24), fw 112 (.var 25)]
abbrev cPads : Cut2 := tm 4100 4106 (keepD ++ [(.r12, .var 22), (.rbx, .var 25)]) [fw 504 (.var 26), fw 512 (.var 27)]
abbrev cFlush : Cut2 := tm 4106 4110 [(.r13, .var 20), (.rbp, .var 21), (.r12, .var 22), (.rbx, .var 25)] []
abbrev cNext (t : Nat) : Cut2 := tm 4110 0 [(.r13, .var 20), (.rbp, L (aB (t + 1))), (.r12, .var 22), (.rbx, .ptr 1 (104 * (t + 1) : Nat))] [fw 104 (.ptr 1 624), fw 144 (L (aB (t + 1)))] [(40, 624)]

/-! ## The three sides in one list -/

abbrev sides : List (Reg64 × Sym) := [(.rbp, L 59), (.r14, L 59)]
abbrev cRest : Cut2 := tm 4221 4230 (sides ++ [(.r12, .var 22)]) [fw 104 (.var 18)]
abbrev cBuf : Cut2 := tm 4230 4234 (sides ++ [(.r12, .var 22)]) [fw 80 (.var 23), got 1 "free"] [(40, 8)] [1] [(gotLabel "free", 1)]
abbrev cAll : Cut2 := tm 4234 4271 sides [fw 1264 (.var 18), fw 1272 (.var 19), fw 1712 (.var 20), fw 1720 (.var 21), fw 320 (.var 22), fw 328 (.var 23), fw 336 (L 49), fw 920 (L 9223372036854775800), got 1 "malloc"]
  [(40, 8)] [1] [(gotLabel "malloc", 1)]
/-- The refused buffer of all sources. -/
abbrev cErr : Cut2 := tm 4260 4262 [(.rdi, L 8)] []
/-- The three sources: the capacities at 160, 112 and 192, the buffers at 96, 104 and 120. -/
abbrev srcW : List Write := [fw 160 (.var 18), fw 96 (.var 19), fw 112 (.var 20), fw 104 (.var 21), fw 192 (.var 22), fw 120 (.var 23), fw 144 (L 59)]
abbrev cCpy1 : Cut2 := tm 4271 4299 [(.rbp, L 59), (.rbx, L 49), (.r12, L 2672), (.r15, L 167), (.rax, .var 24)] (srcW ++ [got 1 "memcpy"]) [(40, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev cCpy2 : Cut2 := tm 4299 4317 [(.rbx, L 49), (.r12, L 0), (.r14, L 59), (.r15, L 167), (.r13, .var 24)] (srcW ++ [got 1 "memcpy"]) [(40, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev cCpy3 : Cut2 := tm 4317 4333 [(.rbx, L 49), (.r12, L 59), (.r14, L 59), (.r15, L 167), (.r13, .var 24)] (srcW ++ [got 1 "memcpy"]) [(40, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev cFr1 : Cut2 := tm 4333 4341 [(.rbx, L 49), (.r12, L 118)] ([fw 480 (L 167), fw 488 (.var 24), fw 160 (.var 18), fw 96 (.var 19), got 1 "free"]) [(40, 8)] [1] [(gotLabel "free", 1)]
abbrev cFr2 : Cut2 := tm 4341 4346 [(.rbx, L 49), (.r12, L 118), (.r14, .var 24)] ([fw 112 (.var 20), fw 104 (.var 21), got 1 "free"]) [(40, 8)] [1] [(gotLabel "free", 1)]
abbrev cFr3 : Cut2 := tm 4346 4352 [(.rbx, L 49), (.r12, L 118), (.r14, .var 24)] ([fw 192 (.var 22), fw 120 (.var 23), got 1 "free"]) [(40, 8)] [1] [(gotLabel "free", 1)]

/-! ## The owners of each side: `s` is the side -/

/-- Region 1 is the list of all sources, 167 pairs. -/
abbrev cOwn1 : Cut2 := tm 4352 4371 [(.r12, L 167), (.r14, .ptr 1 0)] [fw 72 (L 59)] [(40, 2672)] [1]
abbrev cOwn1' : Cut2 := tm 4371 4510 [(.rax, .var 18), (.rbx, L 1416), (.r15, L 59), (.r12, L 167), (.r14, .var 19), (.rbp, L 2672), (.r13, .var 20)] [fw 72 (L 59)]
/-- One block of the push side, with the source `v`: region 1 its owner, region 2 its pair. -/
abbrev basesL : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222"
abbrev baseW (r : Nat) : List Write := [⟨r, 0, 8, L 6⟩, ⟨r, 8, 8, L 21⟩, ⟨r, 16, 8, L 36⟩, ⟨r, 24, 8, L 44⟩, ⟨r, 32, 8, L 59⟩, ⟨r, 40, 8, L 73⟩]
abbrev cBlk1 (v : Nat) : Cut2 := tm 4401 0 [(.rax, .var 18), (.rcx, .ptr 1 16), (.rdx, .var 19), (.r9, L 59), (.r10, L 8), (.r12, .var 20), (.r13, .var 21), (.r14, .ptr 2 0), (.r15, L 59), (.rbp, .var 22)] (⟨2, 0, 8, L v⟩ :: baseW 3)
  [(40, 24), (41, 16), (42, 48)] [2, 3] [(basesL, 3)]
abbrev cOwn2 : Cut2 := tm 4417 4439 [(.rax, .var 18), (.r9, L 59), (.r10, L 8), (.r13, .ptr 1 2672), (.r14, .ptr 1 944), (.r15, L 59)] [fw 88 (L 59), fw 136 (L 49)] [(40, 2672)] [1]
abbrev cOwn2' : Cut2 := tm 4439 4510 [(.rax, .var 18), (.rbx, L 1416), (.rbp, L 59), (.r12, L 49), (.r13, .var 19), (.r14, .var 20), (.r15, L 59)] []
/-- One block of the pull side (`s` is 1) or of the count side. -/
abbrev cBlk (s v : Nat) : Cut2 := tm (if s = 1 then 4465 else 4534) 0 [(.rax, .var 18), (.rdx, .ptr 1 16), (.rcx, .var 19), (.rbp, L 59), (.r12, L 49), (.r13, .var 21), (.r14, .ptr 2 0), (.r15, .var 20)] (⟨2, 0, 8, L v⟩ :: baseW 3)
  [(40, 24), (41, 16), (42, 48)] [2, 3] [(basesL, 3)]
abbrev cOwn3 : Cut2 := tm 4482 4503 [(.rax, .var 18), (.rbp, L 59), (.r12, L 49), (.r13, .ptr 1 2672), (.r14, .ptr 1 1888), (.r15, L 59)] [] [(40, 2672)] [1]
abbrev cOwn3' : Cut2 := tm 4503 4510 [(.rax, .var 18), (.rbx, L 1176), (.rbp, L 59), (.r12, L 49), (.r13, .var 19), (.r14, .var 20), (.r15, L 49)] []

/-! ## The spans, and the columns -/

abbrev cSrcF : Cut2 := tm 4547 4566 [(.rax, .var 18), (.r12, L 49), (.r15, L 49)] ([fw 144 (L 167), fw 80 (.var 19), got 1 "free"] ++ [fw 480 (L 59), fw 488 (.var 20), fw 496 (L 59), fw 504 (L 59), fw 512 (.var 21), fw 520 (L 59)]) [(40, 8)] [1]
  [(gotLabel "free", 1)]
abbrev cSpA : Cut2 := tm 4566 4570 [] [got 1 "malloc"] [(40, 8)] [1] [(gotLabel "malloc", 1)]
abbrev cSpN : Cut2 := tm 4570 7878 [(.rax, .var 18)] []
/-- The constants of the spans. -/
abbrev spanW : List Write := [⟨2, 0, 8, L 6⟩, ⟨2, 8, 8, L 15⟩, ⟨2, 16, 8, L 21⟩, ⟨2, 24, 8, L 15⟩, ⟨3, 0, 8, L 36⟩, ⟨3, 8, 8, L 8⟩, ⟨3, 16, 8, L 44⟩, ⟨3, 24, 8, L 15⟩, ⟨4, 0, 8, L 59⟩, ⟨4, 8, 8, L 14⟩, ⟨4, 16, 8, L 73⟩, ⟨4, 24, 8, L 137⟩]
abbrev spanL : List (Label × Nat) := [(".LCPI325_5", 2), (".LCPI325_6", 3), (".LCPI325_7", 4)]
/-- The spans, the owners' three `Vec`s at their place, and the array of slices: region 5 is the array of placements, with the entry of `q_keccak`. -/
abbrev cSpans : Cut2 := { tm 4572 4599 [(.rax, .ptr 1 0)] (fws 1344 20 9 ++ spanW ++ [fw 1984 (L 210), fw 1976 (.ptr 5 0), ⟨5, 120, 1, L 1⟩, ⟨5, 136, 8, .var 30⟩, fw 2048 (.var 31), got 6 "malloc"])
  [(40, 96), (41, 32), (42, 32), (43, 32), (44, 5040), (45, 8)] [2, 3, 4, 5, 6] (spanL ++ [(gotLabel "malloc", 6)]) with bounds := [alignFactAt 2 0 32, alignFactAt 3 0 32, alignFactAt 4 0 32] }
abbrev cSlN : Cut2 := tm 4599 7890 [(.rax, .var 18), (.rbx, L 3360), (.r12, .var 31), (.r14, .var 19), (.r15, .var 30)] [fw 1832 (.var 20), fw 1840 (.var 21)]

/-- **Column `i`**: region 1 is its slice, region 2 its placement, with the tag `p`. R9, R11 are the stack and its length, R12 the KECCAK table's log height, RBX its height, R15 the place of `q_keccak`. -/
abbrev colR : List (Reg64 × Sym) := [(.r8, L 1), (.r9, .var 20), (.r11, .var 21), (.r12, .var 22), (.rbx, .var 23), (.r15, .var 24)]
abbrev cCol (i p : Nat) : Cut2 := tm 4625 6842 (colR ++ [(.rbp, L i), (.r10, .ptr 1 8), (.r14, .ptr 2 16)]) [⟨2, 0, 1, L p⟩, ⟨2, 8, 8, .var 25⟩, ⟨2, 16, 8, .var 26⟩, fw 144 (L 210)] [(40, 16), (41, 24)] [2]

/-- `n` entries of a `Vec<Vec<F64>>` at region `r`: capacity, pointer, length. -/
abbrev vecW (r g : Nat) : Nat → List Write
  | 0 => []
  | n + 1 => ⟨r, 24 * n + 8, 8, .var (g + 2 * n)⟩ :: ⟨r, 24 * n + 16, 8, .var (g + 2 * n + 1)⟩ :: vecW r g n
/-- The output words, the slices 116 to 151, and the input words, the slices 152 to 178. The code takes the low 61 bits of the number of words less one by `bzhi`, twice: R11's upper bytes are not known there, so a cut
follows each. `o` is the first slice, `n` the number of words. -/
abbrev cOutA : Cut2 := tm 4661 0 [] [fw 1864 (L 36), fw 224 (.var 18), fw 120 (.ptr 1 0), fw 144 (L 210), fw 1856 (.ptr 2 0)] [(40, 3360), (41, 864)] [2]
abbrev cInA : Cut2 := tm 4748 0 [(.r14, .var 18), (.r15, fp 1264), (.r12, .ptr 1 0), (.rbx, L 2305843009213693951)] [fw 1888 (L 27), fw 144 (L 210), fw 1880 (.ptr 2 0)] [(40, 3360), (41, 648)] [2]
abbrev cVec (i o n : Nat) (r9 rdx : List (Reg64 × Sym)) : Cut2 := tm i 0 (r9 ++ rdx ++ [(.r14, .var 18), (.r15, fp 1264), (.r12, .ptr 1 0), (.rbx, L 2305843009213693951), (.rax, .ptr 2 0), (.rcx, L (3 * n)), (.r10, L (210 - o))])
  (fw 144 (L 210) :: vecW 2 60 n) [(40, 3360), (41, 24 * n)] [2]
abbrev cOutB : Cut2 := cVec 4678 116 36 [(.r9, L 35), (.r8, L 2305843009213693987)] [(.rdx, L 0)]
abbrev cOutC : Cut2 := cVec 4685 116 36 [(.r9, L 35), (.rdi, .ptr 1 1856), (.rsi, .ptr 2 0)] [(.rdx, L 35)]
abbrev cInB : Cut2 := cVec 4761 152 27 [(.r9, L 26), (.r8, L 2305843009213693978)] [(.rdx, L 0)]
abbrev cInC : Cut2 := cVec 4768 152 27 [(.r9, L 26), (.rdi, .ptr 1 2432), (.rsi, .ptr 2 0)] [(.rdx, L 26)]
/-- The call: region 1 is the `Program`. -/
abbrev cCallB : Cut2 := tm 4831 4854 [(.r14, .ptr 1 0), (.r15, fp 1264), (.r12, .var 18)]
  [fw 1904 (.var 20), fw 1912 (L 59), fw 1928 (.var 21), fw 1936 (L 59), fw 1952 (.var 22), fw 1960 (L 49), fw 96 (.var 23), fw 144 (L 210), ⟨1, 136, 8, .var 24⟩, ⟨1, 144, 8, .var 25⟩] [(40, 152)] [1]

/-! ## What the walks give -/

abbrev reserveL : Label := "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs2L9M1WNSt1a_8verifier"
abbrev tablesL : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6layout6tables"
abbrev flushesL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout7FlushesEBF_"
abbrev dropL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout5TableEBG_"
abbrev allocL : Label := "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc"
abbrev allocErrL : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"
abbrev balanceL : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf13prove_balance"
abbrev sliceFailL : Label := "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail"
abbrev cntL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.43"
/-- No null pointer: `v ≠ 0`, as the code tests it. -/
abbrev nz (v : Sym) : SBool := .not (isZ v)
/-- At the bounds checks' common panic, which no run reaches. -/
abbrev fail (conds : List (SBool × Bool)) : Exp := ⟨.out ".LCpuProveExecution_1076", 8, conds, [], [], [], []⟩
/-- A walk that writes the first `n` bytes of region 1 before a call. -/
abbrev intoW (l : Label) (ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (fl : List (Nat × Nat)) (ol : List (Nat × Nat × Nat)) : Exp :=
  ⟨.call l ret, 0, [], regs, words, (0, 0, 8) :: fl.map (fun r ↦ (0, r.1 + 8, r.2 + 8)) ++ ol, []⟩

abbrev eAl1 : List Exp := [into "malloc" 3756 [] [(.rbx, L 59), (.rbp, .var 18), (.rdi, L 48)] [fw 88 (L 59), fw 136 (L 49)] [(88, 96), (136, 144)]]
abbrev eNul1 : List Exp := [into allocErrL 7239 [(isZ (.var 19), true)] [] [] [], here 3758 [(isZ (.var 19), false)] [(.rax, .var 19), (.rbx, L 59), (.rbp, .var 18)] [] []]
abbrev eAl2 : List Exp := [intoW "malloc" 3769 [(.rbx, L 59), (.rdi, L 48), (.r13, .ptr 1 0)] ([fw 1264 (L 3), fw 1272 (.ptr 1 0), fw 1280 (L 3)] ++ [⟨1, 0, 8, L 0⟩, ⟨1, 8, 8, L 0⟩, ⟨1, 16, 8, L 1⟩, ⟨1, 24, 8, L 0⟩, ⟨1, 32, 8, L 0⟩, ⟨1, 40, 8, .var 18⟩])
  [(1264, 1288)] [(1, 0, 48)]]
abbrev eNul2 : List Exp := [into handleL 7862 [(isZ (.var 19), true)] [(.rdi, L 8)] [] [], here 3771 [(isZ (.var 19), false)] [(.rax, .var 19), (.rbx, L 59), (.r13, .var 20)] [] []]
abbrev eTabs : List Exp := [intoW tablesL 3784 [(.rbx, L 59), (.rdi, fp 480), (.r13, .ptr 2 0)] ([fw 320 (L 0), fw 328 (L 8), fw 336 (L 0), fw 1712 (L 3), fw 1720 (.ptr 1 0), fw 1728 (L 3)] ++ rws 1 0 20 6) [(320, 344), (1712, 1736)] [(1, 0, 48)]]
abbrev eIter : List Exp := [here 3801 [] [(.rax, .ptr 1 0), (.rbp, L 3), (.r12, .ptr 1 0), (.r13, .var 20), (.r14, L 3)] [fw 72 (L 59), fw 80 (.var 21), fw 96 (.ptr 1 0), fw 104 (.ptr 1 624)] [(72, 88), (96, 112), (1344, 1352), (1360, 1376)]]

/-- No room for `n` more: the capacity less the length is smaller. -/
abbrev fullC (n : Nat) (cap : Sym) (len : Nat) : SBool := isG (L n) (if len = 0 then cap else .bin .sub .W64 cap (L len))
abbrev tabF (t : Nat) : List Write := [fw 112 (.ptr 1 (104 * (t + 1) : Nat)), fw 160 (.var 23), fw 480 (.var 23), fw 488 (.var 24), fw 496 (L (nS t)), fw 504 (.var 26), fw 512 (.var 27), fw 520 (.var 28), fw 528 (.var 29), fw 536 (.var 30),
  fw 544 (L (nB t)), fw 552 (.var 32), fw 560 (.var 33), fw 568 (L (nB t)), fw 576 (L t)]
abbrev headW : List (Nat × Nat) := [(112, 120), (160, 168), (480, 584)]
abbrev eHead (t : Nat) : List Exp := [here 4223 [(isE (.var 23) none1, true)] [] [] [],
  into reserveL 3839 [(fullC (nB t) (.var 22) (aB t), true), (isE (.var 23) none1, false)] [(.rcx, L 16), (.rdx, L (nB t)), (.rbx, L (nB t)), (.rsi, L (aB t)), (.rdi, fp 1264), (.r12, .var 21), (.r14, L (t + 2))] (tabF t) headW,
  here 3823 [(fullC (nB t) (.var 22) (aB t), false), (isE (.var 23) none1, false)] [(.rbx, L (nB t)), (.rbp, L (aB t)), (.r10, L (t + 2)), (.r12, .var 21), (.r13, .var 20), (.r14, L (aB t))] (tabF t) headW]
/-- `n` pairs `(v, 0)` at entry `o` of region 1. -/
abbrev pairsW (v : Nat) : Nat → Nat → List Write
  | _, 0 => []
  | o, n + 1 => ⟨1, 16 * o, 8, L v⟩ :: ⟨1, 16 * o + 8, 8, L 0⟩ :: pairsW v (o + 1) n
abbrev ePush (t : Nat) : List Exp := [here 3924 [] [(.rbp, L (aB (t + 1))), (.r10, L (t + 2)), (.r13, .ptr 1 0), (.r14, L (aB t))] (pairsW (t + 2) (aB t) (nB t)) [] [] [(1, 16 * aB t, 16 * aB (t + 1))]]
abbrev eMid (t : Nat) : List Exp := [
  into reserveL 3948 [(fullC (nB t) (.var 22) (aB t), true)] [(.rcx, L 16), (.rdx, L (nB t)), (.rbx, L (nB t)), (.rbp, L (aB (t + 1))), (.rsi, L (aB t)), (.rdi, fp 1712), (.r13, .var 20), (.r15, L (t + 2))] [fw 1280 (L (aB (t + 1)))] [(1280, 1288)],
  here 3931 [(fullC (nB t) (.var 22) (aB t), false)] [(.rbx, L (nB t)), (.rbp, L (aB (t + 1))), (.r10, L (t + 2)), (.r13, .var 20), (.r14, L (aB t))] [fw 1280 (L (aB (t + 1)))] [(1280, 1288)]]
abbrev ePull (t : Nat) : List Exp := [here 4033 [] [(.rbp, L (aB (t + 1))), (.r10, L (t + 2)), (.r13, .var 20), (.r14, L (aB (t + 1)))] (pairsW (t + 2) (aB t) (nB t)) [] [] [(1, 16 * aB t, 16 * aB (t + 1))]]
abbrev eNames (t : Nat) : List Exp := [here 4064 [] [(.rbx, L 0), (.rbp, ad (.var 24) (L 16)), (.r12, .var 20), (.r13, L (aB (t + 1))), (.r14, L 0), (.r15, L (nS t))]
  [fw 120 (L (t + 2)), fw 144 (L (aB (t + 1))), fw 192 (.var 24), fw 1728 (L (aB (t + 1)))] [(120, 128), (144, 152), (192, 200), (1728, 1736)]]
/-- The name has three bytes or more; it is the last one. -/
abbrev long : SBool := .not (.cmp .ult .W64 (.var 26) (L 3))
abbrev lastN : SBool := isE (.var 22) (ad (.var 24) (L 1))
abbrev nameR (rbx rbp : Sym) : List (Reg64 × Sym) := [(.rbx, rbx), (.rbp, rbp), (.r12, .var 20), (.r13, .var 21), (.r14, ad (.var 24) (L 1)), (.r15, .var 22)]
abbrev eName : List Exp := [into "bcmp" 4055 [(long, true)] [(.rdx, L 3), (.rbx, .var 23), (.rbp, .ptr 1 16), (.rsi, .var 25), (.rdi, .label cntL), (.r12, .var 20), (.r13, .var 21), (.r14, .var 24), (.r15, .var 22)] [] [],
  here 4069 [(lastN, true), (long, false)] (nameR (.var 23) (.ptr 1 40)) [] [], here 4064 [(lastN, false), (long, false)] (nameR (.var 23) (.ptr 1 40)) [] []]
/-- One more where `bcmp` gives zero. -/
abbrev more1 : Sym := ad (.bin .merge .W8 (L 0) (.ite (.cmp .eq .W32 (.bin .and .W32 (.var 26) (.var 26)) (L 0)) (L 1) (L 0))) (.var 23)
abbrev eNamed : List Exp := [here 4069 [(lastN, true)] (nameR more1 (ad (L 24) (.var 25))) [] [], here 4064 [(lastN, false)] (nameR more1 (ad (L 24) (.var 25))) [] []]
abbrev eCnt (t : Nat) : List Exp := [
  into reserveL 4121 [(fullC (nC t) (.var 21) (aC t), true)] [(.rcx, L 16), (.rdx, L (nC t)), (.rbx, L (nC t)), (.rsi, L (aC t)), (.rdi, fp 320), (.r12, .var 20), (.r13, L (aB (t + 1))), (.r15, L (nS t))] [] [],
  here 4080 [(fullC (nC t) (.var 21) (aC t), false)] [(.rbx, L (nC t)), (.rbp, L (aB (t + 1))), (.rsi, L (aC t)), (.r13, .var 20), (.r14, .label "free"), (.r15, L (nS t))] [] []]
abbrev eCount (t : Nat) : List Exp := [here 4200 [] [(.rbp, L (aB (t + 1))), (.rsi, L (aC (t + 1))), (.r13, .var 20), (.r14, .label "free"), (.r15, L (nS t))] (pairsW (t + 2) (aC t) (nC t)) [] [] [(1, 16 * aC t, 16 * aC (t + 1))]]

abbrev eDrop (t : Nat) : List Exp := [here 4211 [] (keepD ++ [(.rbx, ad (.var 24) (L 8)), (.r12, .var 22), (.r15, L (nS t))]) [fw 336 (L (aC (t + 1)))] [(336, 344)]]
abbrev less : Sym := .bin .sub .W64 (.var 23) (L 1)
abbrev lastF : SBool := isE less (L 0)
abbrev no (v : Sym) : SBool := isE v (L 0)
abbrev eFree1 : List Exp := let rs := keepD ++ [(.rbx, .ptr 1 32), (.r12, .var 22), (.r15, less)]
  [here 4093 [(lastF, true), (no (.var 25), true)] rs [] [], here 4211 [(lastF, false), (no (.var 25), true)] rs [] [], into "free" 4217 [(no (.var 25), false)] (keepD ++ [(.rbx, .ptr 1 8), (.rdi, .var 26), (.r12, .var 22), (.r15, .var 23)]) [] []]
abbrev eFreed1 : List Exp := let rs := keepD ++ [(.rbx, ad (L 24) (.var 24)), (.r12, .var 22), (.r15, less)]
  [here 4093 [(lastF, true)] rs [] [], here 4211 [(lastF, false)] rs [] []]
abbrev eCols : List Exp := let rs := keepD ++ [(.rbx, .var 25), (.r12, .var 22)]; [here 4100 [(no (.var 23), true)] rs [] [], into "free" 4100 [(no (.var 23), false)] ((.rdi, .var 24) :: rs) [] []]
abbrev ePads : List Exp := let rs := keepD ++ [(.rbx, .var 25), (.r12, .var 22)]; [here 4106 [(no (.var 26), true)] rs [] [], into "free" 4106 [(no (.var 26), false)] ((.rdi, .var 27) :: rs) [] []]
abbrev eFlush : List Exp := [into flushesL 4110 [] [(.rbx, .var 25), (.rbp, .var 21), (.rdi, fp 528), (.r12, .var 22), (.r13, .var 20)] [] []]
abbrev eNext (t : Nat) : List Exp := [here (if t = 5 then 4221 else 3801) [] [(.rax, .ptr 1 (104 * (t + 1) : Nat)), (.rbp, L (aB (t + 1))), (.r12, .var 22), (.r13, .var 20), (.r14, L (aB (t + 1)))] [] []]

/-- The number of tables left, none. -/
abbrev zero1 : Sym := .bin .mul .W64 (L 5675921253449092805) (.bin .shr .W64 (.bin .sub .W64 (.var 18) (.var 18)) (L 3))
abbrev eRest : List Exp := [into dropL 4230 [] (sides ++ [(.rsi, zero1), (.rdi, .var 18), (.r12, .var 22)]) [] []]
abbrev eBuf : List Exp := [here 4234 [(no (.var 23), true)] sides [] [], into "free" 4234 [(no (.var 23), false)] (sides ++ [(.rdi, .var 22)]) [] []]
/-- The size is no overflow, as the code tests it. -/
abbrev fits : SBool := .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (L 0)) (L 1152921504606846720)) (L 0)
abbrev eAll : List Exp := [into "malloc" 4271 [(fits, true)] [(.rbx, L 49), (.rbp, L 59), (.rdi, L 2672), (.r12, L 2672), (.r15, L 167)] srcW [(96, 128), (144, 152), (160, 168), (192, 200)], here 4260 [(fits, false)] [] [] [(96, 120), (160, 168), (192, 200)]]
abbrev eCpy1 : List Exp := [into "memcpy" 4299 [(nz (.var 24), true)] [(.rdx, L 944), (.rbx, L 49), (.rsi, .var 19), (.rdi, .var 24), (.r12, L 0), (.r13, .var 24), (.r14, L 59), (.r15, L 167)] [fw 480 (L 167), fw 488 (.var 24)] [(480, 504)],
  here 4260 [(nz (.var 24), false)] [(.rdi, L 8)] [] []]
abbrev eErr : List Exp := [into handleL 4262 [] [(.rdi, L 8)] [] []]
abbrev eCpy2 : List Exp := [into "memcpy" 4317 [] [(.rdx, L 944), (.rbx, L 49), (.rsi, .var 21), (.rdi, ad (.var 24) (L 944)), (.r12, L 59), (.r13, .var 24), (.r14, L 59), (.r15, L 167)] [] [(496, 504)]]
abbrev eCpy3 : List Exp := [into "memcpy" 4333 [] [(.rdx, L 784), (.rbx, L 49), (.rsi, .var 23), (.rdi, ad (.var 24) (L 1888)), (.r12, L 118), (.r13, .var 24)] [] [(496, 504)]]
/-- A source's buffer is freed where it has one. -/
abbrev eFr (i : Nat) (c p : Sym) (n : Nat) (ws : List Write) (fl : List (Nat × Nat)) : List Exp := let rs := [(.rbx, L 49), (.r12, L n), (.r14, .var 24)]; [here i [(no c, true)] rs ws fl, into "free" i [(no c, false)] ((.rdi, p) :: rs) ws fl]
abbrev eFr1 : List Exp := eFr 4341 (.var 18) (.var 19) 118 [fw 144 (L 167)] [(144, 152)]
abbrev eFr2 : List Exp := eFr 4346 (.var 20) (.var 21) 118 [] []
abbrev eFr3 : List Exp := eFr 4352 (.var 22) (.var 23) 167 [] []

abbrev eOwn1 : List Exp := [into allocL 4371 [] [(.rbx, L 1416), (.rbp, L 2672), (.rsi, L 8), (.rdi, L 1416), (.r12, L 167), (.r13, .ptr 1 2672), (.r14, .ptr 1 0), (.r15, L 59)] [fw 80 (.ptr 1 0)] [(80, 88)]]
abbrev eOwn1' : List Exp := [here 4401 [(nz (.var 18), true)] [(.rax, .var 18), (.rcx, ad (.var 18) (L 16)), (.rdx, L 0), (.rbp, L 2672), (.r9, L 59), (.r10, L 8), (.r12, L 167), (.r13, .var 20), (.r14, .var 19), (.r15, L 59)] [] [],
  into handleL 4510 [(nz (.var 18), false)] [(.rdi, L 8)] [] []]
/-- The owner of a block with the source `v`, in region 1: none for the framework's sources. -/
abbrev ownW (v : Nat) : List Write := if v < 2 then [⟨1, 0, 8, L 0⟩] else [⟨1, 0, 8, L 1⟩, ⟨1, 8, 8, L (v - 2)⟩, ⟨1, 16, 8, L ([6, 21, 36, 44, 59, 73].getD (v - 2) 0)⟩]
abbrev eBlk1 (v : Nat) : List Exp := let rs : List (Reg64 × Sym) := [(.rax, .var 18), (.rcx, .ptr 1 40), (.rdx, ad (.var 19) (L 1)), (.rbp, ad (L 18446744073709551600) (.var 22)), (.r9, L 59), (.r10, L 8), (.r12, .var 20), (.r13, .var 21), (.r14, .ptr 2 16), (.r15, L 59)]
  [here 4414 [(isZ (.var 22), true)] [] [] [], here 4417 [(isE (L 59) (ad (.var 19) (L 1)), true), (isZ (.var 22), false)] rs (ownW v) [] [] [(1, 0, 24)], here 4401 [(isE (L 59) (ad (.var 19) (L 1)), false), (isZ (.var 22), false)] rs (ownW v) [] [] [(1, 0, 24)]]
abbrev eOwn2 : List Exp := [into allocL 4439 [] [(.rbx, L 1416), (.rbp, L 59), (.rsi, L 8), (.rdi, L 1416), (.r12, L 49), (.r13, .ptr 1 2672), (.r14, .ptr 1 944), (.r15, L 59)] [fw 480 (L 59), fw 488 (.var 18), fw 496 (L 59)] [(480, 504)]]
abbrev eOwn2' : List Exp := [here 4465 [(nz (.var 18), true)] [(.rax, .var 18), (.rcx, L 0), (.rdx, ad (.var 18) (L 16)), (.rbp, L 59), (.r12, L 49), (.r13, .var 19), (.r14, .var 20), (.r15, L 59)] [] [], into handleL 4510 [(nz (.var 18), false)] [(.rdi, L 8)] [] []]
abbrev eBlk (s v : Nat) : List Exp := let n := if s = 1 then 59 else 49
  let rs : List (Reg64 × Sym) := [(.rax, .var 18), (.rcx, ad (.var 19) (L 1)), (.rdx, .ptr 1 40), (.rbp, L 59), (.r12, L 49), (.r13, .var 21), (.r14, .ptr 2 16), (.r15, .var 20)]
  [here (if s = 1 then 4478 else 4549) [(isE (.ptr 2 0) (.var 21), true)] [] [] [], here (if s = 1 then 4482 else 4547) [(isE (L n) (ad (.var 19) (L 1)), true), (isE (.ptr 2 0) (.var 21), false)] rs (ownW v) [] [] [(1, 0, 24)],
    here (if s = 1 then 4465 else 4534) [(isE (L n) (ad (.var 19) (L 1)), false), (isE (.ptr 2 0) (.var 21), false)] rs (ownW v) [] [] [(1, 0, 24)]]
abbrev eOwn3 : List Exp := [into allocL 4503 [] [(.rbx, L 1176), (.rbp, L 59), (.rsi, L 8), (.rdi, L 1176), (.r12, L 49), (.r13, .ptr 1 2672), (.r14, .ptr 1 1888), (.r15, L 49)] [fw 504 (L 59), fw 512 (.var 18), fw 520 (L 59)] [(504, 528)]]
abbrev eOwn3' : List Exp := [here 4534 [(nz (.var 18), true)] [(.rax, .var 18), (.rcx, L 0), (.rdx, ad (.var 18) (L 16)), (.rbp, L 59), (.r12, L 49), (.r13, .var 19), (.r14, .var 20), (.r15, L 49)] [] [], into handleL 4510 [(nz (.var 18), false)] [(.rdi, L 8)] [] []]
/-- The owners' three `Vec`s, at 1344. -/
abbrev eSrcF : List Exp := [into "free" 4566 [] [(.rdi, .var 19)] [fw 1344 (L 59), fw 1352 (.var 20), fw 1360 (L 59), fw 1368 (L 59), fw 1376 (.var 21), fw 1384 (L 59), fw 1392 (L 49), fw 1400 (.var 18), fw 1408 (L 49)] [(528, 544), (1344, 1416)]]

abbrev eSpA : List Exp := [into "malloc" 4570 [] [(.rdi, L 96)] [] []]
abbrev eSpN : List Exp := [into handleL 7878 [(isZ (.var 18), true)] [(.rdi, L 8)] [] [], here 4572 [(isZ (.var 18), false)] [(.rax, .var 18)] [] []]
abbrev eSpans : List Exp := [intoW "malloc" 4599 [(.rbx, L 3360), (.rdi, L 3360), (.r12, .var 31), (.r14, .ptr 5 0), (.r15, .var 30)] ([fw 96 (.ptr 1 0), fw 144 (L 210)] ++ fws 1264 20 9 ++
  [⟨1, 0, 8, L 6⟩, ⟨1, 8, 8, L 15⟩, ⟨1, 16, 8, L 21⟩, ⟨1, 24, 8, L 15⟩, ⟨1, 32, 8, L 36⟩, ⟨1, 40, 8, L 8⟩, ⟨1, 48, 8, L 44⟩, ⟨1, 56, 8, L 15⟩, ⟨1, 64, 8, L 59⟩, ⟨1, 72, 8, L 14⟩, ⟨1, 80, 8, L 73⟩, ⟨1, 88, 8, L 137⟩]) [(96, 104), (144, 152), (1264, 1336)] [(1, 0, 96)]]
abbrev low6 : Sym := .bin .and .W32 (.var 31) (L 63)
abbrev eSlN : List Exp := [into handleL 7890 [(isZ (.var 18), true)] [(.rdi, L 8)] [] [],
  here 4625 [(isZ (.var 18), false)] [(.rbx, .bin .shl .W64 (L 1) low6), (.rbp, L 0), (.r8, L 1), (.r9, .var 20), (.r10, ad (.var 18) (L 8)), (.r11, .var 21), (.r12, low6), (.r14, ad (L 16) (.var 19)), (.r15, .var 30)] [fw 120 (.var 18)] [(120, 128)]]

/-- The slot of `q_keccak` that column `i` is, if it is one. -/
def slotOf (i : Nat) : Option Nat := if 73 ≤ i ∧ i ≤ 86 then some (i - 23) else if 91 ≤ i ∧ i < 116 then some (i - 91) else none
/-- A placed column: its place and its length. -/
abbrev plen : Sym := .bin .shl .W64 (L 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 25)))
abbrev leB (a b : Sym) : SBool := .or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)
abbrev colN (i : Nat) (at_ len : Sym) (conds : List (SBool × Bool)) : Exp := here (if i = 209 then 4661 else 4625) conds (colR ++ [(.rbp, L (i + 1)), (.r10, .ptr 1 24), (.r14, .ptr 2 40)]) [⟨1, 0, 8, at_⟩, ⟨1, 8, 8, len⟩] [] [] [(1, 0, 16)]
abbrev slotAt (s : Nat) : Sym := ad (.var 24) (.bin .shl .W64 (L s) (.var 22))
def eCol (i p : Nat) : List Exp := match slotOf i with
  | some s => [fail [(.cmp .ult .W64 (.var 21) (slotAt s), true)], fail [(isG (.var 23) (.bin .sub .W64 (.var 21) (slotAt s)), true), (.cmp .ult .W64 (.var 21) (slotAt s), false)],
      colN i (ad (.var 20) (ml (slotAt s) 8)) (.var 23) [(isG (.var 23) (.bin .sub .W64 (.var 21) (slotAt s)), false), (.cmp .ult .W64 (.var 21) (slotAt s), false)]]
  | none => if p = 0 then [colN i (L 8) (L 0) []] else [into sliceFailL 6842 [(.cmp .ult .W64 (.var 21) (.var 26), true)] [] [] [],
      colN i (ad (.var 20) (ml (.var 26) 8)) plen [(leB plen (.bin .sub .W64 (.var 21) (.var 26)), true), (.cmp .ult .W64 (.var 21) (.var 26), false)],
      fail [(leB plen (.bin .sub .W64 (.var 21) (.var 26)), false), (.cmp .ult .W64 (.var 21) (.var 26), false)]]

abbrev vecR (o n : Nat) (rcx : Nat) : List (Reg64 × Sym) := [(.rax, .ptr 2 0), (.rcx, L rcx), (.rbx, L 2305843009213693951), (.r10, L (210 - o)), (.r12, .ptr 1 0), (.r14, .var 18), (.r15, fp 1264), (.r8, L (2305843009213693951 + n))]
abbrev eOutA : List Exp := [here 4678 [] (vecR 116 36 108 ++ [(.rdx, L 0), (.r9, .bin .bzhi .W64 (L 2305843009213693987) (.bin .merge .W8 (.reg .r11) (L 61)))]) [] []]
abbrev eOutB : List Exp := [here 4685 [] (vecR 116 36 108 ++ [(.rdx, .bin .bzhi .W64 (L 2305843009213693987) (.reg .r11)), (.r9, L 35), (.rdi, .ptr 1 1856), (.rsi, .ptr 2 0)]) [] []]
abbrev eInA : List Exp := [here 4761 [] (vecR 152 27 81 ++ [(.rdx, L 0), (.r9, .bin .bzhi .W64 (L 2305843009213693978) (.bin .merge .W8 (.reg .r11) (L 61)))]) [] []]
abbrev eInB : List Exp := [here 4768 [] (vecR 152 27 81 ++ [(.rdx, .bin .bzhi .W64 (L 2305843009213693978) (.reg .r11)), (.r9, L 26), (.rdi, .ptr 1 2432), (.rsi, .ptr 2 0)]) [] []]
/-- A word that went through two vector lanes. -/
abbrev dw (v : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 v) (.bin .shl .W64 (.bin .shr .W64 v (L 32)) (L 32))
/-- The slices from `o` on, `n` of them: the first `k` words went through vector lanes. -/
abbrev sliW (o n k : Nat) : List Write := (List.range (2 * n)).map fun j ↦ ⟨1, 16 * o + 8 * j, 8, if j < k then dw (.var (60 + j)) else .var (60 + j)⟩
abbrev eVec (i o n k e2 : Nat) : List Exp :=
  let a : SBool := .not (.cmp .ult .W64 (.ptr 1 (16 * o : Nat)) (.ptr 2 (24 * n : Nat)))
  let b : SBool := .not (.cmp .ult .W64 (.ptr 2 8) (.ptr 1 e2))
  let rs : List (Reg64 × Sym) := [(.r12, .ptr 1 0), (.r14, .var 18), (.r15, fp 1264), (.rbx, L 2305843009213693951)]
  let lim := [(1, 16 * o, 16 * (o + n))]
  [here i [(a, true)] rs (sliW o n k) [] [] lim, here i [(b, true), (a, false)] rs (sliW o n k) [] [] lim, here i [(b, false), (a, false)] rs (sliW o n 0) [] [] lim]
abbrev eOutC : List Exp := eVec 4748 116 36 64 2432
abbrev eInC : List Exp := eVec 4831 152 27 48 2864
abbrev eCallB : List Exp := [into balanceL 4854 [] [(.rcx, .var 21), (.rdx, L 59), (.rbx, .var 23), (.rsi, .var 20), (.rdi, fp 480), (.r8, L 59), (.r9, .var 22), (.r14, .ptr 1 0)]
  [fw 0 (L 49), fw 8 (.var 18), fw 16 (L 210), fw 24 (.var 24), fw 32 (.var 25), fw 40 (fp 1264), fw 48 (.var 23), fw 56 (fp 960)] [(0, 64), (1344, 1352), (1376, 1384)]]

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
