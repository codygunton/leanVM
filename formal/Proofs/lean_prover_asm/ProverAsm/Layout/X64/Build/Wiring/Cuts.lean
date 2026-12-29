module

public import ProverAsm.Layout.X64.Build.Wiring.Kit

/-!
# The bus's wiring in `cpu::prove_execution`: the cuts

From directive 4234, the end of the loop over the tables, to the call of `prove_balance` at 4853. The code is
`bus_wiring`, `Witness::columns` and the call's arguments:

| from | to | what |
| --- | --- | --- |
| 4234 | 4352 | one list of 167 entries from the three lists, 59, 59 and 49: `malloc`, three `memcpy`, three `free` |
| 4352 | 4549 | the three owner lists: `__rust_alloc` and a loop, three times |
| 4549 | 4566 | the lists' `Vec`s to `1344(%rsp)`, and the `free` of the one list |
| 4566 | 4599 | the spans' block, and the block of the columns' slices |
| 4599 | 4831 | `Witness::columns` (`Columns.columns_run`) |
| 4831 | 4853 | the call's arguments |

Ghosts from 30: the capacity and the address of the three lists (30 to 35), the one list (36), the owner lists (37 to
39), a loop's index, entry and owner (40 to 42), the spans (43), the placements (44), a loop's bytes left (45), the end
of the one list (46), and as each cut says.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Build.X64 (globalColumnBasesLabel)

@[expose] public section

/-- The code's jumps from 4234 to 4853, with the starts of its stops. -/
def jt : List (Nat × Nat) :=
  [(4258, 4263), (4267, 4278), (4273, 4281), (4277, 4260), (4287, 7377), (4290, 4299), (4306, 7388), (4308, 4317),
    (4322, 7400), (4324, 4333), (4338, 4341), (4343, 4346), (4349, 4352), (4360, 4376), (4365, 4381), (4373, 4384),
    (4375, 4506), (4380, 4419), (4388, 4401), (4400, 4417), (4403, 4414), (4406, 4389), (4409, 7606), (4413, 4391),
    (4416, 4419), (4426, 4443), (4433, 4447), (4440, 4450), (4442, 4506), (4446, 4485), (4453, 4465), (4464, 4482),
    (4467, 4478), (4470, 4454), (4473, 7610), (4477, 4456), (4481, 4485), (4490, 4511), (4497, 4516), (4504, 4519),
    (4515, 4549), (4522, 4534), (4533, 4547), (4536, 4549), (4539, 4523), (4542, 7614), (4546, 4525), (4563, 4566),
    (4571, 7874), (4588, 7879), (4591, 7409), (4600, 7886)]

/-- The entries of the push, the pull and the count list, and of all. -/
abbrev nPush : Nat := 59
@[inherit_doc nPush] abbrev nPull : Nat := 59
@[inherit_doc nPush] abbrev nCount : Nat := 49
@[inherit_doc nPush] abbrev nAll : Nat := 167

/-- The directives where a walk ends. The last four are the calls of `handle_error`. -/
def cuts : List Nat :=
  [4271, 4299, 4317, 4333, 4341, 4346, 4352, 4371, 4401, 4419, 4439, 4465, 4485, 4503, 4534, 4549, 4566, 4570, 4572,
    4598, 4599, 4601, 4261, 4509, 7877, 7889]

/-- The word `o(%rsp)`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The three sides' block counts. -/
def cntW : List Write := [fw 72 (.lit nPush), fw 88 (.lit nPull), fw 136 (.lit nCount)]

/-- **The end of the loop over the tables** (4234): the push list's length in RBP, the pull list's in R14. -/
def k0 : Cut2 := cut 4234 [(.rbp, .lit nPush), (.r14, .lit nPull)]
  ([fw 1264 (.var 30), fw 1272 (.var 31), fw 1712 (.var 32), fw 1720 (.var 33), fw 320 (.var 34), fw 328 (.var 35),
    fw 336 (.lit nCount), fw 920 (.lit 9223372036854775800)] ++ cntW) (ret := 4271)

/-- The three lists' capacities and addresses, where the code moved them. -/
def srcW : List Write :=
  [fw 160 (.var 30), fw 96 (.var 31), fw 112 (.var 32), fw 104 (.var 33), fw 192 (.var 34), fw 120 (.var 35)] ++ cntW

/-- After the `malloc` of the one list. -/
def k1 : Cut2 := cut 4271 [(.rax, .var 36), (.rbx, .lit nCount), (.rbp, .lit nPush), (.r12, .lit (16 * nAll)),
  (.r14, .lit nPull), (.r15, .lit nAll)] (fw 144 (.lit nPull) :: srcW) (ret := 4299)

/-- The one list's `Vec` at `480(%rsp)`, with `n` entries in it. -/
def listW (n : Nat) : List Write := [fw 480 (.lit nAll), fw 488 (.var 36), fw 496 (.lit n)]

/-- After the first `memcpy`. -/
def k2 : Cut2 := cut 4299 [(.rbx, .lit nCount), (.r12, .lit 0), (.r13, .var 36), (.r14, .lit nPush), (.r15, .lit nAll)]
  (fw 144 (.lit nPull) :: listW 0 ++ srcW) (ret := 4317)

/-- After the second `memcpy`. -/
def k3 : Cut2 := cut 4317 [(.rbx, .lit nCount), (.r12, .lit nPush), (.r13, .var 36), (.r14, .lit nPull),
  (.r15, .lit nAll)] (listW nPush ++ srcW) (ret := 4333)

/-- After the third `memcpy`. -/
def k4 : Cut2 := cut 4333 [(.rbx, .lit nCount), (.r12, .lit (nPush + nPull))] (listW (nPush + nPull) ++ srcW)
  (ret := 4341)

/-- After the first `free`. -/
def k5 : Cut2 := cut 4341 [(.rbx, .lit nCount), (.r12, .lit (nPush + nPull)), (.r14, .var 36)]
  (fw 144 (.lit nAll) :: srcW) (ret := 4346)

/-- After the second `free`. -/
def k6 : Cut2 := { k5 with i := 4346, ret := 4352 }

/-- After the third `free`. -/
def k7 : Cut2 := cut 4352 [(.r12, .lit nAll), (.r14, .var 36)] (fw 144 (.lit nAll) :: cntW) (ret := 4371)

/-- The one list's capacity and address, for its `free`. -/
def keepW : List Write := fw 144 (.lit nAll) :: fw 80 (.var 36) :: cntW

/-- The end of the one list. -/
def endS : Sym := .bin .add .W64 (.var 36) (.lit (16 * nAll))

/-- After the first `__rust_alloc`. -/
def k8 : Cut2 := cut 4371 [(.rax, .var 37), (.rbp, .lit (16 * nAll)), (.r12, .lit nAll), (.r13, endS),
  (.r14, .var 36), (.r15, .lit nPush)] keepW

/-- The regions of a loop's turn: the entry of the one list, and the owner's 24 bytes. -/
def rsL : List (Nat × Nat) := [(41, 16), (42, 24)]

/-- **A turn of the push side's loop**: RDX the index, RBP the bytes left in the one list. -/
def l1 : Cut2 := cut 4401 [(.rax, .var 37), (.rcx, .ptr 9 16), (.rdx, .var 40), (.rbp, .var 45), (.r9, .lit nPush),
  (.r10, .lit 8), (.r13, .var 46), (.r14, .ptr 8 0), (.r15, .lit nPush)] keepW (rs := rsL) (ro := [8])

/-- After the push side's loop. R14 is the first entry that is left (41), R13 the end of the one list (46). -/
def e1 : Cut2 := cut 4419 [(.rax, .var 37), (.r10, .lit 8), (.r12, .lit nPush), (.r13, .var 46), (.r14, .var 41),
  (.r15, .lit nPush)] keepW (ret := 4439)

/-- The region of the one list. -/
def rsA : List (Nat × Nat) := [(36, 16 * nAll)]

/-- `e1` with the one list as a region. -/
def k9 : Cut2 := cut 4419 [(.rax, .var 37), (.r10, .lit 8), (.r12, .lit nPush), (.r13, .ptr 8 (16 * nAll)),
  (.r14, .ptr 8 (16 * nPush)), (.r15, .lit nPush)] keepW (ret := 4439) (rs := rsA) (ro := [8])

/-- What the two ends of the one list are for the cut after a call: the first entry left, and the end. -/
def endG (n : Nat) : List (Nat × Sym) := [(41, .ptr 8 (16 * n)), (46, .ptr 8 (16 * nAll))]

/-- An owner list's `Vec` at `o(%rsp)`: its block is the ghost `j`. -/
def ownW (o j n : Nat) : List Write := [fw o (.lit n), fw (o + 8) (.var j), fw (o + 16) (.lit n)]

/-- After the second `__rust_alloc`. -/
def k10 : Cut2 := cut 4439 [(.rax, .var 38), (.rbp, .lit nPull), (.r12, .lit nCount), (.r13, .var 46), (.r14, .var 41),
  (.r15, .lit nPull)] (ownW 480 37 nPush ++ keepW)

/-- **A turn of the pull side's loop**: RCX the index. -/
def l2 : Cut2 := cut 4465 [(.rax, .var 38), (.rcx, .var 40), (.rdx, .ptr 9 16), (.rbp, .lit nPull), (.r12, .lit nCount),
  (.r13, .var 46), (.r14, .ptr 8 0), (.r15, .lit nPull)] (ownW 480 37 nPush ++ keepW) (rs := rsL) (ro := [8])

/-- After the pull side's loop. -/
def e2 : Cut2 := cut 4485 [(.rcx, .lit nPull), (.r10, .var 38), (.r12, .lit nCount), (.r13, .var 46),
  (.r14, .var 41), (.r15, .lit nPull)] (ownW 480 37 nPush ++ keepW) (ret := 4503)

/-- `e2` with the one list as a region. -/
def k11 : Cut2 := cut 4485 [(.rcx, .lit nPull), (.r10, .var 38), (.r12, .lit nCount), (.r13, .ptr 8 (16 * nAll)),
  (.r14, .ptr 8 (16 * (nPush + nPull))), (.r15, .lit nPull)] (ownW 480 37 nPush ++ keepW) (ret := 4503) (rs := rsA)
  (ro := [8])

/-- After the third `__rust_alloc`. -/
def k12 : Cut2 := cut 4503 [(.rax, .var 39), (.r12, .lit nCount), (.r13, .var 46), (.r14, .var 41),
  (.r15, .lit nCount)] (ownW 480 37 nPush ++ ownW 504 38 nPull ++ keepW)

/-- **A turn of the count side's loop.** -/
def l3 : Cut2 := cut 4534 [(.rax, .var 39), (.rcx, .var 40), (.rdx, .ptr 9 16), (.r12, .lit nCount), (.r13, .var 46),
  (.r14, .ptr 8 0), (.r15, .lit nCount)] (ownW 480 37 nPush ++ ownW 504 38 nPull ++ keepW) (rs := rsL) (ro := [8])

/-- After the count side's loop. -/
def k13 : Cut2 := cut 4549 [(.rax, .var 39), (.rcx, .lit nCount), (.r15, .lit nCount)]
  (ownW 480 37 nPush ++ ownW 504 38 nPull ++ keepW) (ret := 4566)

/-- The three owner lists at `o(%rsp)`. -/
def ownersW (o : Nat) : List Write := ownW o 37 nPush ++ ownW (o + 24) 38 nPull ++ ownW (o + 48) 39 nCount

/-- After the `free` of the one list. -/
def k14 : Cut2 := cut 4566 [] (ownersW 1344) (ret := 4570)

/-- After the `malloc` of the spans. -/
def k15 : Cut2 := cut 4570 [(.rax, .var 43)] (ownersW 1344)

/-- The placements' words that the code reads: their address and count, and column 5's. -/
def plW : List Write := [fw 1976 (.ptr 8 0), fw 1984 (.lit 210), fw 2048 (.var 47), ⟨8, 120, 8, .lit 1⟩,
  ⟨8, 136, 8, .var 48⟩]

/-- **The spans' block** is region 9, the placements region 8. -/
def k16 : Cut2 := cut 4572 [(.rax, .ptr 9 0)] (ownersW 1344 ++ plW) (rs := [(44, 5040), (43, 96)]) (ro := [8])
  (bounds := [alignFact 5 32, alignFact 6 32, alignFact 7 32])

/-- Before the `malloc` of the columns' slices. -/
def k18 : Cut2 := cut 4598 [(.rdi, .lit 3360), (.r12, .var 47), (.r14, .var 44), (.r15, .var 48), (.rbx, .lit 3360)]
  (fw 96 (.var 43) :: fw 144 (.lit 210) :: ownersW 1264) (ret := 4599)

/-- After the `malloc` of the columns' slices, where `Witness::columns` begins. -/
def k17 : Cut2 := cut 4599 [(.rax, .var 49), (.r12, .var 47), (.r14, .var 44), (.r15, .var 48), (.rbx, .lit 3360)]
  (fw 96 (.var 43) :: fw 144 (.lit 210) :: ownersW 1264)

/-- A loop's turn at an entry with the source `v`. -/
def srcC (c : Cut2) (v : Nat) : Cut2 := { c with words := ⟨8, 0, 8, .lit v⟩ :: c.words }

/-- The calls of `handle_error`, with the alignment 8 in RDI. -/
def stopC (i : Nat) : Cut2 := cut i [(.rdi, .lit 8)] [] (ret := i + 1)

end

end ProverAsm.Layout.X64.Wiring
