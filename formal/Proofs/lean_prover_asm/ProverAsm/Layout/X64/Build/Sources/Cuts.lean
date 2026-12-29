module

public import ProverAsm.Runtime.X64.HeapRun
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: the cuts

From directive 3748 to 4234. The code makes three lists of pairs `(source, adj)`, 16 bytes each: the push side, the pull
side and the count side. The first two start with the framework's three entries. Then a loop over the six tables of
`verifier::layout::tables` adds `(2 + opcode, 0)` once for each push, for each pull and for each count column, and drops
the table.

The cuts are given for each of the six tables with its numbers as literals, so the loops that fill a list unroll in one
walk. Region 0 is the frame with a callee's return address below it: the word `o(%rsp)` is at `o + 8`. Regions 1 to 3
are GOT slots, 4 the bytes `cnt`, 5 the buffer of the tables, then the lists that have a block. Ghosts: the capacity and
the address of the push list 30, 31, of the pull list 32, 33, of the count list 34, 35, of the tables 36, 37; the
lengths that the code keeps for later 38, 39, 53; the capacities and addresses of the table's four `Vec`s 40 to 47; the
column's index 48, the count so far 49, the column's header 50, its name's capacity, address and length 51 to 53.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HeapRun

@[expose] public section

/-- The label of the three bytes `cnt`. -/
def cntLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.43"

/-- The frame, the functions that the code calls through the GOT, and the bytes `cnt`. -/
def site : Site where
  fsz := 8
  size := 2896
  dirt := [(80, 136), (144, 160), (168, 176), (200, 208), (328, 352), (488, 592), (1272, 1296), (1352, 1384),
    (1720, 1744)]
  got := ["malloc", "free", "bcmp"]
  rod := [(cntLabel, 3)]

/-! ## The tables' numbers -/

/-- Table `t`'s columns, its pushes (as many as its pulls) and its count columns. -/
def nCol (t : Nat) : Nat := [15, 15, 8, 15, 14, 137].getD t 0
@[inherit_doc nCol] def nPush (t : Nat) : Nat := [5, 5, 3, 5, 6, 32].getD t 0
@[inherit_doc nCol] def nCnt (t : Nat) : Nat := [4, 4, 2, 4, 4, 31].getD t 0

/-- The entries of the push list (as many as the pull list's) and of the count list before table `t`. -/
def sPush (t : Nat) : Nat := [3, 8, 13, 16, 21, 27, 59].getD t 0
@[inherit_doc sPush] def sCnt (t : Nat) : Nat := [0, 4, 8, 10, 14, 18, 49].getD t 0

/-! ## The cuts' parts -/

/-- The word `o(%rsp)`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- **The lists' states at a cut**: for each list its number of entries, and the entries that its region covers, `0`
when the cut has no region for it. -/
structure Lens where
  a : Nat
  ra : Nat
  b : Nat
  rb : Nat
  c : Nat
  rc : Nat

namespace Lens

variable (l : Lens)

/-- The regions: the tables' buffer, then the lists'. -/
def rs : List (Nat × Nat) :=
  (37, 624) :: ((if l.ra = 0 then [] else [(31, 16 * l.ra)]) ++ (if l.rb = 0 then [] else [(33, 16 * l.rb)]) ++
    if l.rc = 0 then [] else [(35, 16 * l.rc)])

/-- The pull list's region, and the count list's. -/
def ib : Nat := if l.ra = 0 then 6 else 7
@[inherit_doc ib] def ic : Nat := if l.rb = 0 then l.ib else l.ib + 1

/-- The lists' addresses: a region's base, or a ghost. -/
def pa : Sym := if l.ra = 0 then .var 31 else .ptr 6 0
@[inherit_doc pa] def pb : Sym := if l.rb = 0 then .var 33 else .ptr l.ib 0
@[inherit_doc pa] def pc : Sym := if l.rc = 0 then .var 35 else .ptr l.ic 0

/-- The words of the frame that all cuts of the loop know: the lists' headers, the lengths kept for later, the tables'
capacity, first and last element. -/
def words : List Write :=
  [fw 1264 (.var 30), fw 1272 l.pa, fw 1280 (.lit l.a), fw 1712 (.var 32), fw 1720 l.pb, fw 1728 (.lit l.b),
    fw 320 (.var 34), fw 328 l.pc, fw 336 (.lit l.c), fw 72 (.var 38), fw 88 (.var 39), fw 136 (.var 54),
    fw 80 (.var 36), fw 96 (.ptr 5 0), fw 104 (.ptr 5 624)]

end Lens

/-- The 13 words of table `t`'s record, at `o` of region `r`. -/
def elemW (r o t : Nat) : List Write :=
  [⟨r, o, 8, .var 40⟩, ⟨r, o + 8, 8, .var 41⟩, ⟨r, o + 16, 8, .lit (nCol t)⟩, ⟨r, o + 24, 8, .var 42⟩,
    ⟨r, o + 32, 8, .var 43⟩, ⟨r, o + 40, 8, .lit (nCol t)⟩, ⟨r, o + 48, 8, .var 44⟩, ⟨r, o + 56, 8, .var 45⟩,
    ⟨r, o + 64, 8, .lit (nPush t)⟩, ⟨r, o + 72, 8, .var 46⟩, ⟨r, o + 80, 8, .var 47⟩, ⟨r, o + 88, 8, .lit (nPush t)⟩,
    ⟨r, o + 96, 8, .lit t⟩]

/-- The record in the frame, its columns' capacity, the next record. -/
def tabW (t : Nat) : List Write := elemW 0 488 t ++ [fw 160 (.var 40), fw 112 (.ptr 5 (104 * (t + 1) : Nat))]

/-- A cut of the loop. -/
def lcut (i : Nat) (l : Lens) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (rs : List (Nat × Nat) := []) (ro : List Nat := []) : Cut2 :=
  site.cut i regs (words ++ l.words) ret (l.rs ++ rs) (5 :: ro)

/-- The lists before table `t`, and with the push list, or both, extended by it. -/
def l0 (t : Nat) : Lens := ⟨sPush t, sPush t, sPush t, sPush t, sCnt t, sCnt t⟩
@[inherit_doc l0] def l1 (t : Nat) : Lens := { l0 t with a := sPush (t + 1), ra := sPush (t + 1) }
@[inherit_doc l0] def l2 (t : Nat) : Lens := { l1 t with b := sPush (t + 1), rb := sPush (t + 1) }

/-- **The loop's head**, before table `t`. -/
def cHead (t : Nat) : Cut2 := lcut 3801 (l0 t) [(.rax, .ptr 5 (104 * t : Nat)), (.r12, .ptr 5 0), (.r13, (l0 t).pa),
  (.rbp, .lit (sPush t)), (.r14, .lit (sPush t))] (elemW 5 (104 * t) t) (ret := 3839)

/-- The push list has room. -/
def cA1 (t : Nat) : Cut2 :=
  let l := { l0 t with ra := sPush (t + 1) }
  lcut 3823 l [(.r13, l.pa), (.rbp, .lit (sPush t)), (.r14, .lit (sPush t)), (.rbx, .lit (nPush t)),
    (.r10, .lit (t + 2))] (tabW t)

/-- It has none: before the call of `do_reserve_and_handle`. -/
def cA2 (t : Nat) : Cut2 := lcut 3831 { l0 t with ra := 0 }
  [(.rbp, .lit (sPush t)), (.rbx, .lit (nPush t)), (.r10, .lit (t + 2))] (tabW t) (ret := 3839)

/-- After the call; then with the new block. -/
def cA3 (t : Nat) (x : Bool) : Cut2 := lcut 3839 { l0 t with ra := cond x (sPush (t + 1)) 0 }
  [(.rbx, .lit (nPush t)), (.r14, .lit (t + 2))] (tabW t)

/-- **The push list is extended.** -/
def cB (t : Nat) : Cut2 := lcut 3926 (l1 t) [(.r13, (l1 t).pa), (.rbp, .lit (sPush (t + 1))), (.r14, .lit (sPush t)),
  (.r10, .lit (t + 2))] (tabW t) (ret := 3948)

/-- The pull list has room. -/
def cB1 (t : Nat) : Cut2 :=
  let l := { l1 t with rb := sPush (t + 1) }
  lcut 3931 l [(.r13, l.pa), (.rbp, .lit (sPush (t + 1))), (.r14, .lit (sPush t)), (.rbx, .lit (nPush t)),
    (.r10, .lit (t + 2))] (tabW t)

/-- It has none. -/
def cB2 (t : Nat) : Cut2 :=
  let l := { l1 t with rb := 0 }
  lcut 3940 l [(.r13, l.pa), (.rbp, .lit (sPush (t + 1))), (.r14, .lit (sPush t)), (.rbx, .lit (nPush t)),
    (.r10, .lit (t + 2))] (tabW t) (ret := 3948)

/-- After the call; then with the new block. -/
def cB3 (t : Nat) (x : Bool) : Cut2 :=
  let l := { l1 t with rb := cond x (sPush (t + 1)) 0 }
  lcut 3948 l [(.r13, l.pa), (.rbp, .lit (sPush (t + 1))), (.rbx, .lit (nPush t)), (.r15, .lit (t + 2))] (tabW t)

/-- **The pull list is extended.** -/
def cC (t : Nat) : Cut2 := lcut 4036 (l2 t) [(.r13, (l2 t).pa), (.rbp, .lit (sPush (t + 1))), (.r10, .lit (t + 2))]
  (fw 144 (.lit (sPush (t + 1))) :: tabW t)

/-- What the code keeps in the frame while it counts. -/
def cntW (t : Nat) : List Write :=
  fw 192 (.var 41) :: fw 120 (.lit (t + 2)) :: fw 144 (.lit (sPush (t + 1))) :: tabW t

/-- The region of a column's header. -/
def ih (t : Nat) : Nat := 5 + (l2 t).rs.length

/-- The registers of the count loop but RBP. -/
def cntR (t : Nat) : List (Reg64 × Sym) :=
  [(.r12, (l2 t).pa), (.r13, .lit (sPush (t + 1))), (.r14, .var 48), (.rbx, .var 49), (.r15, .lit (nCol t))]

/-- **A column of the count loop**, before anything is said of its name: its index in R14, the count in RBX, its header
at the last region. -/
def cN0 (t : Nat) : Cut2 :=
  lcut 4064 (l2 t) ((.rbp, .bin .add .W64 (.var 50) (.lit 16)) :: cntR t) (cntW t) (ret := 4055) (rs := [(50, 24)])
    (ro := [ih t])

/-- A column of the count loop, with its name's address and length. -/
def cN (t : Nat) : Cut2 :=
  lcut 4064 (l2 t) ((.rbp, .ptr (ih t) 16) :: cntR t)
    (⟨ih t, 8, 8, .var 52⟩ :: ⟨ih t, 16, 8, .var 53⟩ :: cntW t) (ret := 4055) (rs := [(50, 24)]) (ro := [ih t])

/-- After the comparison of its name's first bytes. -/
def cN1 (t : Nat) : Cut2 :=
  lcut 4055 (l2 t) ((.rbp, .ptr (ih t) 16) :: (.rax, .var 55) :: cntR t) (cntW t) (rs := [(50, 24)]) (ro := [ih t])

/-- **The end of the count loop.** -/
def cD0 (t : Nat) : Cut2 := lcut 4069 (l2 t) [(.r12, (l2 t).pa), (.r13, .lit (sPush (t + 1))), (.rbx, .var 49),
  (.r15, .lit (nCol t))] (cntW t)

/-- **The count is done.** -/
def cD (t : Nat) : Cut2 := lcut 4069 (l2 t) [(.r12, (l2 t).pa), (.r13, .lit (sPush (t + 1))),
  (.rbx, .lit (nCnt t)), (.r15, .lit (nCol t))] (cntW t)

/-- The count list has room. -/
def cC1 (t : Nat) : Cut2 :=
  let l := { l2 t with rc := sCnt (t + 1) }
  lcut 4075 l [(.r12, l.pa), (.r13, .lit (sPush (t + 1))), (.rbx, .lit (nCnt t)), (.r15, .lit (nCol t)),
    (.rsi, .lit (sCnt t))] (cntW t)

/-- It has none. -/
def cC2 (t : Nat) : Cut2 :=
  let l := { l2 t with rc := 0 }
  lcut 4115 l [(.r12, l.pa), (.r13, .lit (sPush (t + 1))), (.rbx, .lit (nCnt t)), (.r15, .lit (nCol t)),
    (.rsi, .lit (sCnt t))] (cntW t) (ret := 4121)

/-- After the call; then with the new block. -/
def cC3 (t : Nat) (x : Bool) : Cut2 :=
  let l := { l2 t with rc := cond x (sCnt (t + 1)) 0 }
  lcut 4121 l [(.r12, l.pa), (.r13, .lit (sPush (t + 1))), (.rbx, .lit (nCnt t)), (.r15, .lit (nCol t))] (cntW t)

/-- What the code keeps in the frame while it drops the table. -/
def dropW (t : Nat) : List Write := fw 192 (.var 41) :: fw 144 (.lit (sPush (t + 1))) :: tabW t

/-- The registers that the drops keep. -/
def dropR (t : Nat) : List (Reg64 × Sym) :=
  [(.r13, (l0 (t + 1)).pa), (.rbp, .lit (sPush (t + 1))), (.r12, .ptr 5 0)]

/-- **The count list is extended.** -/
def cE (t : Nat) : Cut2 := lcut 4202 (l0 (t + 1)) [(.r13, (l0 (t + 1)).pa), (.rbp, .lit (sPush (t + 1))),
  (.r14, .label "free"), (.r15, .lit (nCol t))] (dropW t)

/-- The region of a column's header while the names are freed. -/
def ig (t : Nat) : Nat := 5 + (l0 (t + 1)).rs.length

/-- **A name that is left**: R15 how many, the column's header at the last region. -/
def cF0 (t : Nat) : Cut2 :=
  lcut 4211 (l0 (t + 1)) ((.rbx, .bin .add .W64 (.var 50) (.lit 8)) :: (.r15, .var 48) :: (.r14, .label "free") ::
    dropR t) (dropW t) (ret := 4217) (rs := [(50, 24)]) (ro := [ig t])

/-- The same, with the name's capacity and address. -/
def cF (t : Nat) : Cut2 :=
  lcut 4211 (l0 (t + 1)) ((.rbx, .ptr (ig t) 8) :: (.r15, .var 48) :: (.r14, .label "free") :: dropR t)
    (⟨ig t, 0, 8, .var 51⟩ :: ⟨ig t, 8, 8, .var 52⟩ :: dropW t) (ret := 4217) (rs := [(50, 24)]) (ro := [ig t])

/-- After the `free` of the name. -/
def cF1 (t : Nat) : Cut2 :=
  lcut 4217 (l0 (t + 1)) ((.rbx, .ptr (ig t) 8) :: (.r15, .var 48) :: (.r14, .label "free") :: dropR t) (dropW t)
    (rs := [(50, 24)]) (ro := [ig t])

/-- **All names are freed**; then the columns' buffer; then the padding's. -/
def cG (t : Nat) : Cut2 := lcut 4093 (l0 (t + 1)) ((.r14, .label "free") :: dropR t) (dropW t) (ret := 4100)
@[inherit_doc cG] def cG1 (t : Nat) : Cut2 := lcut 4100 (l0 (t + 1)) ((.rbx, .ptr 5 (104 * (t + 1) : Nat)) ::
  (.r14, .label "free") :: dropR t) (dropW t) (ret := 4106)
@[inherit_doc cG] def cG2 (t : Nat) : Cut2 := lcut 4106 (l0 (t + 1)) ((.rbx, .ptr 5 (104 * (t + 1) : Nat)) ::
  dropR t) (dropW t) (ret := 4110)

/-- After the drop of the table's `Flushes`. -/
def cG3 (t : Nat) : Cut2 := lcut 4110 (l0 (t + 1)) ((.rbx, .ptr 5 (104 * (t + 1) : Nat)) :: dropR t)
  [fw 144 (.lit (sPush (t + 1)))]

/-- The loop's head, before anything is said of table `t`. -/
def cH (t : Nat) : Cut2 := lcut 3801 (l0 t) [(.rax, .ptr 5 (104 * t : Nat)), (.r12, .ptr 5 0), (.r13, (l0 t).pa),
  (.rbp, .lit (sPush t)), (.r14, .lit (sPush t))] [] (ret := 3839)

/-- **The end of the loop.** -/
def cX : Cut2 := lcut 4223 (l0 6) [(.rdi, .ptr 5 624), (.r12, .ptr 5 0), (.rbp, .lit 59), (.r14, .lit 59)] []
  (ret := 4230)

/-- After the drop of no table. -/
def cX1 : Cut2 := lcut 4230 (l0 6) [(.r12, .ptr 5 0), (.rbp, .lit 59), (.r14, .lit 59)] [] (ret := 4234)

/-- **The end**, after the `free` of the tables' buffer. -/
def cZ : Cut2 := site.cut 4234 [(.rbp, .lit 59), (.r14, .lit 59)]
  [fw 1264 (.var 30), fw 1272 (.var 31), fw 1712 (.var 32), fw 1720 (.var 33), fw 320 (.var 34), fw 328 (.var 35),
    fw 336 (.lit 49), fw 72 (.var 38), fw 88 (.var 39), fw 136 (.var 54)]

/-- The directives where a walk ends. -/
def cuts : List Nat :=
  [3801, 3823, 3831, 3926, 3931, 3940, 4036, 4064, 4069, 4075, 4115, 4202, 4211, 4093, 4100, 4106, 4223, 4234,
    3758, 3771]

/-- The code's jumps from 3748 to 4234, with the starts of its stops. -/
def jt : List (Nat × Nat) :=
  [(3757, 7235), (3770, 7858), (3798, 4218), (3805, 4223), (3822, 3831), (3824, 3924), (3826, 3844), (3830, 3906),
    (3843, 3827), (3846, 3849), (3848, 3883), (3878, 3867), (3880, 3921), (3882, 3906), (3903, 3898), (3905, 3921),
    (3919, 3914), (3930, 3940), (3932, 4033), (3935, 3953), (3939, 4016), (3952, 3936), (3955, 3958), (3957, 3992),
    (3987, 3976), (3989, 4031), (3991, 4016), (4012, 4007), (4015, 4033), (4029, 4024), (4038, 4088), (4047, 4064),
    (4063, 4069), (4066, 4049), (4068, 4058), (4074, 4115), (4079, 4200), (4083, 4129), (4087, 4184), (4096, 4100),
    (4102, 4106), (4113, 3801), (4114, 4221), (4128, 4084), (4131, 4134), (4133, 4162), (4157, 4146), (4159, 4198),
    (4161, 4184), (4180, 4175), (4183, 4200), (4196, 4191), (4205, 4211), (4210, 4093), (4213, 4207), (4217, 4207),
    (4220, 4223), (4231, 4234)]

/-- A walk from `A`: its calls return to the cut's directive, and each leaf passes `chk`. -/
def walkOk (A : Cut2) (chk : Leaf → Bool) : Bool :=
  match run ProverX64V3Clmul.Prove.CpuProveExecution.code jt cuts A.i A.S with
  | some lv => retsOk lv A.ret && lv.all chk
  | none => false

end

end ProverAsm.Layout.X64.Sources
