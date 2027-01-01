module

public import ProverAsm.Bus.X64.Products.Kit.Want
public import ProverAsm.Contract.Bus.Callees
public import Elf.X64.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# The loops that halve a tree's runs of ones: their code

`coarsen(ones, 1)` is inlined in `prove_products_with` at several places, always with the same directives and with other registers and other places of the frame. `CoC` is one such place and its cuts.

| cut | place | state |
|---|---|---|
| `h1`, `h1e` | `head` | no run is kept yet; a run is left, or none |
| `m`, `mz` | `ret1` | `malloc` of four runs returned, or was refused |
| `h2`, `h2e` | `loop` | some runs are kept; a run is left, or none |
| `p`, `g` | `push` | a run is to be kept; the `Vec` has room, or is full |
| `r`, `rz` | `ret2` | `__rust_realloc` returned, or was refused |

The end is `fin`, with the `Vec`'s capacity in RSI, its address in RAX and its length in `len`.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

/-- One place of the loops: its directives, its registers, its places of the frame. -/
structure CoC where
  head : Nat
  ret1 : Nat
  loop : Nat
  push : Nat
  ret2 : Nat
  fin : Nat
  jt : List (Nat × Nat)
  /-- The start of the call of `__rust_alloc` for an empty `Vec`, which is not reached. -/
  grow0 : Nat
  /-- The start of the capacity panic, which is not reached. -/
  panic : Nat
  /-- In the first loop: the next run, the bytes of the runs that are left, their end. -/
  at1 : Reg64
  left : Reg64
  end1 : Reg64
  /-- The bounds of the run in the first loop, and the next run after it. -/
  lo1 : Reg64
  hi1 : Reg64
  /-- In the second loop: the next run, the run after it, the bounds of the run, the number of the kept ones, the new capacity. -/
  next : Reg64
  after : Reg64
  lo : Reg64
  hi : Reg64
  len : Reg64
  cap : Reg64
  /-- The words for the runs' end, for the register `kept` in a call, and for the new block's bytes. -/
  oEnd : Nat
  oKept : Nat
  oBytes : Nat
  /-- Whether `oKept` has the next run, and not the number of the kept ones. -/
  keptNext : Bool
  /-- The ranges of the frame that the loops write. -/
  wr : List (Nat × Nat)
  /-- Where the calls of `handle_error` return to, for a refused `malloc` and a refused `__rust_realloc`. -/
  err1 : Nat
  err2 : Nat
  /-- The range of the frame that the second of them writes. -/
  wrErr : List (Nat × Nat)
  /-- A register that the end has from a word of the frame, which has its value at the start. -/
  back : Option (Reg64 × Nat)

namespace CoC

variable (C : CoC)

/-- What no loop changes: RBP, ghost 18, and R13. -/
def keepR : List (Reg64 × Sym) := [(.rbp, .var 18), (.r13, .lit 576460752303423488)]

/-- A cut with the registers `rs`, the regions `xs` and the words `ws`. The value for `back` is ghost 31. -/
def cut (i ret : Nat) (rs : List (Reg64 × Sym)) (xs : List (Nat × Nat)) (ws : List Write) : Cut2 where
  i := i
  rs := (17, 3080) :: xs
  regs := (.rsp, .ptr 0 8) :: (keepR ++ rs)
  words := ws ++ C.back.toList.map fun p ↦ fw p.2 (.var 31)
  ret := ret

/-- `back`'s register with its value. -/
def backR : List (Reg64 × Sym) := C.back.toList.map fun p ↦ (p.1, .var 31)

/-- The bounds of a run in region 1, ghosts 22 and 25, and its halves, rounded up and down. -/
def runW : List Write := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 25⟩]

/-- The first loop's head with a run left, at ghost 24. The bytes that are left are ghost 20, their end ghost 21. Region 2 is the GOT slot of `malloc`. -/
def h1 : Cut2 :=
  { cut C C.head C.ret1 ([(C.at1, .ptr 1 0), (C.left, .var 20), (C.end1, .var 21)] ++ C.backR) [(24, 16), (23, 8)] (runW ++ [⟨2, 0, 8, .label "malloc"⟩]) with
    labels := [(gotLabel "malloc", 2)], ro := [1, 2] }

/-- The first loop's head with no run left. -/
def h1e : Cut2 := cut C C.head 0 ([(C.at1, .var 24), (C.left, .lit 0), (C.end1, .var 21)] ++ C.backR) [] []

/-- `malloc` returned the block in region 1. The run's bounds are ghosts 22 and 25, the next run ghost 24. -/
def m : Cut2 := cut C C.ret1 C.err1 [(.rax, .ptr 1 0), (C.lo1, .var 22), (C.hi1, .var 25), (C.next, .var 24)] [(26, 64)] [fw C.oEnd (.var 21)]

/-- `malloc` was refused. -/
def mz : Cut2 := cut C C.ret1 C.err1 [(.rax, .lit 0), (C.lo1, .var 22), (C.hi1, .var 25), (C.next, .var 24)] [] [fw C.oEnd (.var 21)]

/-- The registers that the second loop keeps: the block ghost 26, the number of the kept runs ghost 27, the capacity ghost 28. -/
def vecR : List (Reg64 × Sym) := [(.rdx, .var 21), (.rax, .var 26), (C.len, .var 27), (.rsi, .var 28)]

/-- The second loop's head with a run left. -/
def h2 : Cut2 := { cut C C.loop 0 ((C.next, .ptr 1 0) :: C.vecR) [(24, 16)] runW with ro := [1] }

/-- The second loop's head with no run left. -/
def h2e : Cut2 := cut C C.loop 0 ((C.next, .var 21) :: C.vecR) [] []

/-- The place of the run that comes next in the `Vec`. -/
def slotA : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 26) (.bin .shl .W64 (.var 27) (.lit 4)), 1, 0)]

/-- A run to keep, and room for it in region 1. -/
def p : Cut2 := { cut C C.push 0 ([(C.after, .var 24), (C.lo, .var 22), (C.hi, .var 25)] ++ C.vecR) [(29, 16)] [] with aliases := slotA }

/-- A run to keep, and no room for it: the number of the kept runs is the capacity. -/
def g : Cut2 := cut C C.push C.ret2 [(C.after, .var 24), (C.lo, .var 22), (C.hi, .var 25), (.rdx, .var 21), (.rax, .var 26), (C.len, .var 27), (.rsi, .var 27)] [] []

/-- What the call of `__rust_realloc` keeps: the new capacity is ghost 28. -/
def rR : List (Reg64 × Sym) := [(C.lo, .var 22), (C.hi, .var 25), (C.cap, .var 28), if C.keptNext then (C.len, .var 27) else (C.after, .var 24)]

@[inherit_doc rR] def rW : List Write := [fw C.oEnd (.var 21), fw C.oKept (if C.keptNext then .var 24 else .var 27), fw C.oBytes (.var 30)]

/-- `__rust_realloc` returned the block at ghost 26, with room in region 1. -/
def r : Cut2 := { cut C C.ret2 C.err2 ((.rax, .var 26) :: C.rR) [(29, 16)] C.rW with aliases := slotA }

/-- `__rust_realloc` was refused. -/
def rz : Cut2 := cut C C.ret2 C.err2 ((.rax, .lit 0) :: C.rR) [] C.rW

/-- The cuts where a walk stops. -/
def cuts : List Nat := [C.head, C.loop, C.push, C.fin, C.grow0, C.panic]

/-! ### What the walks end with -/

/-- A run's halves: the first bound rounded up, the second down. -/
def loS : Sym := .bin .sub .W64 (.var 22) (.bin .shr .W64 (.var 22) (.lit 1))

@[inherit_doc loS] def hiS : Sym := .bin .shr .W64 (.var 25) (.lit 1)

/-- Whether the halved run is empty. -/
def skipC : SBool := .not (.cmp .ult .W64 loS hiS)

/-- Whether the word `x` is zero, as `test` has it. -/
def zeroC (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- The second loop's head, with the `Vec`'s address `a`, its length `n` and its capacity `c`, and the next run at `q`. -/
def loopR (q a n c : Sym) : List (Reg64 × Sym) := [(C.next, q), (.rdx, .var 21), (.rax, a), (C.len, n), (.rsi, c)]

/-- The end, with the `Vec`'s capacity `c`, its address `a` and its length `n`. -/
def finW (conds : List (SBool × Bool)) (c a n : Sym) : Want :=
  { stop := some (.at C.fin), conds := conds, regs := keepR ++ [(.rsi, c), (.rax, a), (C.len, n)] ++ C.backR }

def h1W : List Want :=
  [{ dead := true, conds := [(zeroC (.var 20), true)] },
    { stop := some (.at C.head), conds := [(skipC, true)],
      regs := keepR ++ [(C.at1, .ptr 1 16), (C.left, .bin .add .W64 (.lit 18446744073709551600) (.var 20)), (C.end1, .var 21)] ++ C.backR },
    { call := true, stop := some (.call "malloc" C.ret1), conds := [(skipC, false)], regs := keepR ++ [(.rdi, .lit 64), (C.lo1, loS), (C.hi1, hiS), (C.next, .ptr 1 16)], wr := [(C.oEnd, C.oEnd + 8)],
      words := [(C.oEnd, .var 21)] }]

def h1eW : List Want := [C.finW [] (.lit 0) (.lit 8) (.lit 0)]

def mW : List Want :=
  [{ dead := true, conds := [(zeroC (.ptr 1 0), true)] },
    { stop := some (.at C.loop), regs := keepR ++ C.loopR (.var 24) (.ptr 1 0) (.lit 1) (.lit 4), wrR := [(1, 0, 16)], wordsR := [(1, 0, .var 22), (1, 8, .var 25)] }]

/-- The label of the code for a refused allocation. -/
def errL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

def mzW : List Want := [{ call := true, stop := some (.call errL C.err1), regs := [(.rdi, .lit 8)] }]

def h2W : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 (.ptr 1 0) (.var 21), true)] },
    { stop := some (.at C.loop), conds := [(skipC, true)], regs := keepR ++ C.loopR (.ptr 1 16) (.var 26) (.var 27) (.var 28) },
    { stop := some (.at C.push), conds := [(skipC, false)], regs := keepR ++ [(C.after, .ptr 1 16), (C.lo, loS), (C.hi, hiS), (.rdx, .var 21), (.rax, .var 26), (C.len, .var 27), (.rsi, .var 28)] }]

def h2eW : List Want := [C.finW [] (.var 28) (.var 26) (.var 27), { dead := true, conds := [(.cmp .eq .W64 (.var 21) (.var 21), false)] }]

/-- The leaf where the run is stored. -/
def pushW (conds : List (SBool × Bool)) : Want :=
  { stop := some (.at C.loop), conds := conds, regs := keepR ++ C.loopR (.var 24) (.var 26) (.bin .add .W64 (.var 27) (.lit 1)) (.var 28), wrR := [(1, 0, 16)], wordsR := [(1, 0, .var 22), (1, 8, .var 25)] }

def pW : List Want := [C.pushW [], { dead := true, conds := [(.not (.cmp .eq .W64 (.var 27) (.var 28)), false)] }]

/-- The doubled capacity, and the new one. -/
def twiceS : Sym := .ite (zeroC (.var 27)) (.lit 1) (.bin .add .W64 (.var 27) (.var 27))

@[inherit_doc twiceS] def capS : Sym := .ite (.cmp .ult .W64 twiceS (.lit 5)) (.lit 4) twiceS

/-- Whether the doubled capacity is above the greatest one. -/
def overC : SBool := .and (.not (.cmp .ult .W64 twiceS (.lit 576460752303423487))) (.not (.cmp .eq .W64 twiceS (.lit 576460752303423487)))

def gW : List Want :=
  [{ dead := true, conds := [(.not (.cmp .eq .W64 (.var 27) (.var 27)), true)] }, { dead := true, conds := [(overC, true)] }, { dead := true, conds := [(zeroC (.var 27), true)] },
    { call := true, stop := some (.call rustReallocLabel C.ret2),
      regs := keepR ++ [(.rdi, .var 26), (.rsi, .bin .shl .W64 (.var 27) (.lit 4)), (.rdx, .lit 8), (.rcx, .bin .shl .W64 capS (.lit 4)), (C.lo, .var 22), (C.hi, .var 25), (C.cap, capS),
        if C.keptNext then (C.len, .var 27) else (C.after, .var 24)],
      wr := C.wr, words := [(C.oKept, if C.keptNext then .var 24 else .var 27), (C.oBytes, .bin .shl .W64 capS (.lit 4))] }]

def rWs : List Want := [{ dead := true, conds := [(zeroC (.var 26), true)] }, C.pushW []]

def rzW : List Want := [{ call := true, stop := some (.call errL C.err2), regs := [(.rdi, .lit 8)], wr := C.wrErr }]

/-- The walk from the cut `A` ends as `ws` has it. -/
def walk (A : Cut2) (ws : List Want) : Bool := walkOk code C.jt C.cuts A ws

/-- **The code at this place is that of the loops.** -/
structure Ok : Prop where
  h1 : C.walk C.h1 C.h1W = true
  h1e : C.walk C.h1e C.h1eW = true
  m : C.walk C.m C.mW = true
  mz : C.walk C.mz C.mzW = true
  h2 : C.walk C.h2 C.h2W = true
  h2e : C.walk C.h2e C.h2eW = true
  p : C.walk C.p C.pW = true
  g : C.walk C.g C.gW = true
  r : C.walk C.r C.rWs = true
  rz : C.walk C.rz C.rzW = true
  /-- The frame's words are written, and the one for `back` is not. -/
  wr : C.oEnd + 8 ≤ 3072 ∧ C.oKept + 8 ≤ 3072 ∧ C.oBytes + 8 ≤ 3072 ∧ (C.oEnd, C.oEnd + 8) ∈ C.wr ∧ (∀ p ∈ C.back.toList, clear C.wr p.2 = true ∧ p.2 + 8 ≤ 3072)
  /-- `C.gW`'s writes leave the word for the runs' end. -/
  calls1 : (callsIn code 0 code.length).contains (C.ret1 - 1, some "malloc@GOTPCREL") = true
  calls2 : (callsIn code 0 code.length).contains (C.ret2 - 1, some rustReallocLabel) = true
  rets : 0 < C.ret1 ∧ 0 < C.ret2

end CoC

/-- The loops of the last round. -/
def lastCo : CoC where
  head := 5529
  ret1 := 5546
  loop := 5553
  push := 5566
  ret2 := 5590
  fin := 5616
  jt := [(5531, 5609), (5542, 5529), (5547, 9203), (5555, 5614), (5565, 5553), (5567, 5601), (5579, 8794), (5585, 5591), (5590, 5595), (5599, 9276), (5608, 5553), (5613, 5616), (9281, 8796)]
  grow0 := 5591
  panic := 8794
  at1 := .rcx
  left := .rax
  end1 := .rdx
  lo1 := .r14
  hi1 := .r15
  next := .rbx
  after := .r14
  lo := .r12
  hi := .r15
  len := .rdi
  cap := .rbx
  oEnd := 336
  oKept := 2848
  oBytes := 2840
  keptNext := false
  wr := [(336, 344), (2840, 2880)]
  err1 := 9207
  err2 := 8804
  wrErr := [(640, 648), (672, 680), (1472, 1480)]
  back := some (.r12, 48)

/-- The loops for the runs of the folded tree. -/
def rowsCo : CoC where
  head := 6413
  ret1 := 6431
  loop := 6438
  push := 6451
  ret2 := 6475
  fin := 6498
  jt := [(6415, 6494), (6426, 6413), (6432, 9282), (6440, 6498), (6450, 6438), (6452, 6486), (6464, 8871), (6470, 6476), (6475, 6480), (6484, 9297), (6493, 6438), (9302, 8873)]
  grow0 := 6476
  panic := 8871
  at1 := .rcx
  left := .rax
  end1 := .rdx
  lo1 := .rbx
  hi1 := .r14
  next := .r15
  after := .rdi
  lo := .r12
  hi := .rbx
  len := .r14
  cap := .r15
  oEnd := 128
  oKept := 96
  oBytes := 304
  keptNext := true
  wr := [(96, 104), (128, 136), (160, 168), (224, 232), (304, 312)]
  err1 := 9286
  err2 := 8880
  wrErr := [(1216, 1224), (1472, 1480), (1712, 1720)]
  back := none

/-- The loops for the runs of its pairs of rows. -/
def pairsCo : CoC where
  head := 6504
  ret1 := 6522
  loop := 6529
  push := 6542
  ret2 := 6566
  fin := 6589
  jt := [(6506, 6585), (6517, 6504), (6523, 9292), (6531, 6589), (6541, 6529), (6543, 6577), (6555, 8881), (6561, 6567), (6566, 6571), (6575, 9303), (6584, 6529), (9308, 8883)]
  grow0 := 6567
  panic := 8881
  at1 := .rax
  left := .r14
  end1 := .rcx
  lo1 := .rbx
  hi1 := .r12
  next := .r15
  after := .r12
  lo := .r14
  hi := .rbx
  len := .rdi
  cap := .r15
  oEnd := 128
  oKept := 96
  oBytes := 304
  keptNext := false
  wr := [(96, 104), (128, 136), (160, 168), (224, 232), (304, 312)]
  err1 := 9296
  err2 := 8890
  wrErr := [(1216, 1224), (1472, 1480), (1712, 1720)]
  back := none

end

end ProverAsm.Bus.X64.Products.Kit
