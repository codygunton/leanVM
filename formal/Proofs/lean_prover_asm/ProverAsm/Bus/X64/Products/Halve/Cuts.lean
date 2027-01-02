module

public import ProverAsm.Bus.X64.Products.Two.RunsCuts
import all ProverAsm.Bus.X64.Products.Two.RunsCuts

/-!
# The loops that halve a tree's runs of ones: their code (x86-64)

`coarsen(ones, 1)` is inlined at three places of a round's folds, with the same directives and with other registers and other places of the frame. `Hv` is one such place; `hv` has the three: the last round's fold (5529), the
runs of a folded tree (6413), and those of its pairs of rows (6504). The cuts are those of the loops over a tree's runs in a step of two levels (`Two/RunsCuts.lean`), whose shift is a register; here the shift is one, in
the code.
-/

namespace ProverAsm.Bus.X64.Products.Halve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Two
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- One place of the loops: its directives, its registers, its places of the frame. -/
structure Hv where
  head : Nat
  ret1 : Nat
  loop : Nat
  push : Nat
  ret2 : Nat
  fin : Nat
  /-- In the first loop: the next run, the bytes of the runs that are left, their end, the bounds of the kept run. -/
  at1 : Reg64
  left : Reg64
  end1 : Reg64
  lo1 : Reg64
  hi1 : Reg64
  /-- In the second loop: the next run, the run after it, the bounds of the run, the number of the kept ones, the new capacity. -/
  next : Reg64
  after : Reg64
  lo : Reg64
  hi : Reg64
  len : Reg64
  cap : Reg64
  /-- The frame's words for the runs' end and for the one register that a call does not keep: the next run if `keptNext`, else the number of the kept ones. -/
  oEnd : Nat
  oKept : Nat
  keptNext : Bool
  /-- The ranges of the frame that the call of `__rust_realloc` writes. -/
  wg : List (Nat × Nat)
  /-- Where the calls of `handle_error` return to, for a refused `malloc` and a refused `__rust_realloc`. -/
  err1 : Nat
  err2 : Nat
  /-- A register that has a word of the frame, at the start and at the end. -/
  back : Option (Reg64 × Nat)

/-- The ranges of the frame that the loops write. -/
def Hv.wr (C : Hv) : List (Nat × Nat) := (C.oEnd, C.oEnd + 8) :: C.wg

/-- The three places. -/
def hv : Nat → Hv
  | 0 => ⟨5529, 5546, 5553, 5566, 5590, 5616, .rcx, .rax, .rdx, .r14, .r15, .rbx, .r14, .r12, .r15, .rdi, .rbx, 336, 2848, false, [(2840, 2864), (2872, 2880)], 9207, 8804, some (.r12, 48)⟩
  | 1 => ⟨6413, 6431, 6438, 6451, 6475, 6498, .rcx, .rax, .rdx, .rbx, .r14, .r15, .rdi, .r12, .rbx, .r14, .r15, 128, 96, true, [(96, 104), (160, 168), (224, 232), (304, 312)], 9286, 8880, none⟩
  | _ => ⟨6504, 6522, 6529, 6542, 6566, 6589, .rax, .r14, .rcx, .rbx, .r12, .r15, .r12, .r14, .rbx, .rdi, .r15, 128, 96, false, [(96, 104), (160, 168), (224, 232), (304, 312)], 9296, 8890, none⟩

/-- The cuts where a walk stops. The last six are the calls of `__rust_alloc` for an empty `Vec` and the capacity panics. None of the six is reached. -/
def cuts : List Nat := [5529, 5553, 5566, 5616, 6413, 6438, 6451, 6498, 6504, 6529, 6542, 6589, 5591, 6476, 6567, 8794, 8871, 8881]

/-- The word for `back`'s register, ghost 32. -/
def backW (C : Hv) : List Write := C.back.toList.map fun p ↦ fw p.2 (.var 32)

/-- **The first loop's head with a run left** in region 1, its bounds ghosts 23 and 24. The bytes that are left are ghost 25, the runs' end ghost 20. Region 2 is the GOT slot of `malloc`. -/
def atRun (C : Hv) : Cut2 where
  i := C.head
  rs := [(17, frameSize), (18, 16), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (C.at1, .ptr 1 0), (C.left, .var 25), (C.end1, .var 20)]
  words := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨2, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]
  ret := C.ret1

/-- **No run is left** in the first loop: none was kept. -/
def atNone (C : Hv) : Cut2 where
  i := C.head
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (C.left, .lit 0)]
  words := []

/-- **`malloc` returned** the block in region 1. The kept run is ghosts 30 and 31, the next run ghost 26. -/
def atOk (C : Hv) : Cut2 where
  i := C.ret1
  rs := [(17, frameSize), (18, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (C.lo1, .var 30), (C.hi1, .var 31), (C.next, .var 26)]
  words := [fw C.oEnd (.var 20)]
  ret := C.err1

/-- **`malloc` was refused.** -/
def atNull (C : Hv) : Cut2 where
  i := C.ret1
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := C.err1

/-- The registers that the second loop keeps: the block ghost 27, the number of the kept runs ghost 28, the capacity ghost 29. -/
def vecR (C : Hv) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .var 27), (C.len, .var 28), (.rsi, .var 29), (.rdx, .var 20)]

/-- **The second loop's head with a run left.** -/
def atLoop (C : Hv) : Cut2 where
  i := C.loop
  rs := [(17, frameSize), (18, 16)]
  regs := (C.next, .ptr 1 0) :: vecR C
  words := [⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩]
  ro := [1]

/-- **The second loop's head with no run left.** -/
def atEnd (C : Hv) : Cut2 where
  i := C.loop
  rs := [(17, frameSize)]
  regs := (C.next, .var 20) :: vecR C
  words := backW C

/-- **A run to keep**, ghosts 30 and 31, and room for it in region 1. -/
def atPush (C : Hv) : Cut2 where
  i := C.push
  rs := [(17, frameSize), (18, 16)]
  regs := [(C.after, .var 26), (C.lo, .var 30), (C.hi, .var 31)] ++ vecR C
  words := []
  aliases := slotA
  ret := C.ret2

/-- **A run to keep, and no room for it.** -/
def atFull (C : Hv) : Cut2 where
  i := C.push
  rs := [(17, frameSize)]
  regs := [(C.after, .var 26), (C.lo, .var 30), (C.hi, .var 31), (.rsp, .ptr 0 8), (.rax, .var 27), (C.len, .var 28), (.rsi, .var 28), (.rdx, .var 20)]
  words := []
  ret := C.ret2

/-- The register that a call does not keep, with its value, and the one that it keeps. -/
def lostV (C : Hv) : Sym := if C.keptNext then .var 26 else .var 28
@[inherit_doc lostV] def stayR (C : Hv) : Reg64 × Sym := if C.keptNext then (C.len, .var 28) else (C.after, .var 26)

/-- **`__rust_realloc` returned** the block at ghost 27, with room in region 1. The new capacity is ghost 29. -/
def atGrew (C : Hv) : Cut2 where
  i := C.ret2
  rs := [(17, frameSize), (18, 16)]
  regs := [(.rax, .var 27), (.rsp, .ptr 0 8), stayR C, (C.lo, .var 30), (C.hi, .var 31), (C.cap, .var 29)]
  words := [fw C.oKept (lostV C), fw C.oEnd (.var 20)]
  aliases := slotA
  ret := C.err2

/-- **`__rust_realloc` was refused.** -/
def atStuck (C : Hv) : Cut2 where
  i := C.ret2
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := C.err2

/-! ## What the walks give -/

/-- A run halved: the first bound rounded up, the second down. -/
def loS : Sym := .bin .sub .W64 (.var 23) (.bin .shr .W64 (.var 23) (.lit 1))
@[inherit_doc loS] def hiS : Sym := .bin .shr .W64 (.var 24) (.lit 1)

/-- Whether it is empty. -/
def skipC : SBool := .not (.cmp .ult .W64 loS hiS)

/-- The registers at the second loop's head, with the next run at `q`, the `Vec`'s address `a`, its length `n` and its capacity `c`. -/
def loopR (C : Hv) (q a n c : Sym) : List (Reg64 × Sym) := [(C.next, q), (.rax, a), (C.len, n), (.rsi, c), (.rdx, .var 20)] ++ both

/-- `back`'s register is as it was. -/
def backK (C : Hv) : List (Reg64 × Sym) := C.back.toList.map fun p ↦ (p.1, .reg p.1)

def wRun (C : Hv) : List Want :=
  [{ dead := true, conds := [(zeroC (.var 25), true)] },
    { stop := some (.at C.head), conds := [(skipC, true)], regs := [(C.at1, .ptr 1 16), (C.left, .bin .add .W64 (.lit 18446744073709551600) (.var 25)), (C.end1, .var 20)] ++ both ++ backK C },
    { call := true, stop := some (.call "malloc" C.ret1), conds := [(skipC, false)], regs := [(.rdi, .lit 64), (C.lo1, loS), (C.hi1, hiS), (C.next, .ptr 1 16)] ++ both, wr := [(C.oEnd, C.oEnd + 8)], words := [(C.oEnd, .var 20)] }]

/-- The end, with the `Vec`'s capacity `c`, its address `a` and its length `n`. -/
def finR (C : Hv) (a n c : Sym) : List (Reg64 × Sym) := [(.rax, a), (C.len, n), (.rsi, c)] ++ both

def wNone (C : Hv) : List Want := [{ stop := some (.at C.fin), regs := finR C (.lit 8) (.lit 0) (.lit 0) ++ backK C }]

/-- The leaf where the run is stored. -/
def stored (C : Hv) (q a n c : Sym) : Want := { stop := some (.at C.loop), regs := loopR C q a n c, wrR := [(1, 0, 16)], wordsR := [(1, 0, .var 30), (1, 8, .var 31)] }

def wOk (C : Hv) : List Want := [{ dead := true, conds := [(zeroC (.ptr 1 0), true)] }, stored C (.var 26) (.ptr 1 0) (.lit 1) (.lit 4)]

def wNull (C : Hv) : List Want := [{ call := true, stop := some (.call errL C.err1), regs := (.rdi, .lit 8) :: both }]

def wLoop (C : Hv) : List Want :=
  [{ dead := true, conds := [(.cmp .eq .W64 (.ptr 1 0) (.var 20), true)] }, { stop := some (.at C.loop), conds := [(skipC, true)], regs := loopR C (.ptr 1 16) (.var 27) (.var 28) (.var 29) },
    { stop := some (.at C.push), conds := [(skipC, false)], regs := [(C.after, .ptr 1 16), (C.lo, loS), (C.hi, hiS), (.rax, .var 27), (C.len, .var 28), (.rsi, .var 29), (.rdx, .var 20)] ++ both }]

def wEnd (C : Hv) : List Want :=
  [{ stop := some (.at C.fin), regs := finR C (.var 27) (.var 28) (.var 29) ++ C.back.toList.map fun p ↦ (p.1, .var 32) }, { dead := true, conds := [(.cmp .eq .W64 (.var 20) (.var 20), false)] }]

def wPush (C : Hv) : List Want := [stored C (.var 26) (.var 27) (.bin .add .W64 (.var 28) (.lit 1)) (.var 29), { dead := true, conds := [(roomC (.var 29), false)] }]

def wFull (C : Hv) : List Want :=
  [{ dead := true, conds := [(roomC (.var 28), true)] }, { dead := true, conds := [(tooC, true)] }, { dead := true, conds := [(zeroC (.var 28), true)] },
    { call := true, stop := some (.call rustReallocLabel C.ret2), wr := C.wg, words := [(C.oKept, lostV C)]
      regs := [(.rdi, .var 27), stayR C, (C.lo, .var 30), (C.hi, .var 31), (C.cap, capS), (.rsi, .bin .shl .W64 (.var 28) (.lit 4)), (.rdx, .lit 8), (.rcx, .bin .shl .W64 capS (.lit 4))] ++ both }]

def wGrew (C : Hv) : List Want := [{ dead := true, conds := [(zeroC (.var 27), true)] }, stored C (.var 26) (.var 27) (.bin .add .W64 (.var 28) (.lit 1)) (.var 29)]

def wStuck (C : Hv) : List Want := [{ call := true, stop := some (.call errL C.err2), regs := (.rdi, .lit 8) :: both, wr := [(640, 648), (672, 680), (1216, 1224), (1472, 1480), (1712, 1720)] }]

end

end ProverAsm.Bus.X64.Products.Halve
