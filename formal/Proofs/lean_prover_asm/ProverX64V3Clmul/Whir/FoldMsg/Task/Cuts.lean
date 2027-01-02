module

public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Contract

/-!
# `fold_and_msg_lsb`'s chunk closure: its cuts (x86-64)

The frame has `12752` bytes below the return address: six pushed registers, `12680` bytes, and the three words that a call of the inner closure pushes, so the code's `o(%rsp)` is
byte `o + 24` of region `0`. The other regions: `1` the environment, `2` the second length above the return address, `3` the stream flag, `4` `memcpy`'s GOT slot.

The cuts: `cE`; `cL` a stage's start; `cC`, `cR` the call of the inner closure and its return, with the stage's output in the chunks (`h = false`) or, to be streamed, in the
frame (`h = true`); `cA` the stage done. A stage in the frame is copied to the first chunk and then to the second by one text: `cH` after the `memcpy` of the bytes before a
line, `cI` at the loop over the lines, `cJ` after it, `cK` after the `memcpy` of the rest.

Ghosts: `18` to `20` the bases of `2` to `4`; `30` to `33` the addresses of `f` and `b`, their length, and the scalar's address, `36` the flag. `56` to `59` the arguments of a
call; `60` to `73` a stage's registers and words; `74` to `79` a copy's, `102` to `105` its loop's; `80` to `91` the sums, `90 + 30` on those of a stage.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

abbrev fsz : Nat := 12752

def rsB : List (Nat × Nat) := [(17, 12760), (4, 48), (18, 8), (19, 1), (20, 8)]
def roB : List Nat := [1, 2, 3, 4]
def labsB : List (Label × Nat) := [(gotLabel "memcpy", 4)]

/-- The words that the function finds. -/
def inW : List Write :=
  [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 32⟩, ⟨1, 16, 8, .var 33⟩, ⟨1, 24, 8, .var 31⟩, ⟨1, 32, 8, .var 32⟩, ⟨1, 40, 8, .ptr 3 0⟩, ⟨2, 0, 8, .var 8⟩, ⟨3, 0, 1, .var 36⟩,
    ⟨4, 0, 8, .label "memcpy"⟩]

def savedW : List Write :=
  [⟨0, 12752, 8, .var 16⟩, ⟨0, 12744, 8, .var 7⟩, ⟨0, 12736, 8, .var 15⟩, ⟨0, 12728, 8, .var 14⟩, ⟨0, 12720, 8, .var 13⟩, ⟨0, 12712, 8, .var 12⟩, ⟨0, 12704, 8, .var 1⟩]

def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 12752)]
/-- The frame below the buffers. -/
def dirtyL : List (Nat × Nat × Nat) := [(0, 0, 416)]
/-- And below the saved registers. -/
def dirtyS : List (Nat × Nat × Nat) := [(0, 0, 320)]

/-- The code finds the second length by the stack pointer. -/
def argA : List (Sym × Nat × Int) := [(.ptr 0 12760, 2, 0)]

/-- **The entry.** -/
def cE : Cut2 :=
  { Cut2.entry fsz rsB.tail [] inW 0 roB with labels := labsB, aliases := argA }

/-- A cut past the entry, RSP at the offset `sp` of the frame. -/
def mk (i : Nat) (sp : Int) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 :=
  { i, rs := rsB, ro := roB, born := [], labels := labsB, dirty := dirtyF, aliases := argA, regs := (.rsp, .ptr 0 sp) :: regs, words := words ++ (savedW ++ inW) }

/-- The cut with the place where its call returns. -/
def toRet (i : Nat) (c : Cut2) : Cut2 := { c with ret := i }

def shlS (a : Sym) (n : Nat) : Sym := .bin .shl .W64 a (.lit n)
/-- The chunk's first element. -/
def baseS : Sym := shlS (.var 3) 11

/-- Twelve words from byte `o` of the frame, the ghosts from `v` on. -/
def sumW (o v : Nat) : List Write := (List.range 4).map fun j ↦ ⟨0, o + 8 * j, 8, .var (v + j)⟩

/-- The words that all stages keep: the arguments, and the environment's first five words. -/
def keepW : List Write :=
  [⟨0, 104, 8, .var 5⟩, ⟨0, 136, 8, .ptr 3 0⟩, ⟨0, 56, 8, .var 2⟩, ⟨0, 48, 8, baseS⟩, ⟨0, 112, 8, .var 8⟩, ⟨0, 40, 8, .var 9⟩,
    ⟨0, 280, 8, .var 30⟩, ⟨0, 288, 8, .var 32⟩, ⟨0, 296, 8, .var 33⟩, ⟨0, 304, 8, .var 31⟩, ⟨0, 312, 8, .var 32⟩]

/-- The stages left, the four places that move with the stage, and the sums. -/
def loopW : List Write :=
  [⟨0, 96, 8, .var 66⟩, ⟨0, 88, 8, .var 67⟩, ⟨0, 72, 8, .var 68⟩, ⟨0, 64, 8, .var 69⟩, ⟨0, 80, 8, .var 70⟩] ++ (sumW 248 80 ++ sumW 216 84 ++ sumW 184 88) ++ keepW

/-- **A stage's start.** -/
def cL : Cut2 :=
  mk 98 24 [(.rcx, .var 60), (.rbp, .var 61), (.rdi, .var 62), (.r15, .var 63), (.rsi, .var 64), (.r13, .var 65), (.rbx, .var 8), (.r12, .var 9), (.rdx, baseS)] loopW

/-- The stage's registers, in the frame. -/
def spillW : List Write := [⟨0, 144, 8, .var 60⟩, ⟨0, 152, 8, .var 61⟩, ⟨0, 160, 8, .var 62⟩, ⟨0, 168, 8, .var 63⟩, ⟨0, 176, 8, .var 64⟩, ⟨0, 32, 8, .var 65⟩]

/-- The registers that the call keeps. -/
def stageR (h : Bool) : List (Reg64 × Sym) :=
  [(.rbx, .var 8), (.r12, .var 9), (.r13, .var 65), (.r14, .var 73)] ++ if h then [(.r15, .var 71), (.rbp, .var 72)] else []

/-- **The call of the inner closure.** -/
def cC (h : Bool) : Cut2 :=
  toRet (if h then 140 else 253) <| mk (if h then 139 else 252) 8
    (stageR h ++ [(.rdi, .ptr 0 320), (.rsi, .ptr 0 280), (.rdx, if h then .ptr 0 416 else .var 57), (.rcx, .var 73), (.r8, if h then .ptr 0 6560 else .var 58), (.r9, .var 73)])
    (⟨0, 8, 8, .var 59⟩ :: ⟨0, 16, 8, .var 56⟩ :: spillW ++ loopW)

/-- A stage's sums. -/
def outW : List Write := (List.range 12).map fun i ↦ ⟨0, 320 + 8 * i, 8, .var (120 + i)⟩

/-- **Its return.** -/
def cR (h : Bool) : Cut2 := toRet 163 <| mk (if h then 140 else 253) 8 (stageR h) (outW ++ spillW ++ loopW)

/-- **A stage is done.** -/
def cA : Cut2 := mk 68 24 [(.rbx, .var 8), (.r12, .var 9), (.r13, .var 65), (.rdx, baseS)] (outW ++ spillW ++ loopW)

/-- A copy's registers: the bytes before the first line, the stage's bytes, those after, the elements up to the stage's end. -/
def copyR (h : Bool) : List (Reg64 × Sym) :=
  if h then [(.rbx, .var 74), (.r12, .var 76), (.r15, .var 79), (.rbp, .var 72)]
  else [(.rbx, .var 74), (.r12, .var 75), (.r14, .var 76), (.r13, .var 77), (.r15, .var 71), (.rbp, .var 72)]
/-- And without the register that the loop changes. -/
def copyR' (h : Bool) : List (Reg64 × Sym) :=
  if h then [(.rbx, .var 74), (.r12, .var 76), (.r15, .var 79)] else [(.rbx, .var 74), (.r12, .var 75), (.r14, .var 76), (.r13, .var 77), (.rbp, .var 72)]
def copyW (h : Bool) : List Write := (if h then [] else [⟨0, 120, 8, .var 78⟩, ⟨0, 128, 8, .var 79⟩]) ++ (outW ++ spillW ++ loopW)

/-- **The bytes before the first line are copied.** -/
def cH (h : Bool) : Cut2 := mk (if h then 210 else 163) 24 (copyR h ++ if h then [(.r14, .label "memcpy")] else []) (copyW h)

def callR (h : Bool) : List (Reg64 × Sym) := if h then [(.r8, .label "memcpy")] else []

/-- **The loop over the lines.** -/
def cI (h : Bool) : Cut2 :=
  mk (if h then 221 else 173) 24 (copyR' h ++ callR h ++ [(if h then .rbp else .r15, .var 102), (.rcx, .var 103), (.rdx, .var 104), (.rax, .var 105), (.rsi, .lit 0)]) (copyW h)

/-- **The lines are copied.** -/
def cJ (h : Bool) : Cut2 := toRet (if h then 64 else 194) <| mk (if h then 54 else 183) 24 (copyR' h ++ callR h ++ [(.rax, .var 105)]) (copyW h)

/-- **A copy is done.** -/
def cK (h : Bool) : Cut2 :=
  if h then mk 64 24 [] (outW ++ spillW ++ loopW)
  else toRet 210 <| mk 194 24 [(.r12, .var 75), (.r13, .var 77), (.rbp, .var 72), (.r14, .label "memcpy")] (⟨0, 120, 8, .var 78⟩ :: (outW ++ spillW ++ loopW))

/-- **All stages are done**: the sums go to region `5`. -/
def cF : Cut2 :=
  { mk 261 24 [] (sumW 248 80 ++ sumW 216 84 ++ sumW 184 88 ++ [⟨0, 104, 8, .var 5⟩]) with rs := rsB ++ [(5, 96)], born := [5], aliases := [(.var 5, 5, 0)] }

/-! ## The loops over the lines, each line by itself -/

/-- The register with the place of the first line. -/
def dstR (h : Bool) : Reg64 := if h then .rbp else .r15
def lineI (h : Bool) : Nat := if h then 221 else 173
def lineO (h : Bool) : Nat := if h then 231 else 183

/-- **At a line**: region `0` the line in the chunk, `1` in the frame. -/
def sLine (h : Bool) : SState :=
  initRo [1] [64, 64] [] [] [alignFact 0 32]
    [(.bin .add .W64 (.reg (dstR h)) (.reg .rsi), 0, 0), (.bin .add .W64 (.reg .rdx) (.reg .rsi), 0, 32), (.bin .add .W64 (.reg .rcx) (.reg .rsi), 1, 32),
      (.bin .add .W64 (.reg .rsi) (.reg (dstR h)), 0, 0)]

def cuts : List Nat := [54, 64, 68, 98, 139, 140, 163, 173, 183, 194, 210, 221, 231, 252, 253, 261, 279, 282, 285, 289]

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
