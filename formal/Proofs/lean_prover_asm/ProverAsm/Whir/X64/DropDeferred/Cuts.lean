module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchDeferredRingSwitchOutputMap

/-!
# The drop of the deferred ring-switch outputs, x86v3clmul: the cuts

The function (`ProverAsm.Whir.X64.DropDeferred`), by its cuts (`Elf.X64.Sym.Cfg.Cut2`). Its frame is
the 56 bytes from 48 below the entry's RSP (region 0): the call of `free`'s return slot at `0`, the
pushed RAX at `8`, the four pushed registers from `16`, the return address at `48`. The iterator at
RDI (region 1), `free`'s GOT slot (region 2).

- `head` (`.LBB652_2`): the output's `point` (region 3, base ghost 29) at R14 - 8 (R14 ghost 30),
  R15 the outputs left (ghost 31);
- `post` (after `free`): R14 and R15 as at `head`.

The walks end at the return or at the tail call of `free` (the iterator's buffer).
-/

namespace ProverAsm.Whir.X64.DropDeferred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP: the call's return slot, the pushed RAX, four pushes. -/
abbrev frameSize : Nat := 48

/-- The frame's words: the return address, the four pushed registers. -/
def frameWords : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r15.idx⟩, ⟨0, 32, 8, .var Reg64.r14.idx⟩,
    ⟨0, 24, 8, .var Reg64.r12.idx⟩, ⟨0, 16, 8, .var Reg64.rbx.idx⟩]

/-- `free`'s GOT slot (region 2) holds its label. -/
def gotWord : Write := ⟨2, 0, 8, .label "free"⟩

/-- The entry: the frame, the iterator at RDI, `free`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot frameSize [(Reg64.rdi.idx, 32)] ["free"]

/-- The regions every cut has: the frame, the iterator, the GOT slot. -/
def baseRs : List (Nat × Nat) := [(17, 56), (5, 32), (18, 8)]

/-- The loop's registers: R12 `free`, R14 the output's `point` buffer word, R15 the outputs left,
RBP and R13 the caller's. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, .label "free"), (.r14, .var 30), (.r15, .var 31),
    (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)]

/-- `.LBB652_2`: the output's `point` (region 3) at R14 - 8. -/
def head : Cut2 where
  i := 22
  rs := baseRs ++ [(29, 16)]
  regs := loopRegs
  words := frameWords ++ [gotWord]
  aliases := [(.bin .add .W64 (.var 30) (.lit 18446744073709551608), 3, 0), (.var 30, 3, 8)]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := [1, 2, 3]
  ret := 27

/-- After `free`. -/
def post : Cut2 where
  i := 27
  rs := baseRs
  regs := loopRegs
  words := frameWords ++ [gotWord]
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := [1, 2]

/-- The cuts of the walks. -/
def cuts : List Nat := [22, 27]

/-- `entry` to `head`: the first output. -/
def σEntry : List (Nat × Sym) :=
  [(29, .load 1 8 8), (30, .bin .add .W64 (.lit 8) (.load 1 8 8)),
    (31, .bin .shr .W64 (.bin .mulhi .W64 (.lit 8114031757507981467)
      (.bin .sub .W64 (.load 1 24 8) (.load 1 8 8))) (.lit 11))]

/-- `head` or `post` to `head`: the next output. -/
def σNext : List (Nat × Sym) :=
  [(29, .bin .add .W64 (.var 30) (.lit 4648)), (30, .bin .add .W64 (.lit 4656) (.var 30)),
    (31, .bin .sub .W64 (.var 31) (.lit 1))]

end

end ProverAsm.Whir.X64.DropDeferred
