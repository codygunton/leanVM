module

public import ProverX64V3Clmul.Whir.Slots.Kit

/-!
# `equal_blocks`' job: the trampoline's cuts

`cH` a task's start; `cR` back from the call of `bcmp`, which a task other than the first makes; `cX` the epilogue. Region `0` is the frame, `64` bytes with the
return address of the call; `1` to `4` the chain; `5` `bcmp`'s GOT slot; `6` the task's byte.

Ghosts: `20` to `23` the bases of `2` to `5`; `24` and `25` the output and the first block, `26` the blocks' number; `30` the place of the task's byte, `40` the
task, `41` its offset among the blocks' bytes; `50` the result of the call.
-/

namespace ProverX64V3Clmul.Whir.EqualBlocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def rs0 : List (Nat × Nat) := [(17, 72), (5, 8), (20, 16), (21, 8), (22, 16), (23, 8)]
def rs1 : List (Nat × Nat) := rs0 ++ [(30, 1)]
def ro : List Nat := [1, 2, 3, 4, 5]

/-- The words that a claim reads. -/
def chainW : List Write :=
  [⟨1, 0, 8, .ptr 2 0⟩, ⟨2, 0, 8, .ptr 3 0⟩, ⟨2, 8, 8, .ptr 4 0⟩, ⟨3, 0, 8, .var 24⟩, ⟨4, 0, 8, .var 25⟩, ⟨4, 8, 8, .var 26⟩, ⟨5, 0, 8, .label "bcmp"⟩]

/-- The caller's registers and the return address, in the frame. -/
def savedW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

def labs : List (Label × Nat) := [(gotLabel "bcmp", 5)]
def dirtyF : List (Nat × Nat × Nat) := [(0, 0, 64)]

/-- **The entry.** -/
def cE : Cut2 := { Cut2.entry 64 rs0.tail [] chainW 0 ro with labels := labs }

def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 40), (.r12, .var 41), (.r13, .label "bcmp"), (.r14, .var 3), (.r15, .ptr 2 0)]

/-- **A task's start.** -/
def cH : Cut2 :=
  { i := 26, rs := rs1, ro := ro, labels := labs, dirty := dirtyF, born := [6], ret := 41
    aliases := [(.bin .add .W64 (.var 24) (.var 40), 6, 0)], regs := loopR, words := savedW ++ chainW }

/-- **Back from `bcmp`.** -/
def cR : Cut2 :=
  { i := 41, rs := rs1, ro := ro, labels := labs, dirty := dirtyF, born := [6]
    aliases := [(.bin .add .W64 (.var 24) (.var 40), 6, 0)], regs := (.rax, .var 50) :: (.rbp, .var 24) :: loopR, words := savedW ++ chainW }

/-- **The epilogue.** -/
def cX : Cut2 := { i := 44, rs := rs0, ro := ro, labels := labs, dirty := dirtyF, regs := [(.rsp, .ptr 0 8)], words := savedW }

/-- The cuts, and the code of the bounds check that no claim reaches. -/
def cuts : List Nat := [26, 41, 44, 53]

end

end ProverX64V3Clmul.Whir.EqualBlocks
