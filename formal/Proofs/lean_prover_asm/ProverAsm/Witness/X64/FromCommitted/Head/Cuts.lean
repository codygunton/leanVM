module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Cuts
public import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `from_committed` up to the tasks: the cuts

The first part of `Witness::from_committed`, from its entry to the branch between the pool's dispatch (directive
`213`) and the call of the trampoline by the caller itself (`323`): the `assert!`s; `malloc` of the extent and of the
slots' `Vec`, whose buffer a vector loop of 16 slots an iteration and a scalar loop fill; the job's environment on the
frame; `IN_TASK` tested and set.

The regions, by the ghosts that name their bases: `0`, the frame (ghost `17`, as in the tail's cuts); `1`, `malloc`'s
GOT slot (`18`); `2` to `7`, the code's constants `.LCPI205_0` to `_5` (`19` to `24`); `8`, `TOPOLOGY` (`25`); `9`,
`POOL` (`26`); `10`, `IN_TASK` (`47`); in the loops `11`, the slots that an iteration writes (`48`).

The other ghosts: the entry's registers (`2` `instances`, `3` the depth, `4` `n_log`, `5` the result, `8` and `9` the
committed column); `30` `written`; `31` the extent's words; `33` its buffer; `34` the slots' buffer; `36` the shape's
instances; `37` and `38` `instances mod 512 ≠ 0` and `instances / 512`; `39` a slot's length;
`40` `written` in RAX; `41` the thread's block,
`42` `IN_TASK`'s address.
In the loops `49` is RDX, `50` to `53` the lanes' indices, `54` and `55` the counts, `56` the next slot's address in
the extent, `57` the slots left, `58` the slots less one.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Witness.X64.FromCommitted.Tail (jt savedWords frameAlign fw)

@[expose] public section

/-- The label regions. -/
def labR : List (Label × Nat) :=
  [("malloc@GOTPCREL", 8), (".LCPI205_0", 32), (".LCPI205_1", 8), (".LCPI205_2", 8), (".LCPI205_3", 8),
    (".LCPI205_4", 8), (".LCPI205_5", 8), (ProverAsm.Runtime.topologyLabel, 20), (ProverAsm.Runtime.poolLabel, 12)]

/-- The regions of every cut. -/
def rs : List (Nat × Nat) :=
  [(17, 232), (18, 8), (19, 32), (20, 8), (21, 8), (22, 8), (23, 8), (24, 8), (25, 20), (26, 12), (47, 1)]

/-- The label regions' indices. -/
def labs : List (Label × Nat) := labR.mapIdx fun j q ↦ (q.1, 1 + j)

/-- What the code reads there: the GOT slot, the constants, `TOPOLOGY`'s `Once` word. -/
def roWs : List Write :=
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .lit 2⟩, ⟨2, 24, 8, .lit 3⟩,
    ⟨3, 0, 8, .lit 102400⟩, ⟨4, 0, 8, .lit 409600⟩, ⟨5, 0, 8, .lit 819200⟩, ⟨6, 0, 8, .lit 1228800⟩,
    ⟨7, 0, 8, .lit 16⟩, ⟨8, 16, 4, .lit 0⟩]

/-- The sign bit, in R12. -/
def top : Sym := .lit 9223372036854775808

/-- The lane indices' `32` bytes, which the code loads with an aligned move, are aligned. -/
def poolAlign : Sym × Nat := alignFactAt 2 0 32

/-- The common fields of the cuts after the entry. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) (it : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := savedWords ++ (⟨10, 0, 1, .lit it⟩ :: roWs) ++ words
  dirty := [(0, 0, 224)]
  labels := labs
  bounds := [frameAlign, poolAlign]
  ro := [1, 2, 3, 4, 5, 6, 7, 8, 9]
  ret := ret

/-- **The entry**: the caller's registers and the return address. -/
def h0 : Cut2 :=
  { base 0 [] [] with
    regs := [(.rsp, .ptr 0 224), (.rbx, .var 1), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5),
      (.rbp, .var 7), (.r8, .var 8), (.r9, .var 9), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
    words := ⟨0, 224, 8, .var 16⟩ :: ⟨10, 0, 1, .lit 0⟩ :: roWs
    dirty := [] }

/-- The arguments' words, which stay to the end: the shape, the result, the shape's instances. -/
def wA : List Write := [fw 64 (.var 4), fw 72 (.var 3), fw 152 (.var 5), fw 160 (.var 36)]

/-- The entry's `assert!`s passed (`.LBB205_3`). -/
def h22 : Cut2 :=
  base 22 [(.rbp, .var 2), (.rdi, .var 5), (.r8, .var 8), (.r9, .var 9)]
    [fw 64 (.var 4), fw 72 (.var 3), fw 160 (.var 36)]

/-- `written` in R15. -/
def h29 : Cut2 :=
  base 29 [(.rbp, .var 2), (.rdi, .var 5), (.r8, .var 8), (.r9, .var 9), (.r15, .var 30), (.rbx, .var 37), (.r13, .var 38)]
    [fw 64 (.var 4), fw 72 (.var 3), fw 160 (.var 36)] 58

/-- The extent's words. -/
def wE : List Write := wA ++ [fw 8 (.var 31), fw 32 (.var 33)]

/-- After the `malloc` of the extent: RAX the buffer. -/
def h58 : Cut2 :=
  base 58 [(.rax, .var 33), (.rbp, .var 8), (.r12, .var 30), (.r15, .var 9), (.rbx, .var 37), (.r13, .var 38)]
    (wA ++ [fw 0 (.lit 8), fw 8 (.var 31), fw 16 (.var 2)])

/-- The extent's buffer in place, or none (`.LBB205_8`). -/
def h66 : Cut2 :=
  base 66 [(.rbp, .var 2), (.r8, .var 8), (.r9, .var 9), (.r12, top), (.r15, .var 30), (.rbx, .var 37),
      (.r13, .var 38)] (wE ++ [fw 0 (.lit 8)]) 76

/-- After the `malloc` of the slots' buffer: RAX the buffer. -/
def h76 : Cut2 :=
  base 76 [(.rax, .var 34), (.rbp, .var 2), (.r14, .var 30), (.r15, .var 9), (.rbx, .var 37), (.r13, .var 38)]
    (wE ++ [fw 16 (.var 8)])

/-- **Before the vector loop** (`.LBB205_15`): RCX the slots less one. -/
def h98 : Cut2 :=
  base 98 [(.rax, .var 39), (.rbp, .var 2), (.r8, .var 8), (.r9, .var 9), (.rdi, .var 30), (.rcx, .var 58),
      (.rbx, .var 37), (.r13, .var 38)] (wE ++ [fw 0 (.var 34)])

/-- The registers of both loops. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rax, .var 39), (.rbp, .var 2), (.r8, .var 8), (.r9, .var 9), (.r12, top), (.rbx, .var 37), (.r13, .var 38)]

/-- **The vector loop's head**: RCX the slots it fills, RSI those left. -/
def h121 : Cut2 :=
  { base 121 (loopRegs ++ [(.rdi, .var 30), (.rcx, .var 55), (.rsi, .var 54), (.rdx, .var 49)])
      (wE ++ [fw 0 (.var 34)]) with
    rs := rs ++ [(48, 256)]
    born := [11]
    aliases := [(.var 49, 11, 192)]
    vregs := [(.mm0, [.var 39]), (.mm1, [.var 50, .var 51, .var 52, .var 53]),
      (.mm2, [.lit 102400, .lit 102400, .lit 102400, .lit 102400]),
      (.mm3, [.lit 409600, .lit 409600, .lit 409600, .lit 409600]),
      (.mm4, [.lit 819200, .lit 819200, .lit 819200, .lit 819200]),
      (.mm5, [.lit 1228800, .lit 1228800, .lit 1228800, .lit 1228800]),
      (.mm6, [.var 33, .var 33, .var 33, .var 33]), (.mm7, [.var 39, .var 39, .var 39, .var 39]),
      (.mm8, [.lit 16, .lit 16, .lit 16, .lit 16])] }

/-- **The scalar loop's head**: R13 the slots left. -/
def h171 : Cut2 :=
  { base 171 [(.rax, .var 39), (.rbp, .var 2), (.r8, .var 8), (.r9, .var 9), (.r12, top), (.r15, .var 30),
      (.r13, .var 57), (.rsi, .var 56), (.rdx, .var 49)] (wE ++ [fw 0 (.var 34)]) with
    rs := rs ++ [(48, 16)]
    born := [11]
    aliases := [(.var 49, 11, 8)] }

/-- **The slots are filled** (`.LBB205_23`). -/
def h181 : Cut2 :=
  base 181 [(.rax, .var 40), (.rbp, .var 2), (.r8, .var 8), (.r9, .var 9), (.r12, top), (.r15, .var 30)]
    (wE ++ [fw 0 (.var 34)]) 198

/-- The job's environment: the closure's three pointers and the committed column, the slots' `Vec`. -/
def wJ : List Write :=
  [fw 80 (.var 8), fw 88 (.var 9), fw 96 (.ptr 0 168), fw 104 (.ptr 0 80), fw 112 (.ptr 0 136),
    fw 120 (.ptr 0 88), fw 128 (.var 40), fw 136 (.var 34), fw 144 (.var 40)]

/-- `IN_TASK`'s address, as the code computes it. -/
def itS : Sym := .bin .add .W64 (.var 41) (.label ProverAsm.Runtime.inTaskDtpoffLabel)

/-- After `__tls_get_addr`: RAX the thread's block; `IN_TASK` clear. -/
def h198 : Cut2 :=
  { base 198 [(.rax, .var 41), (.rbp, .var 2), (.r12, top), (.r15, .var 30)]
      (wE ++ wJ) with
    aliases := [(itS, 10, 0)] }

/-- The registers and the words at the branch's two ends. -/
def ends (i ret : Nat) : Cut2 :=
  { base i [(.rbp, .var 2), (.r12, top), (.r15, .var 30)] (wE ++ wJ ++ [fw 0 (.var 42)]) ret 1 with
    dirty := [(0, 0, 224), (10, 0, 1)] }

/-- **Before the pool's dispatch.** -/
def h213 : Cut2 := ends 213 0

/-- **Before the caller runs the tasks itself** (`.LBB205_28`). -/
def h323 : Cut2 := ends 323 331

/-- The cuts the walks stop at: those above, the failed allocations (`604`, `608`), the panics (the entry's
`assert!` `466` after `462`, the extent's size `471` and `44`, the slots' count `455`, the nested dispatch `476`),
`TOPOLOGY`'s setup (`483`), the tasks' end (`331`). -/
def cuts : List Nat := [22, 29, 66, 98, 121, 171, 181, 213, 323, 331, 604, 608, 466, 471, 44, 455, 476, 483]

end

end ProverAsm.Witness.X64.FromCommitted.Head
