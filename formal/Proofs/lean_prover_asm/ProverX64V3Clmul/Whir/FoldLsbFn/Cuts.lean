module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
public import ProverX64V3Clmul.Whir.FoldLsbFn.Contract
import ProverAsm.Heavy

/-!
# `fold_lsb`: the cuts before its tasks (x86-64)

The function's own code from its entry to the pool's dispatch (`c59`) or to the call of the job's trampoline (`c173`).
The regions of each cut: `0` the frame, `1` `TOPOLOGY`, `2` `malloc`'s GOT slot, `3` the thread's `IN_TASK`. The ghosts from `18` on: `18`, `19`, `20` their addresses; `21` `malloc`'s result; `22`
the buffer's bytes; `23` the result's length; `24` the buffer; `25` the thread's block; `26` `IN_TASK`'s address; `27` the number of tasks.
-/

namespace ProverX64V3Clmul.Whir.FoldLsbFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Open.HeapWalk

@[expose] public section

def jt : List (Nat × Nat) := jumpTable Whir.WhirFoldLsb.code

/-- The frame: six pushes, `136` bytes, and the slot of a callee's return address. -/
abbrev F : Nat := 192

def ro0 : List (Nat × Nat) := [(18, 20), (19, 8)]
def labs0 : List (Label × Nat) := [(topologyLabel, 1), ("malloc@GOTPCREL", 2)]

/-- What the code reads in the read-only regions. -/
def roW : List Write := [⟨1, 16, 4, .lit 0⟩, ⟨2, 0, 8, .label "malloc"⟩]

/-- The caller's registers and the return address. -/
def saved : List Write :=
  [⟨0, 192, 8, .var 16⟩, ⟨0, 184, 8, .var 7⟩, ⟨0, 176, 8, .var 15⟩, ⟨0, 168, 8, .var 14⟩, ⟨0, 160, 8, .var 13⟩, ⟨0, 152, 8, .var 12⟩, ⟨0, 144, 8, .var 1⟩]

def L0 : Lay := { F, ro := ro0, labs := labs0, words := ⟨0, 192, 8, .var 16⟩ :: roW }
def L1 : Lay := { F, ro := ro0, labs := labs0, words := saved ++ roW }

/-- **The entry.** -/
def c0 : Cut2 := L0.cut 0 [] [] [(20, 1)] [(.rsp, .ptr 0 192), (.rbx, .var 1), (.rcx, .var 2), (.rdx, .var 3), (.rsi, .var 4), (.rdi, .var 5), (.rbp, .var 7), (.r12, .var 12),
  (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] [⟨3, 0, 1, .lit 0⟩] [] [] 19

/-- The result's length, the input's, the addresses of the input, the result and `r`. -/
def rA : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .var 23), (.r12, .var 3), (.r14, .var 5)]

/-- `malloc`'s return. -/
def c19 : Cut2 := L1.cut 19 [] [] [(20, 1)] (rA ++ [(.rax, .var 21), (.rbp, .var 22), (.r13, .var 4), (.r15, .var 2)]) [⟨3, 0, 1, .lit 0⟩] [] [] 327

/-- The buffer is there. -/
def c25 : Cut2 := L1.cut 25 [] [] [(20, 1)] (rA ++ [(.rbp, .var 24), (.r13, .var 4), (.r15, .var 2)]) [⟨3, 0, 1, .lit 0⟩] [] [] 42

/-- The job's environment: `x`, its length, `r`; the buffer, a chunk's width, its length; and the pointers to them. -/
def envW : List Write :=
  [⟨0, 96, 8, .var 4⟩, ⟨0, 104, 8, .var 3⟩, ⟨0, 112, 8, .var 2⟩, ⟨0, 72, 8, .ptr 0 96⟩, ⟨0, 120, 8, .var 24⟩, ⟨0, 128, 8, .lit 2048⟩, ⟨0, 136, 8, .var 23⟩, ⟨0, 80, 8, .ptr 0 72⟩,
    ⟨0, 88, 8, .ptr 0 120⟩, ⟨0, 56, 8, .ptr 0 80⟩]

/-- `IN_TASK`'s address, as the code computes it. -/
def itS : Sym := .bin .add .W64 (.var 25) (.label inTaskDtpoffLabel)

/-- `__tls_get_addr`'s return. -/
def c42 : Cut2 := L1.cut 42 [] [] [(20, 1)] (rA ++ [(.rax, .var 25), (.rbp, .var 24)]) (⟨3, 0, 1, .lit 0⟩ :: envW) [] [(itS, 3, 0)]

/-- Before the tasks. -/
def cT (i : Nat) (ret : Nat := 0) : Cut2 :=
  L1.cut i [] [] [(20, 1)] (rA ++ [(.rbp, .var 24), (.r15, .var 27)]) (⟨3, 0, 1, .lit 1⟩ :: ⟨0, 16, 8, .var 26⟩ :: envW) [] [] ret

def c59 : Cut2 := cT 59
def c173 : Cut2 := cT 173 180

/-- **The tasks' end.** Regions: `0` the frame, `1` `IN_TASK`, `2` the result. -/
def c180 : Cut2 where
  i := 180
  rs := [(17, 200), (20, 1), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 23), (.r14, .var 5), (.rbp, .var 24)]
  words := ⟨0, 16, 8, .var 20⟩ :: saved
  aliases := [(.var 20, 1, 0), (.var 5, 2, 0)]
  dirty := []
  labels := []

/-- Where the walks stop: the cuts, the failed allocation, the nested dispatch, `TOPOLOGY`'s setup, the tasks' end. -/
def cuts : List Nat := [25, 59, 173, 180, 223, 229]

end

end ProverX64V3Clmul.Whir.FoldLsbFn
