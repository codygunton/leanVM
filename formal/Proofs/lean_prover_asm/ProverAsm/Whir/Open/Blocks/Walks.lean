module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Bridge.ProverAsm.Statement.Runtime
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import Bridge.ProverAsm.Statement.Runtime

/-!
# The tags of the stack's equal blocks: the walks (x86-64)

From directive 2271, where the ring claim is finished, to 2532. The code checks the sizes, allocates a byte for each block of `2 ^ 10` words, writes the job's environment into the frame, asks for its
thread-local storage and sets `IN_TASK`. It dispatches the job (from 2356), or runs it itself (from 2466). Then it writes the empty terms.
-/

namespace ProverAsm.Whir.Open.Blocks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- A template of this stretch, at directive `i`: region 0 is the frame, `rs` the others. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ret : Nat := 0) (labels : List (Label × Nat) := []) (ro : List Nat := [])
    (al : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := (17, 18088) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  labels := labels
  ro := ro
  aliases := al
  ret := ret

/-- **The sizes.** Region 1 is the GOT slot of `malloc`, region 2 the stack's `Vec`. -/
def atA : Cut2 := tmpl 2271 [(.r13, .lit 1)]
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 8, 8, .var 20⟩, ⟨2, 16, 8, .var 21⟩, fw 16 (.ptr 2 0), fw 18064 (.var 22), fw 168 (.var 22), fw 216 (.lit 1), fw 72 (.var 23), fw 192 (.lit 6)]
  [(18, 8), (19, 24)] 2316 [(gotLabel "malloc", 1)] [1, 2]

/-- **`malloc` returned.** -/
def atB : Cut2 := tmpl 2316 [(.rax, .var 18), (.rbp, .var 19), (.rbx, .var 20), (.r14, .var 21)] [] [] 2340

/-- **A null answer.** -/
def atF : Cut2 := tmpl 2318 [(.rbp, .var 18)] [] [] 2321

/-- `IN_TASK`'s address, as the code computes it. -/
def itS : Sym := .bin .add .W64 (.var 18) (.label inTaskDtpoffLabel)

/-- **The thread's storage is at RAX.** Region 1 is `IN_TASK`, region 2 `TOPOLOGY`. -/
def atC : Cut2 := tmpl 2340 [(.rax, .var 18), (.rbp, .var 19), (.r14, .var 20)] [⟨1, 0, 1, .lit 0⟩, ⟨2, 0, 8, .var 23⟩, ⟨2, 8, 8, .var 24⟩, ⟨2, 16, 4, .lit 0⟩] [(21, 1), (22, 20)] 0 [(topologyLabel, 2)] [2]
  [(itS, 1, 0)]

/-- **The job by the code itself.** Region 1 is the first tag. -/
def atS : Cut2 := tmpl 2466 [(.rbp, .var 19)] [fw 264 (.ptr 0 392), fw 384 (.ptr 0 440), fw 432 (.ptr 1 0), fw 24 (.var 19)] [(18, 1)]

/-- **Block `i`** (ghost 20) is next, from the second on. Region 1 is the GOT slot of `bcmp`; the blocks are at ghost 21 and the one before is at ghost 22 from there. -/
def atL : Cut2 := tmpl 2478 [(.r12, .ptr 0 392), (.r14, .var 20), (.rbp, .var 22)]
  [⟨1, 0, 8, .label "bcmp"⟩, fw 384 (.ptr 0 440), fw 392 (.ptr 0 376), fw 368 (.var 21), fw 376 (.var 19), fw 432 (.var 23)] [(18, 8)] 2493 [(gotLabel "bcmp", 1)] [1]

/-- **The two blocks are compared.** Region 1 is the block's tag. -/
def atM : Cut2 := tmpl 2493 [(.rax, .var 18), (.r12, .ptr 0 392), (.rbx, .var 23), (.r14, .var 20), (.r15, .var 21), (.rbp, .var 22)] [fw 24 (.var 19)] [(24, 1)] 0 [] [] [(.bin .add .W64 (.var 23) (.var 20), 1, 0)]

/-- **The tags are written.** Region 1 is `IN_TASK`. -/
def atE : Cut2 := tmpl 2499 []
  [fw 56 (.ptr 1 0), fw 16 (.var 19), fw 72 (.var 20), fw 120 (.var 21), fw 96 (.var 22), fw 24 (.var 23), fw 32 (.var 24), fw 10280 (.lit 0), fw 10288 (.lit 8), fw 10296 (.lit 0), fw 640 (.lit 0),
    fw 648 (.lit 8), fw 656 (.lit 0)] [(18, 1)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) :=
  [(2279, 3909), (2284, 3913), (2289, 3922), (2293, 3927), (2305, 2322), (2312, 2327), (2317, 2329), (2321, 4490), (2326, 2509), (2341, 3941), (2347, 3948), (2351, 2466), (2355, 2466), (2468, 2499),
    (2474, 2499), (2482, 4439), (2498, 2478)]

def cuts : List Nat := [2318, 2322, 2327, 2356, 2466, 2478, 2499, 2532, 3909, 3913, 3922, 3927, 3941, 3948, 4439]

sym_walk wA := run code jt cuts atA.i atA.S
sym_walk wB := run code jt cuts atB.i atB.S
sym_walk wF := run code jt cuts atF.i atF.S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk wS := run code jt cuts atS.i atS.S
sym_walk wL := run code jt cuts atL.i atL.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wE := run code jt cuts atE.i atE.S

end

end ProverAsm.Whir.Open.Blocks
