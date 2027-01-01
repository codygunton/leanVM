module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The opening's return: the walks (x86-64)

From the return of the recursive prover (directive 3575) to the opening's. The code keeps the result, frees the point of the one deferred claim (the loop 3584 to 3593), the block of the deferred claims
and the powers of the batching challenge, and restores the caller's registers. Each `free` is through its GOT slot, in the loop by R15.
-/

namespace ProverAsm.Whir.Open.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- A template of this stretch, at directive `i`: region 1 is the GOT slot of `free`, at ghost 18, and RBX the result, at ghost 19. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, 18088) :: (18, 8) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := ⟨1, 0, 8, .label "free"⟩ :: words
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- **The recursive prover returned**: its result in RAX; words 208 and 104 differ where there is a claim to drop, and word 40 is the claims' block. -/
def atB : Cut2 := tmpl 3575 [(.rax, .var 19)] [fw 208 (.var 20), fw 104 (.var 21), fw 40 (.var 22)]

/-- **The drop of a claim**, in region 2: the capacity of its point and the point's address. -/
def atD : Cut2 := tmpl 3588 [(.rbx, .var 19), (.r14, .ptr 2 8), (.r15, .label "free")] [⟨2, 0, 8, .var 21⟩, ⟨2, 8, 8, .var 22⟩] [(20, 16)] 3593

/-- **A claim is dropped**; word 216 counts the claims left. -/
def atN : Cut2 := tmpl 3584 [(.rbx, .var 19), (.r14, .var 20), (.r15, .label "free")] [fw 216 (.lit 1)]

/-- The same, back from `free`. -/
def atM : Cut2 := tmpl 3593 [(.rbx, .var 19), (.r14, .var 20), (.r15, .label "free")] []

/-- **The claims are dropped**; then their block, its capacity at 136. -/
def atC : Cut2 := tmpl 3594 [(.rbx, .var 19)] [fw 136 (.var 20), fw 40 (.var 21)] [] 3599

/-- **Then the powers' block**, its capacity at 344. -/
def atP : Cut2 := tmpl 3599 [(.rbx, .var 19)] [fw 344 (.var 20), fw 352 (.var 21)] [] 3604

/-- **The return**: the registers to restore, ghosts 20 to 25, and the return address, 26. -/
def atR : Cut2 := tmpl 3604 [(.rbx, .var 19)] [fw 18008 (.var 20), fw 18016 (.var 21), fw 18024 (.var 22), fw 18032 (.var 23), fw 18040 (.var 24), fw 18048 (.var 25), fw 18056 (.var 26)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(3578, 3594), (3582, 3588), (3587, 3594), (3590, 3584), (3593, 3584), (3596, 3599), (3601, 3604)]

def cuts : List Nat := [3584, 3588, 3594, 3599, 3604]

sym_walk wB := run code jt cuts atB.i atB.S
sym_walk wD := run code jt cuts atD.i atD.S
sym_walk wN := run code jt cuts atN.i atN.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk wP := run code jt cuts atP.i atP.S
sym_walk wR := run code jt cuts atR.i atR.S

end

end ProverAsm.Whir.Open.Tail
