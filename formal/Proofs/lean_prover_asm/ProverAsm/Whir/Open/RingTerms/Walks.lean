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
# The ring's terms: the walks (x86-64)

Directives 3172 to 3438, for the one ring claim.

- `rA`: the sizes, and the call of `malloc` for the factors of the ring's offset and point. `rB`: the block is there or refused.
- `rE`: a factor that is a coordinate of the point. `rX`: one that is a bit of the offset.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option Elab.async false

@[expose] public section

/-- A template of this stretch, at directive `i`. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (ret : Nat := 0) (labels : List (Label × Nat) := []) (ro : List Nat := []) : Cut2 where
  i := i
  rs := (17, 18088) :: rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  labels := labels
  ro := ro
  ret := ret

/-- **3172**: region 1 is the ring claim, its point's `Vec` first; region 2 is the GOT slot of `malloc`. -/
def rA : Cut2 := tmpl 3172 [(.r15, .var 20)]
  [fw 208 (.var 21), fw 104 (.var 22), fw 72 (.var 23), fw 120 (.var 24), fw 96 (.lit 10), fw 64 (.var 25), fw 272 (.var 26), fw 40 (.ptr 1 0), fw 184 (.lit 4632), ⟨1, 8, 8, .var 27⟩, ⟨1, 16, 8, .var 28⟩, ⟨2, 0, 8, .label "malloc"⟩]
  [(18, 24), (19, 8)] 3228 [(gotLabel "malloc", 2)] [1, 2]

/-- **3228**: the block for the factors is there or refused. -/
def rB : Cut2 := tmpl 3228 [(.rax, .var 18), (.r14, .ptr 0 654), (.r12, .var 19), (.rbp, .var 20), (.rbx, .lit 320)] [fw 72 (.var 21), fw 128 (.var 22), fw 24 (.var 23)] [] 3460

/-- **3270**: factor 20 is a coordinate of the point, in region 2; region 1 is its place. -/
def rE : Cut2 := tmpl 3270 [(.rax, .ptr 1 2), (.rdx, .var 20), (.r12, .var 21), (.rbp, .var 22), (.r14, .ptr 0 654), (.rcx, .ptr 2 0), (.rbx, .lit 320)]
  [fw 72 (.var 23), ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩, ⟨2, 16, 8, .var 26⟩] [(18, 32), (19, 24)] 0 [] [2]
/-- **3270**: factor 20 is a bit of the offset. -/
def rX : Cut2 := tmpl 3270 [(.rax, .ptr 1 2), (.rdx, .var 20), (.r12, .var 21), (.rbp, .var 22), (.r14, .ptr 0 654), (.rcx, .var 19), (.rbx, .lit 320)] [fw 72 (.var 23), fw 272 (.var 24)] [(18, 32)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(3175, 3435), (3189, 3454), (3193, 4240), (3199, 4250), (3225, 3237), (3232, 3487), (3235, 3245), (3236, 3278), (3244, 3278), (3250, 3270), (3269, 3278), (3272, 3252), (3277, 3258), (3307, 3461), (3312, 3320), (3316, 4492), (3319, 3323),
  (3325, 3335), (3357, 3361), (3377, 3381), (3398, 3218), (3399, 3438), (3460, 4490), (3467, 4490), (3489, 3456), (4496, 3463)]

def cuts : List Nat := [3270, 3278, 3438, 3454]

sym_walk yA := run code jt cuts rA.i rA.S
sym_walk yB := run code jt cuts rB.i rB.S
sym_walk yE := run code jt cuts rE.i rE.S
sym_walk yX := run code jt cuts rX.i rX.S

end

end ProverAsm.Whir.Open.RingTerms
