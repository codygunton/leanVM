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
# The claims' ranges and the patterns' active blocks: the walks (x86-64)

Directives 2986 to 3172.

- `atS`: the loops' sizes. `atR`: the next claim. `atF`, `atF0`: the search for the first nonzero block, at a block and at the end. `atG`: the search for the last one starts; `atL`, `atL0`: at a block
  and at the end. `atP`: the range's ends, and the call of `grow_one` where the `Vec` is full. `atW`: the range is written.
- `atQ`: the patterns' loop starts. `atM`: a pattern's block is taken. `atN`: it is there or refused. `atH`: the next block of the pattern. `atC`, `atC0`: the search for a claim that is nonzero on the
  block, at a claim and at the end. `atB`: the block's byte. `atE`: the pattern gets the bytes; `atD`: back from `free`.
-/

namespace ProverAsm.Whir.Open.Active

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

/-- **Directive 2986**: the variables of the blocks, `gamma`'s buffer and length. -/
def atS : Cut2 := tmpl 2986 [(.rbp, .var 18), (.rdi, .var 19), (.rax, .var 20)] []

/-- **The next claim**: `gamma` at its blocks, 16 bytes on, in RDI, and at its end, 8 bytes before, in RBX; R8 the elements that are left. -/
def atR : Cut2 := tmpl 3033 [(.rdi, .var 18), (.rsi, .var 19), (.r8, .var 20), (.rbx, .var 21), (.rbp, .var 22)] []

/-- **The first nonzero block**: block RDX, its element in region 1. -/
def atF : Cut2 := tmpl 3039 [(.rdx, .var 19), (.rcx, .ptr 1 16), (.rsi, .var 20), (.rbx, .var 21), (.rbp, .var 22)] [] [(18, 24)]
/-- No block is left. -/
def atF0 : Cut2 := tmpl 3039 [(.rdx, .var 18), (.rcx, .var 19), (.rsi, .var 18), (.rbx, .var 21), (.rbp, .var 22)] []

/-- **The last nonzero block** is to find: the first is in RAX, and in RCX too. -/
def atG : Cut2 := tmpl 3057 [(.rax, .var 18), (.rcx, .var 19), (.rsi, .var 20), (.rbx, .var 21), (.rbp, .var 22)] []
/-- Blocks up to RCX are to look at; the one before RCX is in region 1. -/
def atL : Cut2 := tmpl 3065 [(.rax, .ptr 1 16), (.rcx, .var 19), (.rsi, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r12, .var 23)] [] [(18, 24)]
def atL0 : Cut2 := tmpl 3065 [(.rax, .var 18), (.rcx, .lit 0), (.rsi, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r12, .var 23)] []

/-- **The range's ends**, and the ranges so far, `Vec` 5272. -/
def atP : Cut2 := tmpl 3080 [(.r15, .var 18), (.rsi, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r12, .var 22)] [fw 5272 (.var 23), fw 5288 (.var 24)] [] 3091

/-- **The range is written**, in region 1. -/
def atW : Cut2 := { tmpl 3016 [(.r14, .var 18), (.r12, .var 19), (.r15, .var 20), (.rbx, .var 21), (.rbp, .var 22)]
  [fw 5280 (.var 23), fw 32 (.var 25), fw 128 (.var 26), fw 24 (.var 27), fw 56 (.var 28), fw 16 (.var 29)] [(24, 16)] with
  aliases := [(.bin .add .W64 (.var 23) (.bin .shl .W64 (.var 18) (.lit 4)), 1, 0)] }

/-- Back from `grow_one`. -/
def atX : Cut2 := tmpl 3091 [(.r14, .var 18), (.r12, .var 19), (.r15, .var 20), (.rbx, .var 21), (.rbp, .var 22)] []

/-- **The ranges are done**: the patterns, and `gamma`. -/
def atQ : Cut2 := tmpl 2997 [(.rbp, .var 18), (.r15, .var 19)] [fw 5312 (.var 20), fw 5304 (.var 21), fw 5256 (.var 22), fw 5264 (.var 23)] [] 3460

/-- **The next pattern**, at R12. -/
def atM : Cut2 := tmpl 3110 [(.r12, .var 19), (.rbp, .var 20), (.r14, .var 21), (.r15, .var 22)] [fw 24 (.var 23), ⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] 3114 [(gotLabel "malloc", 1)] [1]

/-- **Its bytes are in the new block**, or it is refused. -/
def atN : Cut2 := tmpl 3114 [(.rax, .var 18), (.r12, .var 19), (.rbp, .var 20), (.r14, .var 21), (.r15, .var 22)] [fw 24 (.var 23), fw 32 (.var 24)] [] 3460

/-- **The next block**, RDI, of the pattern in region 1. -/
def atH : Cut2 := tmpl 3134 [(.rax, .var 19), (.rbx, .var 20), (.r12, .ptr 1 0), (.r11, .ptr 1 120), (.rdi, .var 21), (.r10, .var 22), (.rbp, .var 23), (.r14, .var 24), (.r15, .var 25)]
  [⟨1, 32, 8, .var 26⟩, ⟨1, 40, 8, .var 27⟩] [(18, 120)]

/-- The start of the claim's blocks in `gamma`. -/
def elemIx : Sym := .bin .shl .W64 (.var 33) (.var 23)
/-- **The next claim of the pattern**, in region 1; region 2 is its element of `gamma` at the block. -/
def atC : Cut2 := { tmpl 3144 [(.rsi, .var 20), (.r9, .var 21), (.rcx, .var 22), (.rbp, .var 23), (.r14, .var 24), (.r8, .var 25), (.rbx, .var 26), (.rdi, .var 27), (.r12, .var 28), (.r11, .var 29), (.r10, .var 30), (.r15, .var 31)]
  [fw 24 (.var 32), ⟨1, 0, 8, .var 33⟩] [(18, 8), (19, 24)] 3475 with
  aliases := [(.bin .add .W64 (.var 22) (.var 21), 1, 0), (.bin .add .W64 (.var 25) (.bin .mul .W64 (.bin .add .W64 elemIx (.bin .mul .W64 elemIx (.lit 2))) (.lit 8)), 2, 0)] }
/-- No claim is left. -/
def atC0 : Cut2 := tmpl 3144 [(.rsi, .var 20), (.r9, .var 20), (.rcx, .var 22), (.rbp, .var 23), (.r14, .var 24), (.r8, .var 25), (.rbx, .var 26), (.rdi, .var 27), (.r12, .var 28), (.r11, .var 29), (.r10, .var 30), (.r15, .var 31)] []

/-- **The block's byte**, in region 1. -/
def atB : Cut2 := { tmpl 3128 [(.rax, .var 19), (.rbx, .var 20), (.rdi, .var 21), (.r12, .var 22), (.r11, .var 23), (.r10, .var 24), (.rbp, .var 25), (.r14, .var 26), (.r15, .var 27)] [fw 24 (.var 28)] [(18, 1)] with
  aliases := [(.bin .add .W64 (.var 20) (.var 21), 1, 0)] }

/-- **The pattern's bytes are done**: region 1 is the pattern, its old ones at 96; they are freed where there are any. -/
def atE : Cut2 := tmpl 3165 [(.rbx, .var 20), (.r12, .ptr 1 0), (.r11, .ptr 1 120), (.rbp, .var 21), (.r14, .var 22), (.r15, .var 23)]
  [fw 24 (.var 24), fw 56 (.var 25), ⟨1, 96, 8, .var 26⟩, ⟨1, 104, 8, .var 27⟩, ⟨2, 0, 8, .label "free"⟩] [(18, 120), (19, 8)] 3170 [(gotLabel "free", 2)] [2]
/-- Back from `free`. -/
def atD : Cut2 := tmpl 3170 [(.rbx, .var 20), (.r12, .ptr 1 0), (.rbp, .var 21), (.r14, .var 22), (.r15, .var 23)] [fw 24 (.var 24), fw 56 (.var 25)] [(18, 120)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(2996, 3007), (3000, 3172), (3002, 3092), (3006, 3456), (3014, 3033), (3032, 2997), (3042, 3055), (3044, 3051), (3046, 3051), (3050, 3039), (3053, 3057), (3068, 3078), (3070, 3080), (3072, 3080), (3075, 3065), (3076, 3080), (3087, 3016), (3091, 3016), (3100, 3110), (3109, 3172), (3115, 4458), (3121, 3134), (3125, 4389), (3133, 3165), (3138, 3123), (3146, 3126), (3150, 3468), (3152, 3430), (3156, 3128), (3159, 3128), (3162, 3144), (3163, 3128), (3167, 3102), (3171, 3102), (3434, 3471), (3453, 3476), (3460, 4490), (3467, 4490), (4460, 3456)]

def cuts : List Nat := [2997, 3016, 3033, 3039, 3057, 3065, 3080, 3110, 3128, 3134, 3144, 3165, 3172]

sym_walk wS := run code jt cuts atS.i atS.S
sym_walk wR := run code jt cuts atR.i atR.S
sym_walk wF := run code jt cuts atF.i atF.S
sym_walk wF0 := run code jt cuts atF0.i atF0.S
sym_walk wG := run code jt cuts atG.i atG.S
sym_walk wL := run code jt cuts atL.i atL.S
sym_walk wL0 := run code jt cuts atL0.i atL0.S
sym_walk wP := run code jt cuts atP.i atP.S
sym_walk wW := run code jt cuts atW.i atW.S
sym_walk wX := run code jt cuts atX.i atX.S
sym_walk wQ := run code jt cuts atQ.i atQ.S
sym_walk wM := run code jt cuts atM.i atM.S
sym_walk wN := run code jt cuts atN.i atN.S
sym_walk wH := run code jt cuts atH.i atH.S
sym_walk wC := run code jt cuts atC.i atC.S
sym_walk wC0 := run code jt cuts atC0.i atC0.S
sym_walk wB := run code jt cuts atB.i atB.S
sym_walk wE := run code jt cuts atE.i atE.S
sym_walk wD := run code jt cuts atD.i atD.S

end

end ProverAsm.Whir.Open.Active
