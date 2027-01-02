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
- `rC`: the call of `extend_table` for the low factors. `rD`: that of `BitFold::new` with their table. `rF`: that of `extend_table` for the blocks' factors.
- `rG`: the point's copy gets a block; an empty point gets none. `rH`: the block is there or refused, and `memcpy`. `rI`: back from it.
- `rJ`: the ring is put together in the frame; `grow_one` where the rings' `Vec` is full. `rK`: it goes to its place, and the low factors' table is freed.
- `rL`: the call of `extend_table` for the lanes' factors. `rM`: the factors are freed. `rN`: there is no other ring claim.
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

/-- **3278**: the factors are in the block 18. -/
def rC : Cut2 := tmpl 3278 [] [fw 32 (.var 18), fw 96 (.lit 10)] [] 3287

/-- **3287**: their table is at 19, its `Vec` at 640. -/
def rD : Cut2 := tmpl 3287 [] [fw 640 (.var 18), fw 648 (.var 19), fw 656 (.var 20)] [] 3294

/-- **3294**: the `BitFold` is at 10280. -/
def rF : Cut2 := tmpl 3294 [(.rbx, .lit 320)] [fw 32 (.var 18), fw 64 (.var 19)] [] 3302

/-- **3302**: the table of the blocks' factors is at 19, its `Vec` at 640; the point has 21 elements. Region 1 is the GOT slot of `malloc`. -/
def rG : Cut2 := tmpl 3302 [(.rbp, .var 21)] [fw 640 (.var 19), fw 648 (.var 20), fw 656 (.var 22), fw 168 (.lit 384307168202282325), ⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] 3315 [(gotLabel "malloc", 1)] [1]

/-- **3315**: the block for the point's copy is there or refused. Region 1 is the GOT slot of `memcpy`. -/
def rH : Cut2 := tmpl 3315 [(.rax, .var 19), (.rbx, .var 20), (.r12, .var 21), (.rbp, .var 22), (.r15, .var 23)] [fw 128 (.var 24), ⟨1, 0, 8, .label "memcpy"⟩] [(18, 8)] 3332 [(gotLabel "memcpy", 1)] [1]

/-- **3332**: back from `memcpy`. -/
def rI : Cut2 := tmpl 3332 [(.rbx, .var 18), (.r12, .var 19), (.rbp, .var 20), (.r15, .var 21)] [fw 128 (.var 22)]

/-- **3335**: the ring's parts: the `BitFold` at 10280, the blocks' table (18, 23, 19), the point's copy (20, 21, 22). -/
def rJ : Cut2 := tmpl 3335 [(.rbx, .var 18), (.r12, .var 19), (.rdx, .var 20), (.rdi, .var 21), (.rbp, .var 22)]
  [fw 80 (.lit 0), fw 18064 (.var 24), fw 88 (.var 23), fw 144 (.var 25), fw 5336 (.var 26), fw 5320 (.var 27), fw 10280 (.var 28), fw 10288 (.var 29), fw 10296 (.var 30), fw 10304 (.var 31), fw 10312 (.var 32), fw 10320 (.var 33), fw 10328 (.var 34)] [] 3361

/-- **3361**: the ring goes to region 1. Region 2 is the GOT slot of `free`. -/
def rK : Cut2 := { tmpl 3361 [(.rbx, .var 20)]
  [fw 5328 (.var 21), fw 640 (.var 22), fw 648 (.var 23), fw 656 (.var 24), fw 664 (.var 25), fw 672 (.var 26), fw 680 (.var 27), fw 688 (.var 28), fw 696 (.var 29), fw 704 (.var 30), fw 712 (.var 31), fw 720 (.var 32), fw 728 (.var 33), fw 736 (.var 34), fw 744 (.var 35), fw 752 (.var 36),
    fw 56 (.var 37), fw 16 (.var 38), fw 72 (.var 39), fw 152 (.var 40), ⟨2, 0, 8, .label "free"⟩] [(18, 120), (19, 8)] 3381 [(gotLabel "free", 2)] [2] with
  aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 120)), 1, 0)] }

/-- **3381**: the lanes' factors are in the block 20, from 21 on. -/
def rL : Cut2 := tmpl 3381 [(.rbx, .var 18), (.r15, .var 19), (.rbp, .var 22)] [fw 120 (.var 21), fw 32 (.var 20), fw 408 (.var 23)] [] 3390

/-- **3390**: the block of the factors, 18, is freed. Region 1 is the GOT slot of `free`. -/
def rM : Cut2 := tmpl 3390 [(.rbx, .var 19), (.r15, .var 20), (.rbp, .var 21)] [fw 160 (.var 22), fw 80 (.var 23), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] 3395 [(gotLabel "free", 1)] [1]

/-- **3395**: the ring claims are done. -/
def rN : Cut2 := tmpl 3395 [(.r12, .var 18), (.r15, .var 19), (.rbp, .var 20)] [fw 184 (.var 21), fw 56 (.var 22)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) := [(3175, 3435), (3189, 3454), (3193, 4240), (3199, 4250), (3225, 3237), (3232, 3487), (3235, 3245), (3236, 3278), (3244, 3278), (3250, 3270), (3269, 3278), (3272, 3252), (3277, 3258), (3307, 3461), (3312, 3320), (3316, 4492), (3319, 3323),
  (3325, 3335), (3357, 3361), (3377, 3381), (3398, 3218), (3399, 3438), (3460, 4490), (3467, 4490), (3489, 3456), (4496, 3463)]

def cuts : List Nat := [3270, 3278, 3335, 3361, 3381, 3438, 3454, 3461, 3463]

sym_walk yA := run code jt cuts rA.i rA.S
sym_walk yB := run code jt cuts rB.i rB.S
sym_walk yE := run code jt cuts rE.i rE.S
sym_walk yX := run code jt cuts rX.i rX.S
sym_walk yC := run code jt cuts rC.i rC.S
sym_walk yD := run code jt cuts rD.i rD.S
sym_walk yF := run code jt cuts rF.i rF.S
sym_walk yG := run code jt cuts rG.i rG.S
sym_walk yH := run code jt cuts rH.i rH.S
sym_walk yI := run code jt cuts rI.i rI.S
sym_walk yJ := run code jt cuts rJ.i rJ.S
sym_walk yK := run code jt cuts rK.i rK.S
sym_walk yL := run code jt cuts rL.i rL.S
sym_walk yM := run code jt cuts rM.i rM.S
sym_walk yN := run code jt (3218 :: cuts) rN.i rN.S

end

end ProverAsm.Whir.Open.RingTerms
