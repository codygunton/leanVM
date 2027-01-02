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
# The claims' loop: the walks (x86-64)

From directive 2532, where the terms have no claim yet, to 2986. For each claim the code writes its factors into a block, appends their products on the blocks' and the lane's bits to `gamma` and to the lanes'
factors, multiplies the latter by the claim's power, and looks for a pattern with the same low factors. The claim joins it, or a new pattern is made: the table of the low factors, its two packed forms,
the factors and the claim, each in a block of its own.
-/

namespace ProverAsm.Whir.Open.Claims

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

/-- **2532**: no claim is in yet. -/
def tH : Cut2 := tmpl 2532 [(.rcx, .lit 9223372036854775808), (.rdx, .var 18), (.rsi, .lit 10), (.rbx, .var 19), (.r15, .var 20)]
  [fw 18064 (.var 21), fw 128 (.var 22)] [] 0 [] [] []

/-- **2584**: claim 20 is next, in region 1. Region 2 is the GOT slot of `malloc`. -/
def tT : Cut2 := tmpl 2584 [(.r12, .var 20), (.r14, .ptr 1 0), (.r15, .var 21)]
  [⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 23⟩, ⟨1, 24, 8, .var 24⟩, ⟨2, 0, 8, .label "malloc"⟩, fw 24 (.var 25)] [(18, 56), (19, 8)] 2596 [(gotLabel "malloc", 2)] [1, 2] []

/-- **2596**: the block for the factors is there or refused. -/
def tM : Cut2 := tmpl 2596 [(.rax, .var 18), (.r14, .var 19), (.r12, .var 20), (.rbp, .var 21), (.r15, .var 22)]
  [fw 72 (.var 23)] [] 3460 [] [] []

/-- **2636**: factor 20 is a coordinate of the point, in region 2; region 1 is its place. -/
def tFe : Cut2 := tmpl 2636 [(.rax, .ptr 1 2), (.rcx, .var 20), (.r12, .var 21), (.rbp, .var 22), (.rdi, .ptr 0 654), (.r14, .ptr 2 0), (.rbx, .var 23), (.r15, .var 24)]
  [fw 72 (.var 25), ⟨2, 0, 8, .var 26⟩, ⟨2, 8, 8, .var 27⟩, ⟨2, 16, 8, .var 28⟩] [(18, 32), (19, 24)] 0 [] [2] []

/-- **2636**: factor 19 is a bit of the offset. -/
def tFx : Cut2 := tmpl 2636 [(.rax, .ptr 1 2), (.rcx, .var 19), (.r12, .var 20), (.rbp, .var 21), (.rdi, .ptr 0 654), (.r14, .var 22), (.rbx, .var 23), (.r15, .var 24)]
  [fw 72 (.var 25)] [(18, 32)] 0 [] [] []

/-- **2644**: `gamma` gets the products of the factors of the blocks. -/
def tX : Cut2 := tmpl 2644 [(.rbx, .var 18), (.r15, .var 19)]
  [fw 56 (.var 20), fw 64 (.var 21)] [] 2651 [] [] []

/-- **2651**: the lanes' factors get the products of the lane's. -/
def tY : Cut2 := tmpl 2651 [(.rbx, .var 18), (.r15, .var 19)]
  [fw 96 (.var 20), fw 152 (.var 21), fw 11880 (.var 22), fw 88 (.var 23)] [] 2658 [] [] []

/-- **2658**: whether there are new ones. -/
def tZa : Cut2 := tmpl 2658 [(.rbx, .var 18), (.rbp, .var 19), (.r12, .var 20)]
  [fw 11880 (.var 21), fw 16 (.var 22), fw 32 (.var 23), fw 18064 (.var 24)] [] 0 [] [] []

/-- **2666**: the new ones are to be multiplied by the claim's power, region 1. Region 2 is the reduction's table. The frame is without the stack arguments. -/
def tZ : Cut2 := { tmpl 2666 [(.rdx, .var 20), (.rdi, .var 21), (.r12, .var 22), (.rbx, .var 23), (.rbp, .var 24), (.r15, .var 25)]
  [fw 11872 (.var 26), fw 144 (.var 27), ⟨1, 0, 8, .var 28⟩, ⟨1, 8, 8, .var 29⟩, ⟨1, 16, 8, .var 30⟩, ⟨2, 0, 8, .var 31⟩, ⟨2, 8, 8, .var 32⟩] [] 0 [(".LCPI648_0", 2)] [1, 2] [(.bin .add .W64 (.var 27) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 8)), 1, 0)] with
  rs := [(17, 18072), (18, 24), (19, 16)]
  bounds := [alignFactAt 2 0 16] }

/-- **2683**: one product, in region 1. -/
def tS : Cut2 := { tmpl 2683 [(.rax, .ptr 1 0), (.rcx, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r15, .var 22)]
  [⟨1, 0, 8, .var 31⟩, ⟨1, 8, 8, .var 32⟩, ⟨1, 16, 8, .var 33⟩] [(18, 24)] 0 [] [] [] with
  vregs := [(.mm0, [.var 23, .var 24]), (.mm1, [.var 25, .var 26]), (.mm2, [.var 27, .var 28]), (.mm10, [.var 29, .var 30])]
  bounds := [] }

/-- **2731**: the search for a pattern with the low factors. -/
def tP : Cut2 := tmpl 2731 [(.rbx, .var 18), (.rbp, .var 19), (.r15, .var 20)]
  [fw 5312 (.var 21), fw 5304 (.var 22)] [] 0 [] [] []

/-- **2744**: the next pattern, region 1. -/
def tQ : Cut2 := tmpl 2744 [(.r14, .ptr 1 0), (.rax, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r15, .var 22)]
  [⟨1, 16, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩] [(18, 120)] 0 [] [] []

/-- **2760**: the next factor of the pattern, region 1, and the claim's, region 2. -/
def tE : Cut2 := tmpl 2760 [(.rcx, .var 20), (.rsi, .var 21), (.rdx, .var 22), (.rax, .var 23), (.rbx, .var 24), (.rbp, .var 25), (.r14, .var 26), (.r15, .var 27)]
  [⟨1, 0, 1, .var 28⟩, ⟨1, 1, 1, .var 29⟩, ⟨1, 8, 8, .var 30⟩, ⟨1, 16, 8, .var 31⟩, ⟨1, 24, 8, .var 32⟩, ⟨2, 0, 1, .var 33⟩, ⟨2, 1, 1, .var 34⟩, ⟨2, 8, 8, .var 35⟩, ⟨2, 16, 8, .var 36⟩, ⟨2, 24, 8, .var 37⟩] [(18, 32), (19, 32)] 0 [] [] [(.bin .add .W64 (.var 20) (.var 21), 1, 0), (.bin .add .W64 (.var 24) (.var 21), 2, 0)]

/-- **2756**: the two are equal. -/
def tG : Cut2 := tmpl 2756 [(.rcx, .var 18), (.rsi, .var 19), (.rdx, .var 20), (.rax, .var 21), (.rbx, .var 22), (.rbp, .var 23), (.r14, .var 24), (.r15, .var 25)]
  [] [] 0 [] [] []

/-- **2740**: the pattern is another. -/
def tN : Cut2 := tmpl 2740 [(.r14, .var 18), (.rax, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r15, .var 22)]
  [] [] 0 [] [] []

/-- **2777**: the pattern, region 1, has the factors: its claims get one more. -/
def tU : Cut2 := tmpl 2777 [(.r14, .ptr 1 0), (.rbx, .var 19)]
  [⟨1, 40, 8, .var 20⟩, ⟨1, 24, 8, .var 21⟩] [(18, 120)] 2783 [] [] []

/-- **2783**: back from `grow_one`. -/
def tUr : Cut2 := tmpl 2783 [(.r14, .var 18), (.r15, .var 19), (.rbx, .var 20)]
  [] [] 0 [] [] []

/-- **2568**: the claim is written, in region 2, and the pattern's length. -/
def tV : Cut2 := tmpl 2568 [(.r14, .ptr 1 0), (.r15, .var 20), (.rbx, .var 21)]
  [⟨1, 32, 8, .var 22⟩, fw 32 (.var 23), fw 16 (.var 24)] [(18, 120), (19, 8)] 0 [] [] [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 20) (.lit 8)), 2, 0)]

/-- **2575**: the factors are freed. -/
def tW : Cut2 := tmpl 2575 [(.r12, .var 19), (.rbx, .var 20), (.r15, .var 21)]
  [fw 128 (.var 22), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] 2582 [(gotLabel "free", 1)] [1] []

/-- **2582**: the next claim, or the end. -/
def tR : Cut2 := tmpl 2582 [(.r14, .var 18), (.r12, .var 19), (.r15, .var 20)]
  [fw 168 (.var 21), fw 5256 (.var 22), fw 5264 (.var 23), fw 64 (.var 24)] [] 0 [] [] []

/-- **2785**: no pattern has the factors: their table. -/
def tA : Cut2 := tmpl 2785 [(.rbx, .var 18), (.rbp, .var 19), (.r15, .var 20)]
  [] [] 2793 [] [] []

/-- **2793**: the block of the first packed form. -/
def tB : Cut2 := tmpl 2793 [(.rbx, .var 19)]
  [fw 10280 (.var 20), fw 10288 (.var 21), fw 10296 (.var 22), ⟨1, 0, 8, .label "posix_memalign"⟩] [(18, 8)] 2807 [(gotLabel "posix_memalign", 1)] [1] []

/-- **2807**: it is there or refused. -/
def tC : Cut2 := tmpl 2807 [(.rax, .var 18), (.rbx, .var 19), (.rbp, .var 20), (.r14, .var 21)]
  [fw 10280 (.var 22)] [] 4438 [] [] []

/-- **2817**: eight entries of the table, region 1, go to region 2 by planes. -/
def tD : Cut2 := { tmpl 2817 [(.rax, .var 20), (.rcx, .var 21), (.rdx, .var 22), (.rbx, .var 23), (.rbp, .var 24), (.r14, .var 25)]
  [⟨1, 0, 8, .var 26⟩, ⟨1, 8, 8, .var 27⟩, ⟨1, 16, 8, .var 28⟩, ⟨1, 24, 8, .var 29⟩, ⟨1, 32, 8, .var 30⟩, ⟨1, 40, 8, .var 31⟩, ⟨1, 48, 8, .var 32⟩, ⟨1, 56, 8, .var 33⟩, ⟨1, 64, 8, .var 34⟩, ⟨1, 72, 8, .var 35⟩, ⟨1, 80, 8, .var 36⟩, ⟨1, 88, 8, .var 37⟩, ⟨1, 96, 8, .var 38⟩, ⟨1, 104, 8, .var 39⟩, ⟨1, 112, 8, .var 40⟩, ⟨1, 120, 8, .var 41⟩, ⟨1, 128, 8, .var 42⟩, ⟨1, 136, 8, .var 43⟩, ⟨1, 144, 8, .var 44⟩, ⟨1, 152, 8, .var 45⟩, ⟨1, 160, 8, .var 46⟩, ⟨1, 168, 8, .var 47⟩, ⟨1, 176, 8, .var 48⟩, ⟨1, 184, 8, .var 49⟩] [(18, 192), (19, 192)] 0 [] [1] [(.bin .add .W64 (.var 24) (.var 21), 1, 0), (.bin .add .W64 (.var 20) (.var 21), 2, 0)] with
  vregs := []
  bounds := [alignFactAt 2 0 32, alignFactAt 2 32 32, alignFactAt 2 64 32, alignFactAt 2 96 32] }

/-- **2849**: the block of the second packed form. -/
def tK : Cut2 := tmpl 2849 [(.rbx, .var 19), (.rbp, .var 20), (.r14, .var 21)]
  [fw 160 (.var 22), ⟨1, 0, 8, .label "posix_memalign"⟩] [(18, 8)] 2856 [(gotLabel "posix_memalign", 1)] [1] []

/-- **2856**: it is there or refused. -/
def tL : Cut2 := tmpl 2856 [(.rax, .var 18), (.rbx, .var 19), (.rbp, .var 20), (.r14, .var 21)]
  [fw 10280 (.var 22), fw 16 (.var 23)] [] 4433 [] [] []

/-- **2873**: eight entries of the table, region 1, go to region 2 by pairs. -/
def tO : Cut2 := { tmpl 2873 [(.rax, .var 20), (.rcx, .var 21), (.rdx, .var 22), (.rbx, .var 23), (.rbp, .var 24), (.r14, .var 25), (.r15, .var 50)]
  [⟨1, 0, 8, .var 26⟩, ⟨1, 8, 8, .var 27⟩, ⟨1, 16, 8, .var 28⟩, ⟨1, 24, 8, .var 29⟩, ⟨1, 32, 8, .var 30⟩, ⟨1, 40, 8, .var 31⟩, ⟨1, 48, 8, .var 32⟩, ⟨1, 56, 8, .var 33⟩, ⟨1, 64, 8, .var 34⟩, ⟨1, 72, 8, .var 35⟩, ⟨1, 80, 8, .var 36⟩, ⟨1, 88, 8, .var 37⟩, ⟨1, 96, 8, .var 38⟩, ⟨1, 104, 8, .var 39⟩, ⟨1, 112, 8, .var 40⟩, ⟨1, 120, 8, .var 41⟩, ⟨1, 128, 8, .var 42⟩, ⟨1, 136, 8, .var 43⟩, ⟨1, 144, 8, .var 44⟩, ⟨1, 152, 8, .var 45⟩, ⟨1, 160, 8, .var 46⟩, ⟨1, 168, 8, .var 47⟩, ⟨1, 176, 8, .var 48⟩, ⟨1, 184, 8, .var 49⟩] [(18, 192), (19, 192)] 0 [] [1] [(.bin .add .W64 (.var 24) (.var 21), 1, 160), (.bin .add .W64 (.var 20) (.var 21), 2, 160)] with
  vregs := []
  bounds := [alignFactAt 2 0 32, alignFactAt 2 32 32, alignFactAt 2 64 32, alignFactAt 2 96 32, alignFactAt 2 128 32, alignFactAt 2 160 32] }

/-- **2907**: the table is freed. -/
def tI : Cut2 := tmpl 2907 [(.rax, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r14, .var 22), (.r15, .var 23)]
  [fw 48 (.var 24), fw 176 (.var 25), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] 2921 [(gotLabel "free", 1)] [1] []

/-- **2921**: a block for the low factors. -/
def tJ : Cut2 := tmpl 2921 [(.rbx, .var 19), (.r15, .var 20)]
  [fw 56 (.var 21), ⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] 2927 [(gotLabel "malloc", 1)] [1] []

/-- **2927**: they are copied. -/
def tAA : Cut2 := tmpl 2927 [(.rax, .var 19), (.rbx, .var 20), (.rbp, .var 21), (.r14, .label "malloc"), (.r15, .var 22)]
  [⟨1, 0, 8, .label "memcpy"⟩] [(18, 8)] 2934 [(gotLabel "memcpy", 1)] [1] []

/-- **2934**: a block for the claim. -/
def tBB : Cut2 := tmpl 2934 [(.rbx, .var 18), (.r12, .var 19), (.r14, .label "malloc"), (.r15, .var 20)]
  [] [] 2936 [] [] []

/-- **4416**: the block for the low factors was refused. -/
def tR0 : Cut2 := tmpl 4416 [(.rbp, .var 18)] [] [] 4420 [] [] []

/-- **3874**: the block for the claim was refused. -/
def tC0 : Cut2 := tmpl 3874 [] [] [] 3878 [] [] []

/-- **2936**: the pattern in the frame. Region 1 is the block. -/
def tCC : Cut2 := tmpl 2936 [(.rax, .ptr 1 0), (.rbx, .var 19), (.r12, .var 20), (.r15, .var 21)]
  [fw 96 (.var 22), fw 32 (.var 23), fw 10280 (.var 24), fw 10288 (.var 25), fw 10296 (.var 26), fw 10304 (.var 27), fw 10312 (.var 28), fw 10320 (.var 29), fw 5312 (.var 30), fw 5296 (.var 31)] [(18, 8)] 2961 [] [] []

/-- **2961**: the pattern goes to its place, region 1. -/
def tDD : Cut2 := tmpl 2961 [(.r14, .var 19), (.rbx, .var 20), (.r15, .var 21)]
  [fw 5304 (.var 22), fw 32 (.var 23), fw 5312 (.var 39), fw 640 (.var 24), fw 648 (.var 25), fw 656 (.var 26), fw 664 (.var 27), fw 672 (.var 28), fw 680 (.var 29), fw 688 (.var 30), fw 696 (.var 31), fw 704 (.var 32), fw 712 (.var 33), fw 720 (.var 34), fw 728 (.var 35), fw 736 (.var 36), fw 744 (.var 37), fw 752 (.var 38)] [(18, 120)] 0 [] [] [(.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 19) (.lit 120)), 1, 0)]

/-- The jumps of this stretch. -/
def jt : List (Nat × Nat) :=
  [(2534, 2976), (2545, 3454), (2547, 3985), (2553, 3995), (2566, 2584), (2583, 2982), (2593, 2606), (2601, 3487), (2603, 2613), (2604, 2644), (2612, 2644), (2616, 2636), (2635, 2644), (2638, 2618),
   (2642, 2624), (2661, 3841), (2662, 2731), (2665, 4411), (2730, 2683), (2734, 2785), (2738, 2744), (2743, 2785), (2746, 2740), (2750, 2760), (2755, 2740), (2759, 2777), (2763, 2740), (2765, 2752),
   (2768, 2740), (2771, 2740), (2774, 2756), (2775, 2740), (2780, 2568), (2783, 2568), (2797, 2860), (2813, 4434), (2848, 2817), (2857, 2864), (2859, 2866), (2863, 2909), (2869, 4429), (2906, 2873),
   (2917, 2921), (2928, 4416), (2938, 3874), (2957, 2961), (2975, 2575), (2981, 2986), (3489, 3456)]

def cuts : List Nat := [2568, 2575, 2584, 2636, 2644, 2666, 2683, 2731, 2740, 2744, 2756, 2760, 2777, 2785, 2817, 2849, 2873, 2907, 2961, 2986, 3454, 3841, 3874, 3985, 3995, 4411, 4416]

sym_walk wH := run code jt cuts tH.i tH.S
sym_walk wT := run code jt cuts tT.i tT.S
sym_walk wM := run code jt cuts tM.i tM.S
sym_walk wFe := run code jt cuts tFe.i tFe.S
sym_walk wFx := run code jt cuts tFx.i tFx.S
sym_walk wX := run code jt cuts tX.i tX.S
sym_walk wY := run code jt cuts tY.i tY.S
sym_walk wZa := run code jt cuts tZa.i tZa.S
sym_walk wZ := run code jt cuts tZ.i tZ.S
sym_walk wS := run code jt cuts tS.i tS.S
sym_walk wP := run code jt cuts tP.i tP.S
sym_walk wQ := run code jt cuts tQ.i tQ.S
sym_walk wE := run code jt cuts tE.i tE.S
sym_walk wG := run code jt cuts tG.i tG.S
sym_walk wN := run code jt cuts tN.i tN.S
sym_walk wU := run code jt cuts tU.i tU.S
sym_walk wUr := run code jt cuts tUr.i tUr.S
sym_walk wV := run code jt cuts tV.i tV.S
sym_walk wW := run code jt cuts tW.i tW.S
sym_walk wR := run code jt cuts tR.i tR.S
sym_walk wA := run code jt cuts tA.i tA.S
sym_walk wB := run code jt cuts tB.i tB.S
sym_walk wC := run code jt cuts tC.i tC.S
sym_walk wD := run code jt cuts tD.i tD.S
sym_walk wK := run code jt cuts tK.i tK.S
sym_walk wL := run code jt cuts tL.i tL.S
sym_walk wO := run code jt cuts tO.i tO.S
sym_walk wI := run code jt cuts tI.i tI.S
sym_walk wJ := run code jt cuts tJ.i tJ.S
sym_walk wAA := run code jt cuts tAA.i tAA.S
sym_walk wBB := run code jt cuts tBB.i tBB.S
sym_walk wR0 := run code jt cuts tR0.i tR0.S
sym_walk wC0 := run code jt cuts tC0.i tC0.S
sym_walk wCC := run code jt cuts tCC.i tCC.S
sym_walk wDD := run code jt cuts tDD.i tDD.S

end

end ProverAsm.Whir.Open.Claims
