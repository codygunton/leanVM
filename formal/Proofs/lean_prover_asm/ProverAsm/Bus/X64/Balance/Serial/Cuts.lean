module

public import ProverAsm.Bus.X64.Balance.Serial.Kit
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.Balance.Serial.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The serial pass of `leaf::prove_balance`: its walks (x86-64)

Directives 2588 to 3089, for each side `s` (RBP, and R15 is `24 s`):

| Template | Directive | To |
| --- | --- | --- |
| `p0` | 2588 | the first side's head |
| `p1 s` | 2624, a side's head | 2636 or 2670 |
| `p2 s` | 2636, a `LeafBlock` | 2636, 2670, or the call of `fill` |
| `p3` | 2663, `fill` returned | 2636 or 2670 |
| `p4 s` | 2670, the blocks are done; a side with none gets the leaf `1` | 2682 |
| `p5 s` | 2682 | the first call of `products_into` |
| `p6` | 2728, its return | 2893, 2883 or 2735 |
| `z1`, `m1`, `m2`, `m3`, `w1` | 2883 to 2890, the product of the last elements | 2893 |
| `p7 s` | 2893 | the second call of `products_into` |
| `p8`, `z2`, `n1`, `n2`, `n3`, `w2` | 2924 to 3080, its return and the last product | 2618 |
| `p9` | 2618, the next side | 2624 or 3089 |
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Bus.X64.Balance
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the pass. -/
def jtS : List (Nat × Nat) :=
  [(2607, 2624), (2623, 3089), (2628, 2670), (2631, 2636), (2635, 2670), (2639, 2632), (2642, 2632), (2649, 3767), (2651, 3767), (2669, 2629), (2675, 2682), (2677, 4557), (2685, 3753), (2693, 3758), (2700, 3081), (2706, 4098),
    (2730, 2893), (2732, 2883), (2781, 2886), (2832, 2886), (2882, 2886), (2901, 3762), (2908, 3084), (2910, 4098), (2926, 2618), (2929, 2608), (2978, 2611), (3030, 2611), (3080, 2611), (3083, 2701), (3087, 2911), (3088, 4098)]

/-- The constants' labels. -/
def lOne : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"
def l5 : Label := ".LCPI332_5"
def l6 : Label := ".LCPI332_6"
def l7 : Label := ".LCPI332_7"

def p0 : Cut2 := tm 2588 [] 0 [] [fw 656 (va 0), fw 664 (va 1)] [] 0 [] [alignFactAt 0 168 16]
def p1 (s : Nat) : Cut2 := tm 2624 [] 0 [(.rbp, .lit s), (.r15, .lit (24 * s)), (.rcx, va 0)] [fw (1112 + 8 * s) (va 1), fw 232 (va 2), fw 32 (va 3)]
def p2 (s : Nat) : Cut2 := tm 2636 [88] 1 [(.rbx, .ptr 1 0), (.rbp, .lit s), (.r15, .lit (24 * s)), (.rcx, va 0), (.r9, va 1)]
  [⟨1, 24, 8, va 2⟩, ⟨1, 32, 8, va 3⟩, ⟨1, 40, 8, va 4⟩, fw (912 + 24 * s) (va 5), fw (904 + 24 * s) (va 6), fw 880 (va 7), fw 888 (va 8)] [] 2663
def p3 : Cut2 := tm 2663 [88] 1 [(.rbx, .ptr 1 0), (.r12, va 0), (.r14, va 1)] [⟨1, 32, 8, va 2⟩, fw 64 (va 3)]
def p4 (s : Nat) : Cut2 := tm 2670 [24, 24] 1 [(.rbp, .lit s), (.r15, .lit (24 * s))] [fw (1896 + 64 * s) (va 0), fw (912 + 24 * s) (va 1), fw (904 + 24 * s) (.ptr 1 0), ⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩] [(lOne, 2)]
def p5 (s : Nat) : Cut2 := tm 2682 [] 0 [(.rsi, va 0), (.r9, va 1), (.rbp, .lit s), (.r15, .lit (24 * s))] [fw (752 + 24 * s) (va 2), fw (904 + 24 * s) (va 3), fw (744 + 24 * s) (va 4)] [] 2728
def p6 : Cut2 := tm 2728 [] 0 [(.rbx, va 0), (.r12, va 1), (.r13, va 2), (.r14, va 3)] [fw 16 (va 4)]
def p7 (s : Nat) : Cut2 := tm 2893 [] 0 [(.rcx, va 0), (.rbp, .lit s)] [fw 8 (va 1), fw (992 + 24 * s) (va 2), fw 104 (va 3), fw (984 + 24 * s) (va 4)] [] 2924
def p8 : Cut2 := tm 2924 [] 0 [(.r12, va 0), (.r13, va 1), (.r14, va 2), (.r15, va 3)] [fw 64 (va 4), fw 16 (va 5)]
def p9 : Cut2 := tm 2618 [] 0 [(.rbp, va 0)] [fw 608 (va 1)]

/-- The empty product, from the constant `1` of 4 bytes, at `i`; the place that it goes to from the registers `b` and R13. -/
def zr (i : Nat) (b : Reg64) : Cut2 := tm i [4] 0 [(b, va 0), (.r13, va 1)] [] [(l7, 1)]

/-- The write of a product at `i`, and the word at `o` is read. -/
def wr (i o : Nat) : Cut2 := tm i [24] 1 [(.rax, .ptr 1 0), (.rcx, va 0)] [fw o (va 3)] [] 0 [(.mm0, [va 1, va 2])]

/-- The reduction's table, as two words. -/
def nib0 : Nat := 0x6c77415a362d1b00
def nib1 : Nat := 0xc3d8eef59982b4af

/-- The regions of a product: the element read, two constants. Its words, and the constants'. -/
def mulW : List Write := [⟨1, 0, 8, va 3⟩, ⟨1, 8, 8, va 4⟩, ⟨1, 16, 8, va 5⟩, ⟨3, 0, 8, .lit nib0⟩, ⟨3, 8, 8, .lit nib1⟩]
def mulL : List (Label × Nat) := [(l5, 2), (l6, 3)]

/-- **The first product**, by `1`, at `i`: the elements' number in `n`, the output's base in `b`. -/
def ma (i : Nat) (n b : Reg64) : Cut2 :=
  tm i [24, 16, 16] 1 [(.rax, .ptr 1 0), (n, va 0), (.r13, va 1), (b, va 2)] (fw 160 (.lit 1) :: fw 168 (.lit 0) :: ⟨2, 0, 8, .lit 0⟩ :: ⟨2, 8, 8, .lit 1⟩ :: mulW) mulL 0 [] [alignFactAt 0 168 16, alignFact 3 16]

/-- **The next product**, at `i`, by the element at `d` from RAX; the product so far in XMM0 and RCX. -/
def mb (i d : Nat) (n b : Reg64) : Cut2 :=
  tm i [24, 16, 16] 1 [(.rax, .ptr 1 (-(d : Int))), (n, va 0), (.r13, va 1), (b, va 2), (.rcx, va 6)] mulW mulL 0 [(.mm0, [va 7, va 8])] [alignFact 3 16]

sym_walk w0 := run code jtS [2624] p0.i p0.S
sym_walk w1_0 := run code jtS [2636, 2670] (p1 0).i (p1 0).S
sym_walk w1_1 := run code jtS [2636, 2670] (p1 1).i (p1 1).S
sym_walk w1_2 := run code jtS [2636, 2670] (p1 2).i (p1 2).S
sym_walk w2_0 := run code jtS [2636, 2670, 3767] (p2 0).i (p2 0).S
sym_walk w2_1 := run code jtS [2636, 2670, 3767] (p2 1).i (p2 1).S
sym_walk w2_2 := run code jtS [2636, 2670, 3767] (p2 2).i (p2 2).S
sym_walk w3 := run code jtS [2636, 2670] p3.i p3.S
sym_walk w4_0 := run code jtS [2682, 4557] (p4 0).i (p4 0).S
sym_walk w4_1 := run code jtS [2682, 4557] (p4 1).i (p4 1).S
sym_walk w4_2 := run code jtS [2682, 4557] (p4 2).i (p4 2).S
sym_walk w5_0 := run code jtS [3753, 3758, 4098] (p5 0).i (p5 0).S
sym_walk w5_1 := run code jtS [3753, 3758, 4098] (p5 1).i (p5 1).S
sym_walk w5_2 := run code jtS [3753, 3758, 4098] (p5 2).i (p5 2).S
sym_walk w6 := run code jtS [2735, 2883, 2893] p6.i p6.S
sym_walk w7_0 := run code jtS [3762, 4098] (p7 0).i (p7 0).S
sym_walk w7_1 := run code jtS [3762, 4098] (p7 1).i (p7 1).S
sym_walk w7_2 := run code jtS [3762, 4098] (p7 2).i (p7 2).S
sym_walk w8 := run code jtS [2608, 2618, 2932] p8.i p8.S
sym_walk w9 := run code jtS [2624, 3089] p9.i p9.S
sym_walk wz1 := run code jtS [2890] (zr 2883 .r15).i (zr 2883 .r15).S
sym_walk wz2 := run code jtS [2615] (zr 2608 .rbx).i (zr 2608 .rbx).S
sym_walk ww1 := run code jtS [2893] (wr 2890 16).i (wr 2890 16).S
sym_walk ww2 := run code jtS [2618] (wr 2615 64).i (wr 2615 64).S

end

end ProverAsm.Bus.X64.Balance.Serial
