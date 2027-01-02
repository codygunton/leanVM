module

public import ProverAsm.Bus.X64.Balance.Serial.Cuts
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.Balance.Serial.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The trees of `leaf::prove_balance`: the walks up to the last side (x86-64)

Directives 3089 to 3359, for each side `s`: its three `Vec`s go to the tree's `Leaves` at `1392 + 96 s`, with the ranges of ones of its blocks of 16 rows or more, sorted by their starts.

| Template | Directive | To |
| --- | --- | --- |
| `q0` | 3089, the nine `Vec`s go to the iterators at `272` | 3147 |
| `q1 s` | 3147, a side's head (RDX) | 3130, 3186, or an assertion |
| `q2 s` | 3186, a `LeafBlock`, no range is found yet | 3186, 3130, or the call of `malloc` |
| `q3`, `q3n` | 3208, `malloc` returned | 3231 or 3130; the exit of a refused allocation |
| `q4 s` | 3231, a `LeafBlock`, with the ranges found at `2080` | 3231, 3272, 3256, or the call of `reserve` |
| `q5` | 3254, `reserve` returned | 3256 |
| `q6` | 3256, the range is pushed | 3231 or 3272 |
| `q7` | 3272, all ranges are found | 3313 or 3278 |
| `q8` | 3278, they are sorted | 3130 |
| `q9 s` | 3130, the tree's twelve words | 3147 or 3359 |
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Serial
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the stretch. -/
def jtT : List (Nat × Nat) :=
  [(3121, 3147), (3146, 3359), (3154, 4450), (3158, 4456), (3164, 4465), (3174, 3293), (3182, 3186), (3185, 3122), (3190, 3183), (3193, 3183), (3198, 3183), (3210, 4672), (3222, 3297), (3227, 3231), (3230, 3272), (3235, 3228), (3238, 3228), (3243, 3228), (3247, 3256), (3271, 3225), (3277, 3313), (3292, 3130), (3296, 3130), (3312, 3130), (3315, 3354), (3322, 3334), (3333, 3278), (3338, 3328), (3346, 3323), (3351, 3341), (3353, 3325), (3358, 3278)]

/-- The three words of a `Vec` in the frame at `o`, from the value `i` on. -/
def vec3 (o i : Nat) : List Write := [fw o (va i), fw (o + 8) (va (i + 1)), fw (o + 16) (va (i + 2))]

def q0 : Cut2 := tm 3089 [] 0 [] (vec3 896 0 ++ vec3 920 3 ++ vec3 944 6 ++ vec3 736 9 ++ vec3 760 12 ++ vec3 784 15 ++ vec3 976 18 ++ vec3 1000 21 ++ vec3 1024 24 ++ [fw 224 (va 27)])
def q1 (s : Nat) : Cut2 := tm 3147 [] 0 [(.rdx, .lit s), (.r10, .ptr 0 296), (.rsi, va 0)] (vec3 (288 + 24 * s) 1 ++ vec3 (376 + 24 * s) 4 ++ vec3 (480 + 24 * s) 7 ++ [fw 32 (va 10), fw 232 (va 11)])
def q2 (s : Nat) : Cut2 := tm 3186 [88, 8] 1 [(.r14, .ptr 1 0), (.rax, va 0), (.rbp, .lit s), (.r8, va 1), (.rdi, va 2), (.r9, va 3), (.rbx, va 4), (.r11, va 5)]
  [⟨1, 24, 8, va 6⟩, ⟨1, 32, 8, va 7⟩, ⟨1, 40, 8, va 8⟩, ⟨1, 48, 8, va 9⟩, fw 8 (va 10), fw 104 (va 11), fw 608 (va 12), fw 192 (va 13), fw 160 (va 14), ⟨2, 0, 8, .label "malloc"⟩] [(gotLabel "malloc", 2)] 3208

/-- The saved registers of a side, which the exits at 3130 load. -/
def savedW (i : Nat) : List Write := [fw 224 (va i), fw 136 (va (i + 1)), fw 184 (va (i + 2)), fw 96 (va (i + 3)), fw 112 (va (i + 4)), fw 48 (va (i + 5)), fw 8 (va (i + 6)), fw 104 (va (i + 7)), fw 608 (va (i + 8)), fw 192 (va (i + 9)), fw 160 (va (i + 10))]
def q3 : Cut2 := tm 3208 [64] 1 [(.rax, .ptr 1 0), (.r13, va 0), (.rbx, va 1), (.r15, va 2), (.r14, va 3)] (fw 64 (va 4) :: savedW 5)
def q3n : Cut2 := tm 3208 [] 0 [(.rax, .lit 0)] [] [] 4681
def q4 (s : Nat) : Cut2 := tm 3231 [88] 1 [(.r14, .ptr 1 0), (.rdx, va 0), (.rbp, .lit s)] [⟨1, 24, 8, va 1⟩, ⟨1, 32, 8, va 2⟩, ⟨1, 40, 8, va 3⟩, ⟨1, 48, 8, va 4⟩, fw 144 (va 5), fw 2080 (va 6)] [] 3254
def q5 : Cut2 := tm 3254 [] 0 [] [fw 2088 (va 0)]
def q6 : Cut2 := tm 3256 [16] 1 [(.rbx, va 0), (.r13, va 1), (.r15, va 2), (.r14, va 3)] [fw 144 (va 4), fw 16 (va 5), fw 64 (va 6)] [] 0 [] [] [(.bin .add .W64 (va 5) (.bin .shl .W64 (va 4) (.lit 4)), 1, 0)]
def q7 : Cut2 := tm 3272 [] 0 [] [fw 2080 (va 0), fw 2088 (va 1), fw 144 (va 2)]
def q8 : Cut2 := tm 3278 [] 0 [] (fw 144 (va 0) :: savedW 1)
def q9 (s : Nat) : Cut2 := tm 3130 [] 0 [(.r12, .lit (3 * s)), (.r8, va 0), (.rdi, va 1), (.r13, va 2), (.r9, va 3), (.rbx, va 4), (.r15, va 5), (.r11, va 6), (.rcx, va 7), (.rax, va 8), (.r14, va 9), (.rbp, va 10), (.rdx, .lit (s + 1))] [fw 16 (va 11)]

end

public section

sym_walk y0 := run code jtT [3147] q0.i q0.S
sym_walk y1_0 := run code jtT [3130, 3186, 4450, 4456, 4465] (q1 0).i (q1 0).S
sym_walk y1_1 := run code jtT [3130, 3186, 4450, 4456, 4465] (q1 1).i (q1 1).S
sym_walk y1_2 := run code jtT [3130, 3186, 4450, 4456, 4465] (q1 2).i (q1 2).S
sym_walk y2_0 := run code jtT [3130, 3186] (q2 0).i (q2 0).S
sym_walk y2_1 := run code jtT [3130, 3186] (q2 1).i (q2 1).S
sym_walk y2_2 := run code jtT [3130, 3186] (q2 2).i (q2 2).S
sym_walk y3 := run code jtT [3130, 3231, 4672] q3.i q3.S
sym_walk y3n := run code jtT [3130, 3231] q3n.i q3n.S
sym_walk y4_0 := run code jtT [3231, 3256, 3272] (q4 0).i (q4 0).S
sym_walk y4_1 := run code jtT [3231, 3256, 3272] (q4 1).i (q4 1).S
sym_walk y4_2 := run code jtT [3231, 3256, 3272] (q4 2).i (q4 2).S
sym_walk y5 := run code jtT [3256] q5.i q5.S
sym_walk y6 := run code jtT [3231, 3272] q6.i q6.S
sym_walk y7 := run code jtT [3278, 3313] q7.i q7.S
sym_walk y8 := run code jtT [3130] q8.i q8.S
sym_walk y9_0 := run code jtT [3147, 3359] (q9 0).i (q9 0).S
sym_walk y9_1 := run code jtT [3147, 3359] (q9 1).i (q9 1).S
sym_walk y9_2 := run code jtT [3147, 3359] (q9 2).i (q9 2).S

end

end ProverAsm.Bus.X64.Balance.Trees
