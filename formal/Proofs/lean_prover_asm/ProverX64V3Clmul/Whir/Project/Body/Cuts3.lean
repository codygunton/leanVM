module

public import ProverX64V3Clmul.Whir.Project.Body.Cuts2
public meta import ProverX64V3Clmul.Whir.Project.Body.Cuts2

/-!
# The closure of `Terms::project`: the cuts of a block's fold

A ring without a pending fold folds the block. `c3644 i`: the bit transpose of eight words, `128` turns. `c3718`, `c3733` after the two `memset`s. `c3738 kk`: limb `kk` of the sums, in two halves:
`c3750 kk`, `c3857 kk` the passes over the 128 columns, `c3807 kk`, `c3914 kk` the transposes of the accumulators into the frame. `c3958` the words are put together to elements; `c3991`, `c3997` after
the two copies, to the frame and to the pending fold. The turns that write or read the frame are cuts of their own.

Ghosts: `143`, `144` the column's offsets in the frame and in the tables; `145` the block's words; `146` the limb's tables; `148`, `149` the column's tables; `150`–`181` the eight accumulators, four words each.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk

set_option Elab.async false

@[expose] public section

/-- Constant `c` in a vector register. -/
def cstV (c : Nat) : List Sym := (List.range 4).map fun i ↦ .lit (leWord (((cstL.getD c ("", [], 0)).2.1.drop (8 * i)).take 8))

def rF : List (Reg64 × Sym) := [(.rbx, .lit 1)]
def vT : List (RegMm × List Sym) := [(.mm7, cstV 1), (.mm8, cstV 2), (.mm9, cstV 3), (.mm10, cstV 4), (.mm11, cstV 5), (.mm12, cstV 6), (.mm13, cstV 7), (.mm14, cstV 8)]

def c3644 (i : Nat) : Cut2 := cut 3644 [(145, 8192)] [] [] (rF ++ [(.rbp, .var 35), (.rax, .lit (64 * i)), (.rdx, .lit i), (.rdi, .var 145), (.rsi, .lit 8192), (.r8, .lit 0), (.r10, .var 110)])
  svW vT [(.var 145, 33, 0)] (ret := 3718)

def sf : List Write := loc 496 (.var 110) :: svW
def sg : List Write := loc 352 (.var 73) :: sf
def c3718 : Cut2 := cut 3718 [] [] [] (rF ++ [(.rbp, .var 35)]) (loc 352 (.lit 0) :: sf) (ret := 3733)
def c3733 : Cut2 := cut 3733 [] [] [] (rF ++ [(.r14, .var 57)]) sg
def nibV : RegMm × List Sym := (.mm14, List.replicate 4 (.lit 0x0f0f0f0f0f0f0f0f))
def rL : List (Reg64 × Sym) := rF ++ [(.r14, .var 146), (.rsi, .ptr 0 3776)]
def c3738 (kk : Nat) : Cut2 := cut 3738 [] [] [] (rL ++ [(.rax, .lit (512 * kk))]) sg [nibV]

/-- The accumulators, and as they are cleared. -/
def accV (f : Nat → Nat → Sym) : List (RegMm × List Sym) := [RegMm.mm7, .mm6, .mm5, .mm4, .mm3, .mm2, .mm1, .mm0].zipIdx.map fun p ↦ (p.1, (List.range 4).map (f p.2))
def accG (i j : Nat) : Sym := .var (150 + 4 * i + j)

def c3750 (kk : Nat) : Cut2 := cut 3750 [(149, 512)] [] [] (rL ++ [(.rax, .lit (512 * kk)), (.rdx, .var 143), (.rcx, .var 148)]) sg (nibV :: accV accG) [(.var 148, 33, 480)]
def c3807 (kk : Nat) : Cut2 := cut 3807 [] [] [] (rL ++ [(.rax, .lit (512 * kk))]) sg (nibV :: accV accG)
def c3857 (kk : Nat) : Cut2 := cut 3857 [(149, 512)] [] [] (rL ++ [(.rax, .lit (512 * kk)), (.rdx, .bin .add .W64 (.ptr 0 3776) (.var 143)), (.rcx, .var 144)]) sg (nibV :: accV accG)
  [(.bin .add .W64 (.var 146) (.var 144), 33, 480)]
def c3914 (kk : Nat) : Cut2 := cut 3914 [] [] [] (rL ++ [(.rax, .lit (512 * kk))]) sg (nibV :: accV accG)

def c3958 : Cut2 := cut 3958 [] [] [(73, 8)] rF sg [] [(.var 73, 33, 0)] (ret := 3991)
def c3991 : Cut2 := cut 3991 [] [] [(73, 8)] (rF ++ [(.r14, .ptr 0 664), (.rbp, .label "memcpy")]) sg [] [(.var 73, 33, 0)] (ret := 3997)
def c3997 : Cut2 := cut 3997 [] [] [] rF sg

def cutsF : List Nat := cutsS ++ [3738, 3750, 3807, 3857, 3914, 3958]

/-! ## The row -/

/-- `24 n`, as the code finds it. -/
def n53 : Sym := .bin .add .W64 (.bin .mul .W64 (.var 53) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 53) (.lit 8)) (.lit 2))
def fw : List Write := loc 80 (.var 53) :: stb
def c4033 : Cut2 := cut 4033 [] [] [] [(.r12, n53), (.r13, .lit 8), (.r14, .var 62), (.rax, .var 75)] fw (ret := 4114)
def fx : List Write := loc 56 (.var 75) :: fw
def rW : List (Reg64 × Sym) := [(.r12, n53), (.r14, .var 62), (.r15, .var 53), (.r9, .lit 64), (.rbx, .var 23)]
def c4066 : Cut2 := f8 4066 24 rW fx [(.mm0, [.lit 0, .lit 0])]
def c4090 : Cut2 := f1 4090 24 rW fx [(.mm0, [.lit 0, .lit 0])]
def c4102 : Cut2 := fE 4102 24 4114 rW fx
def c4114 : Cut2 := cut 4114 [] [] [] [(.r12, n53), (.r14, .var 62), (.r15, .var 53), (.rbx, .var 23)] fx

def fy : List Write := loc 264 (.var 34) :: loc 112 (.var 53) :: loc 48 n53 :: fx
def rY : List (Reg64 × Sym) := [(.r9, .var 63), (.rsi, .var 31)]
/-- The division of the number of dots by the range's length. -/
def cE (b : Bool) : Cut2 := cut (if b then 4133 else 4129) [] [] [] (rY ++ [(.rcx, .var 64), (.rax, if b then .un .trunc .W32 (.var 65) else .var 65), (.rdx, .lit 0)]) fy
def cR (b : Bool) : Cut2 := cut (if b then 4134 else 4130) [] [] [] (rY ++ [(.rax, .var 112), (.rdx, .var 111)]) fy

def cutsR : List Nat := [3316, 4066, 4090, 4102, 4129, 4133, 4163, 4193, 4189, 4249, 4421, 4429, 4468, 4181, 4528]

end

end ProverX64V3Clmul.Whir.Project.Body
