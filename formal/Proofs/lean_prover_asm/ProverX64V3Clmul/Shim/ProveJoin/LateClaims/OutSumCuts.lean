module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSum
public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.GoBounds
import ProverAsm.Heavy

/-!
# The output claim's sum and the input words' weights: the templates of the walks

5697 to 5841: the loop over the 36 products, its sum in XMM9 and R13; the 27 elements of the table of the seven from the 48th in a new block, and `weights_of` them; the claim's words at 1712; the free of the table of the seven.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

def sumCuts : List Nat := [5701, 5757, 5762, 5841]
abbrev inWinL : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak18input_word_windows"
abbrev nibL : Label := ".LCPI325_8"

abbrev sumG : List (Reg64 × Sym) := [(.r15, .var 20), (.r12, .var 21), (.r14, .var 22)]
/-- Before the loop: the table of the spill in region 1. -/
abbrev cZero : Cut2 := tmb 5697 0 sumG [⟨1, 0, 8, .lit nib0⟩, ⟨1, 8, 8, .lit nib1⟩] [(18, 16)] [1] [(nibL, 1)] [] [alignFact 1 16] []
abbrev eZero : List Exp := [here 5701 [] (sumG ++ [(.rax, .lit 0), (.r13, .lit 0)]) [] [] [(.mm9, [.lit 0, .lit 0]), (.mm8, nibS)]]
/-- A turn: an element of the table in region 1, a value in region 2. -/
abbrev cTurn : Cut2 := tm 5701 0 (sumG ++ [(.rax, .var 23), (.r13, .var 38)]) (rws 1 0 30 3 ++ rws 2 0 33 3) [(40, 24), (41, 24)] [1, 2] [] [(.mm9, [.var 36, .var 37]), (.mm8, nibS)] [] [(ad (.var 20) (.var 23), 1, 0), (ad (.var 21) (.var 23), 2, -1032)]
abbrev lastT : SBool := isE (ad (.lit 24) (.var 23)) (.lit 864)
abbrev eTurn : List Exp := [here 5701 [(.not lastT, true)] (sumG ++ [(.rax, ad (.lit 24) (.var 23)), (.r13, sumR)]) [] [] [(.mm9, sumV), (.mm8, nibS)], here 5757 [(.not lastT, false)] (sumG ++ [(.r13, sumR)]) [] [] [(.mm9, sumV)]]
/-- A block for 27 elements. -/
abbrev cW27 : Cut2 := tm 5757 5760 [(.r15, .var 20), (.r14, .var 22), (.r13, .var 38)] [⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] [1] [(gotLabel "malloc", 1)] [(.mm9, [.var 36, .var 37])] [192]
abbrev eW27 : List Exp := [into "malloc" 5760 [] [(.r15, .var 20), (.r14, .var 22), (.r13, .var 38), (.rdi, .lit 648)] [fw 192 (.var 36), fw 200 (.var 37)] [(192, 208)]]
abbrev cW27N : Cut2 := tm 5760 7934 [(.r15, .var 20), (.r14, .var 22), (.r13, .var 38), (.rax, .var 18)] []
abbrev eW27N : List Exp := [into handleL 7934 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [], here 5762 [(isZ (.var 18), false)] [(.r15, .var 20), (.r14, .var 22), (.r13, .var 38), (.rax, .var 18)] [] []]
abbrev cCopyI : Cut2 := tm 5762 5813 [(.rax, .ptr 1 0), (.r15, .ptr 2 0), (.r14, .var 22), (.r13, .var 38)] [] [(18, 648), (19, 3072)] [2]
abbrev eCopyI : List Exp := [⟨.call weightsL 5813, 0, [], [(.r15, .ptr 2 0), (.r13, .var 38), (.rbx, .ptr 1 0), (.rdi, fp 480), (.rsi, .label inWinL), (.rdx, .ptr 1 0), (.rcx, .lit 27), (.r8, .lit 4096)], fw 144 (.var 22) :: copies 0 1152 81, [(0, 0, 8), (0, 152, 160), (1, 0, 648)], []⟩]
abbrev cInW : Cut2 := tm 5813 5818 [(.r15, .var 20), (.r13, .var 38), (.rbx, .var 24)] (fws 480 25 3 ++ [⟨1, 0, 8, .label "free"⟩]) [(18, 8)] [1] [(gotLabel "free", 1)]
abbrev eInW : List Exp := [into "free" 5818 [] [(.r15, .var 20), (.r13, .var 38), (.rbp, .var 25), (.r14, .var 26), (.r12, .var 27), (.rdi, .var 24)] [] []]
/-- The claim's words. -/
abbrev cClaim : Cut2 := tm 5818 5841 [(.r15, .var 20), (.r13, .var 38), (.rbp, .var 25), (.r14, .var 26), (.r12, .var 27)]
  [fw 72 (.var 21), fw 136 (.var 22), fw 88 (.var 23), fw 232 (.var 24), fw 144 (.var 28), fw 192 (.var 36), fw 200 (.var 37), fw 1344 (.lit 128), ⟨1, 0, 8, .label "free"⟩] [(18, 8)] [1] [(gotLabel "free", 1)] [] [192]
abbrev eClaim : List Exp := [into "free" 5841 [] [(.rdi, .var 20)]
  [fw 1712 (.var 21), fw 1720 (.var 22), fw 1728 (.var 21), fw 1736 (.var 23), fw 1744 (.var 24), fw 1752 (.var 28), fw 1760 (.var 25), fw 1768 (.var 26), fw 1776 (.var 27), fw 1784 (.var 36), fw 1792 (.var 37), fw 1800 (.var 38)] [(464, 480), (1712, 1808)]]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
