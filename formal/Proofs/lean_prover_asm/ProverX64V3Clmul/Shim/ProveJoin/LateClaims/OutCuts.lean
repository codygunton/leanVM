module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.DrawCuts
import ProverAsm.Heavy

/-!
# The output claim's point and weights: the templates of the walks

5585 to 5697: the copy of the KECCAK table's point (136 and 72 of the frame), the table's first 36 elements in a new block, and `weights_of` them, whose `Vec` is then at 88, 232 and R14. R15 is the table of the seven challenges, R12 the KECCAK table's values.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

def outCuts : List Nat := [5613, 5618, 5622, 5628, 5701]

abbrev rustAllocL : Label := "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc"
abbrev weightsL : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak10weights_of"
abbrev outWinL : Label := "_RNvNtCs2L9M1WNSt1a_8verifier6keccak19output_word_windows"

/-- `24 n`, as the code has it. -/
abbrev by24 (v : Sym) : Sym := ad (ml v 8) (ml (ml v 8) 2)

/-- The KECCAK table's claim, in region 1, the array of the six. -/
abbrev cPt : Cut2 := tm 5585 5611 [(.rbx, .ptr 1 0)] [fw 1352 (.var 20), fw 1360 (.lit 128), ⟨1, 248, 8, .var 21⟩, ⟨1, 256, 8, .var 22⟩, ⟨1, 272, 8, .var 23⟩, ⟨1, 280, 8, .lit 137⟩] [(18, 288)] [1]
abbrev ptR : List (Reg64 × Sym) := [(.r15, .var 20), (.r12, .var 23), (.rbp, .var 22)]
abbrev ePt : List Exp := [here 5622 [(isZ (.var 22), true)] ptR [fw 136 (.lit 8)] [(136, 144)],
  into rustAllocL 5611 [(isZ (.var 22), false)] (ptR ++ [(.r14, .var 21), (.rbx, by24 (.var 22)), (.rdi, by24 (.var 22)), (.rsi, .lit 8)]) [] [(136, 144)]]
/-- The point's new buffer: null, or the copy. -/
abbrev cPtN : Cut2 := tm 5611 7945 (ptR ++ [(.rax, .var 18), (.r14, .var 21), (.rbx, .var 24)]) []
abbrev ePtN : List Exp := [into handleL 7945 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [], here 5613 [(isZ (.var 18), false)] (ptR ++ [(.rax, .var 18), (.r14, .var 21), (.rbx, .var 24)]) [] []]
abbrev cPtM : Cut2 := tm 5613 5618 (ptR ++ [(.rax, .var 18), (.r14, .var 21), (.rbx, .var 24)]) [⟨1, 0, 8, .label "memcpy"⟩] [(25, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev ePtM : List Exp := [into "memcpy" 5618 [] (ptR ++ [(.rdi, .var 18), (.rsi, .var 21), (.rdx, .var 24)]) [fw 136 (.var 18)] [(136, 144)]]
abbrev cPtJ : Cut2 := tm 5618 0 ptR []
abbrev ePtJ : List Exp := [here 5622 [] ptR [] []]
/-- A block for 36 weights. -/
abbrev cW36 : Cut2 := tm 5622 5625 ptR [⟨1, 0, 8, .label "malloc"⟩] [(18, 8)] [1] [(gotLabel "malloc", 1)]
abbrev eW36 : List Exp := [into "malloc" 5625 [] (ptR ++ [(.rdi, .lit 864)]) [] []]
abbrev cW36N : Cut2 := tm 5625 7929 (ptR ++ [(.rax, .var 18)]) []
abbrev eW36N : List Exp := [into handleL 7929 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [(72, 80)], here 5628 [(isZ (.var 18), false)] [(.r15, .var 20), (.r12, .var 23), (.rax, .var 18)] [fw 72 (.var 22)] [(72, 80)]]
/-- `n` words from `o`, copied from region 2 to region 1. -/
abbrev copies (o o' : Nat) : Nat → List Write
  | 0 => []
  | n + 1 => ⟨1, o, 8, .load 2 o' 8⟩ :: copies (o + 8) (o' + 8) n
/-- The copy, and `weights_of`. -/
abbrev cCopy : Cut2 := tm 5628 5690 [(.rax, .ptr 1 0), (.r15, .ptr 2 0), (.r12, .var 23)] [] [(18, 864), (19, 3072)] [2]
abbrev eCopy : List Exp := [⟨.call weightsL 5690, 0, [], [(.r15, .ptr 2 0), (.r12, .var 23), (.rbx, .ptr 1 0), (.rdi, fp 480), (.rsi, .label outWinL), (.rdx, .ptr 1 0), (.rcx, .lit 36), (.r8, .lit 1600)], copies 0 0 108, [(0, 0, 8), (1, 0, 864)], []⟩]
/-- Its `Vec` at 480 goes to 88, 232 and R14, and the block of the 36 is freed. -/
abbrev cOutW : Cut2 := tm 5690 5697 [(.r15, .var 20), (.r12, .var 23), (.rbx, .var 24)] (fws 480 25 3 ++ [⟨1, 0, 8, .label "free"⟩]) [(18, 8)] [1] [(gotLabel "free", 1)]
abbrev eOutW : List Exp := [into "free" 5697 [] [(.r15, .var 20), (.r12, .var 23), (.r14, .var 27), (.rdi, .var 24)] [fw 88 (.var 25), fw 232 (.var 26)] [(88, 96), (232, 240)]]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
