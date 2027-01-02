module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cuts
import ProverAsm.Heavy

/-!
# The eight draws and the table of the seven: the templates of the walks

5423 to 5585: a challenge at 928, for the public input; seven more in a new block of 168 bytes; `eq_table` of them, whose `Vec` is at 1344. The tag of the sponge at 960 is `0` before each draw, so the code always calls `duplex`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

def drawCuts : List Nat := [5436, 5443, 5445, 5463]

abbrev duplexL : Label := "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex"
abbrev eqTableL : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8eq_table"

/-- At a call, after writes in region 1 too. -/
abbrev intoW (l : Label) (ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (lim : List (Nat × Nat × Nat)) : Exp := ⟨.call l ret, 0, [], regs, words, (0, 0, 8) :: lim, []⟩

/-- The first draw. -/
abbrev cFirst : Cut2 := tm 5423 5436 [] [fw 960 (.lit 0)] (al := [928])
abbrev eFirst : List Exp := [into duplexL 5436 [] [(.rdi, fp 928), (.rsi, fp 960)] [fw 960 (.lit 0)] [(960, 968)]]
/-- The tables' claims are six: a block for seven challenges. -/
abbrev cSix : Cut2 := tm 5436 5443 [] [fw 832 (.lit 6), fw 824 (.var 18), ⟨1, 0, 8, .label "malloc"⟩] [(19, 8)] [1] [(gotLabel "malloc", 1)]
abbrev eSix : List Exp := [into "malloc" 5443 [] [(.rbx, .var 18), (.rdi, .lit 168)] [] []]
/-- Is the block null? -/
abbrev cNull : Cut2 := tm 5443 7924 [(.rax, .var 18), (.rbx, .var 19)] []
abbrev eNull : List Exp := [into handleL 7924 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [], here 5445 [(isZ (.var 18), false)] [(.rax, .var 18), (.rbx, .var 19)] [] []]
abbrev cBlock : Cut2 := tm 5445 5463 [(.rax, .var 18), (.rbx, .var 19)] [fw 960 (.lit 0)] (al := [480])
abbrev keepD (v : Sym) : List (Reg64 × Sym) := [(.r15, v), (.rbx, .var 19), (.r14, fp 968)]
abbrev eBlock : List Exp := [into duplexL 5463 [] (keepD (.var 18) ++ [(.rdi, fp 480), (.rsi, fp 960)]) [fw 960 (.lit 0)] [(960, 968)]]

/-- The return of the draw with the number `i` of the seven. -/
abbrev drawRet (i : Nat) : Nat := if i < 6 then 5463 + 19 * i else 5574

/-- After the draw `i`: it is stored, and the next one is called. -/
abbrev cDraw (i : Nat) : Cut2 := tm (drawRet i) (drawRet (i + 1)) (keepD (.ptr 1 0)) (fws 480 20 3 ++ [fw 960 (.lit 0)]) [(18, 168)] (al := [480])
abbrev eDraw (i : Nat) : List Exp := [intoW duplexL (drawRet (i + 1)) (keepD (.ptr 1 0) ++ [(.rdi, fp 480), (.rsi, fp 960)]) (rws 1 (24 * i) 20 3 ++ [fw 960 (.lit 0)]) [(0, 968, 976), (1, 24 * i, 24 * i + 24)]]
/-- The last one, and the table. -/
abbrev cTable : Cut2 := tm 5574 5583 [(.r15, .ptr 1 0), (.rbx, .var 19)] (fws 480 20 3) [(18, 168)] (al := [480])
abbrev eTable : List Exp := [intoW eqTableL 5583 [(.r15, .ptr 1 0), (.rbx, .var 19), (.rdi, fp 1344), (.rsi, .ptr 1 0), (.rdx, .lit 7)] (rws 1 144 20 3) [(1, 144, 168)]]
abbrev cFreeD : Cut2 := tm 5583 5585 [(.r15, .var 18), (.rbx, .var 19)] [⟨1, 0, 8, .label "free"⟩] [(20, 8)] [1] [(gotLabel "free", 1)]
abbrev eFreeD : List Exp := [into "free" 5585 [] [(.rdi, .var 18), (.rbx, .var 19)] [] []]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
