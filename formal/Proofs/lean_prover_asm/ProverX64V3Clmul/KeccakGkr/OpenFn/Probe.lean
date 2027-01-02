import ProverX64V3Clmul.KeccakGkr.OpenFn.Prologue
namespace ProverX64V3Clmul.KeccakGkr.OpenFn
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenOpen
partial def ss : Sym → String
  | .lit n => s!"{n}" | .var n => s!"v{n}" | .reg r => s!"{repr r}".replace "NativeRustcX64.Reg64." "" |>.replace "Reg64." ""
  | .ptr r o => s!"p{r}+{o}" | .bin o w a b => s!"({(repr o).pretty.replace "NativeRustcX64.Sym.BinOp." ""}{(repr w).pretty.replace "NativeRustcX64.Width." ""} {ss a} {ss b})" | .un o w a => s!"[{(repr o).pretty.replace "NativeRustcX64.Sym." ""} {(repr w).pretty} {ss a}]" | x => (repr x).pretty
partial def sb : SBool → String
  | .cmp o w a b => s!"<{(repr o).pretty} {(repr w).pretty} {ss a} {ss b}>" | .not b => s!"!{sb b}" | x => (repr x).pretty
def sh (x : Option (List Leaf)) (rs : List Reg64) := x.map (·.map fun lf => ((repr lf.stop).pretty, rs.map (fun r => (lf.S.reg r).map ss), (lf.S.mem.map fun w => (w.r,w.off,w.n,ss w.v)), lf.conds.map fun c => (sb c.1, c.2)))
def P6 : List Write := [⟨1,0,8,.var 2⟩,⟨1,8,8,.var 3⟩,⟨1,16,8,.var 4⟩,⟨1,24,8,.var 5⟩,⟨1,32,8,.var 6⟩,⟨1,40,8,.var 7⟩]
#eval sh (run code jumpTargets [79,93,250] 79 (gS0 [48] [1] [(.rcx,.var 0),(.rdx,.var 1)] P6 [(.bin .add .W64 (.var 0) (.var 1),1,40)])) [.rcx,.rdx]
#eval sh (run code jumpTargets [297,310,317] 297 (gS0 [48] [1] [(.rcx,.var 0),(.rdx,.var 1)] P6 [(.bin .add .W64 (.var 0) (.var 1),1,40)])) [.rcx,.rdx]
#eval sh (run code jumpTargets [73,79,100,250] 73 (gS0 [] [] [(.r14,.var 0),(.rax,.lit 65)] [])) [.rbp,.rdx]
#eval sh (run code jumpTargets [73,100] 93 (gS0 [8,8,8] [1,2,3] [(.rcx,.var 0),(.rbp,.var 1),(.rbx,.lit 64)] [⟨2,0,8,.var 2⟩,⟨3,0,8,.var 3⟩] (argAl 1))) [.rbp,.rcx,.r14,.r13]
#eval sh (run code jumpTargets [] 250 (gS0 [] [] [] [])) [.rdi,.r13]
#eval sh (run code jumpTargets [280,363,368] 254 (gS0 [32] [] [(.rax,.ptr 1 0),(.rbp,.var 0),(.rbx,.lit 64),(.r13,.var 1)] [] [] [])) [.r9,.r11,.r14,.r10,.r8,.r12,.rax]
#eval sh (run code jumpTargets [286,271,297,310,317] 280 (gS0 [] [] [(.rbp,.var 0),(.r9,.var 1)] [] [] [])) [.rcx,.r13]
#eval sh (run code jumpTargets [297,310,317] 286 (gS0 [] [] [(.r13,.var 0),(.r15,.lit 4096)] [] [] [])) [.rdx,.rbp]
#eval sh (run code jumpTargets [286] 310 (gS0 [] [] [(.rbp,.var 0),(.rcx,.var 1),(.rbx,.lit 64)] [] [] [])) [.rcx,.r13]
