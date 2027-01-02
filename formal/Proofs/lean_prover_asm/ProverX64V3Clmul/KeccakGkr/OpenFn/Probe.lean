import ProverX64V3Clmul.KeccakGkr.OpenFn.Prologue
namespace ProverX64V3Clmul.KeccakGkr.OpenFn
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenOpen
partial def ss : Sym → String
  | .lit n => s!"{n}" | .var n => s!"v{n}" | .reg r => s!"{repr r}".replace "NativeRustcX64.Reg64." "" |>.replace "Reg64." ""
  | .ptr r o => s!"p{r}+{o}" | .bin o w a b => s!"({(repr o).pretty.replace "NativeRustcX64.Sym.BinOp." ""}{(repr w).pretty.replace "NativeRustcX64.Width." ""} {ss a} {ss b})" | .un o w a => s!"[{(repr o).pretty.replace "NativeRustcX64.Sym." ""} {(repr w).pretty} {ss a}]" | x => (repr x).pretty
partial def sb : SBool → String
  | .cmp o w a b => s!"<{(repr o).pretty} {(repr w).pretty} {ss a} {ss b}>" | .not b => s!"!{sb b}" | .or a b => s!"({sb a} | {sb b})" | .and a b => s!"({sb a} & {sb b})" | x => (repr x).pretty
def sh (x : Option (List Leaf)) (rs : List Reg64) := x.map (·.map fun lf => ((repr lf.stop).pretty, rs.map (fun r => (lf.S.reg r).map ss), (lf.S.mem.map fun w => (w.r,w.off,w.n,ss w.v)), lf.conds.map fun c => (sb c.1, c.2)))
def G : List Write := [⟨0,64,8,.lit 4⟩,⟨0,56,8,.var 2⟩]
#eval sh (run code jumpTargets [280,368] 317 (gS0 [8] [] [(.r12,.var 0),(.r8,.var 2),(.rbp,.var 3)] [⟨0,64,8,.var 1⟩,⟨0,56,8,.var 2⟩] [(.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 0) (.lit 8)),1,0),(.bin .add .W64 (.bin .mul .W64 (.var 0) (.lit 8)) (.var 2),1,0)])) [.r12,.r8,.r14]
#eval sh (run code jumpTargets [280,368] 337 (gS0 [8] [] [(.r12,.var 0),(.rax,.var 2),(.rbp,.var 3)] [⟨0,32,8,.var 1⟩] [(.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 0) (.lit 8)),1,0),(.bin .add .W64 (.bin .mul .W64 (.var 0) (.lit 8)) (.var 2),1,0)])) [.r12,.r8,.r14,.r9,.r11,.r10]
#eval sh (run code jumpTargets [368] 310 (gS0 [] [] [(.rbp,.lit 64)] [⟨0,64,8,.var 1⟩,⟨0,56,8,.var 2⟩])) [.r12]
#eval sh (run code jumpTargets [280,368] 253 (gS0 [8] [1] [] [] [(.label "malloc@GOTPCREL",1,0)])) [.rdi]
