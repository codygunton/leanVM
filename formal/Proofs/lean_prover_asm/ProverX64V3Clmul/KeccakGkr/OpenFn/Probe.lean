import ProverX64V3Clmul.KeccakGkr.OpenFn.ScanPush
namespace ProverX64V3Clmul.KeccakGkr.OpenFn
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenOpen
partial def ss : Sym → String
  | .lit n => s!"{n}" | .var n => s!"v{n}" | .reg r => s!"{repr r}".replace "NativeRustcX64.Reg64." "" |>.replace "Reg64." ""
  | .ptr r o => s!"p{r}+{o}" | .bin o w a b => s!"({(repr o).pretty.replace "NativeRustcX64.Sym.BinOp." ""}{(repr w).pretty.replace "NativeRustcX64.Width." ""} {ss a} {ss b})" | .un o w a => s!"[{(repr o).pretty.replace "NativeRustcX64.Sym." ""} {(repr w).pretty} {ss a}]" | x => (repr x).pretty
partial def sb : SBool → String
  | .cmp o w a b => s!"<{(repr o).pretty} {(repr w).pretty} {ss a} {ss b}>" | .not b => s!"!{sb b}" | .or a b => s!"({sb a} | {sb b})" | .and a b => s!"({sb a} & {sb b})" | x => (repr x).pretty
def sh (x : Option (List Leaf)) (rs : List Reg64) := x.map (·.map fun lf => ((repr lf.stop).pretty, rs.map (fun r => (lf.S.reg r).map ss), (lf.S.mem.map fun w => (w.r,w.off,w.n,ss w.v)), lf.conds.map fun c => (sb c.1, c.2)))
#eval sh (run code jumpTargets [] 338 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] [])) [.rdi]
#eval (callsIn code 0 code.length).filter fun x => x.2 == some "realloc@GOTPCREL"
