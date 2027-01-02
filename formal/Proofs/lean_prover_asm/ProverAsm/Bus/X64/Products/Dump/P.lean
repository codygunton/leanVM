module
public import ProverAsm.Bus.X64.Products.Round.LastCuts
public meta import ProverAsm.Bus.X64.Products.Round.LastCuts
import all ProverAsm.Bus.X64.Products.Round.LastCuts
namespace ProverAsm.Bus.X64.Products.Round.Last
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
meta def lst {α : Type} [Repr α] (x : α) : String := ((repr x).pretty.splitOn "." |>.getLast!)
mutual
meta partial def sm (s : Sym) : String := match s with
 | .var i => s!"v{i}" | .lit n => s!"{n}" | .reg r => lst r | .ptr r o => s!"&{r}+{o}" | .bin op w a b => s!"({lst op}{if w matches .W64 then "" else lst w} {sm a} {sm b})" | .un op w a => s!"({lst op}{lst w} {sm a})" | .ite c a b => s!"(ite {sb c} {sm a} {sm b})" | x => s!"{((repr x).pretty.replace "\n" " ").take 200}"
meta partial def sb (s : SBool) : String := match s with
 | .cmp o w a b => s!"[{lst o}{if w matches .W64 then "" else lst w} {sm a} {sm b}]" | .not a => s!"!{sb a}" | .and a b => s!"({sb a} && {sb b})" | .or a b => s!"({sb a} || {sb b})" | x => s!"{((repr x).pretty.replace "\n" " ").take 200}"
end
meta def R8 : List Reg64 := [.rax,.rcx,.rdx,.rbx,.rsp,.rbp,.rsi,.rdi,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15]
meta def sh (n : String) (cs : List Nat) (A : Cut2) : IO Unit := do
  IO.println s!"######## {n} from {A.i}"
  match NativeRustcX64.Sym.run code jumpTargets cs A.i A.S with
  | none => IO.println "none"
  | some l => for lf in l do
    IO.println s!"=== {((repr lf.stop).pretty.replace "NativeRustcX64.Sym." "").take 120} conds {lf.conds.map fun c ↦ (sb c.1, c.2)}"
    IO.println ("  " ++ String.intercalate " | " (R8.filterMap fun r ↦ let s := ((lf.S.reg r).map sm).getD "-"; if s == lst r || s == "-" then none else some s!"{lst r}={s}"))
    IO.println ("  " ++ String.intercalate "; " (lf.S.mem.map fun (w : Write) ↦ s!"{if w.r = 0 then "" else s!"R{w.r}+"}{if w.r = 0 then (w.off : Int) - 8 else (w.off : Int)}{if w.n = 8 then "" else s!"/{w.n}"}={sm w.v}"))
end ProverAsm.Bus.X64.Products.Round.Last
