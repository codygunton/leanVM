module
public meta import ProverAsm.Bus.X64.Products.Dump.P
import all ProverAsm.Bus.X64.Products.Dump.P
public meta import ProverAsm.Bus.X64.Products.Round.LastCuts
namespace ProverAsm.Bus.X64.Products.Round.Last
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Contract.Prove.Cut
#eval show IO Unit from do
  sh "block" cuts (atBlock 0)
#eval show IO Unit from do
  match run code jumpTargets cuts (odd 0).i (odd 0).S with
  | some [lf] => do
    IO.println s!"{oddOk 0 lf} {oddOk.PathLeaf' lf.S} {(List.range 12).map fun i => (hasWord (odd 0) lf.S 2 (8 * i) (memW lf.S i), FoldWord.foldOk (memW lf.S i) (25 + i) (i % 3) (fun m ↦ .var (22 + m)) (oneD (i / 3)))}"
    IO.println s!"{(lf.S.reg .rbx).map sm} {(lf.S.reg .r12).map sm}{(lf.S.reg .rsp).map sm}"
  | _ => IO.println "other"
end ProverAsm.Bus.X64.Products.Round.Last
