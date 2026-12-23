module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public meta import ProverAsm.Bus.X64.Products.Closure.KitAbs
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

meta def lcuts : List Nat := [107, 258, 289, 439, 451, 455, 463]

meta def sig (c : Cut2) (B : Cut2) (n : Nat) (f : Nat) : String :=
  match run code jt lcuts c.i c.S with
  | some lv => match lv[n]? with
    | some lf => s!"{repr lf.stop} {repr lf.conds} {repr ((σAt lf.S B f).filter fun q => q.1 < 100 || (q.1 ≥ 300 && q.1 < 400 && q.2 != .var q.1))}"
    | none => "no leaf"
  | none => "none"

#eval IO.println (sig sn gp 0 32)
#eval IO.println (sig sn gi 1 32)
#eval IO.println (sig bt bk 0 32)
#eval IO.println (sig bk k0 1 32)
#eval IO.println (sig pc bt 0 32)

end ProverAsm.Bus.X64.Products.VMessage
