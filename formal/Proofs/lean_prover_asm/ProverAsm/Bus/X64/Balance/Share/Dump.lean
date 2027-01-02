module
public import ProverAsm.Bus.X64.Balance.Share.Walks
public meta import ProverAsm.Bus.X64.Balance.Share.Walks
public meta import Elf.X64.Sym.Walk
namespace ProverAsm.Bus.X64.Balance.Share
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open Lean
meta def sh {α : Type} [Repr α] (x : α) (n : Nat) : String := ((repr x).pretty 100000 |>.take n).toString
public meta def dump (n : String) (A : Cut2) : IO Unit := do
  match run code Share.jt Share.cuts A.i A.S with
  | none => IO.println s!"DUMP {n}: none"
  | some lv =>
    let mut i := 0
    for lf in lv do
      IO.println s!"DUMP {n}.{i} stop={repr lf.stop}"
      IO.println s!"DUMP {n}.{i} conds={sh lf.conds 900}"
      IO.println s!"DUMP {n}.{i} mem={lf.S.mem.map fun w => (w.r, w.off, w.n, sh w.v 260)}"
      IO.println s!"DUMP {n}.{i} regs={lf.S.regs.map fun o => match o with | none => "-" | some v => sh v 230}"
      i := i + 1
#eval dump "A" (atA)
#eval dump "T0" (atT0)
#eval dump "T" (atT)
#eval dump "E" (atE)
#eval dump "K" (atX 5998 6002)
end ProverAsm.Bus.X64.Balance.Share
