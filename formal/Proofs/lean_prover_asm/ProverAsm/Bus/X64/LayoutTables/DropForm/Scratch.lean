module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Walks
public meta import ProverAsm.Bus.X64.LayoutTables.DropForm.Walks

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.LayoutTables.DropForm
open ProverX64V3Clmul.Verifier.LayoutFormForm

#eval (run code (jumpTable code) cuts entry.i entry.S).map fun lv => lv.map fun lf => (repr lf.conds, repr lf.S.mem, repr lf.stop)
#eval (run code (jumpTable code) cuts nz.i nz.S).map fun lv => lv.map fun lf => (repr lf.conds, repr lf.S.mem)
#eval (run code (jumpTable code) cuts back.i back.S).map fun lv => lv.map fun lf => (repr lf.conds, repr lf.S.mem, repr lf.stop)
#eval (run code (jumpTable code) cuts ks.i ks.S).map fun lv => lv.map fun lf => (repr lf.conds, repr lf.S.mem, repr (lf.S.reg .rdi))
#eval (run code (jumpTable code) cuts top.i top.S).map fun lv => lv.map fun lf => (repr lf.S.mem, repr (lf.S.reg .rdi), repr (lf.S.reg .rsi))
