module
public import ProverAsm.Bus.X64.LeafFns.Form.Cuts
public meta import ProverAsm.Bus.X64.LeafFns.Form.Cuts
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafAccumulateForm
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafAccumulateForm
namespace ProverAsm.Bus.X64.LeafFns.Form
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Bus.LeafAccumulateForm
public meta def sh (x : String) : String := " ".intercalate (((((x.replace "NativeRustcX64.Sym." "").replace "Width." "").replace "NativeRustcX64.BinOp." "").replace "NativeRustcX64." "").split (fun c => c == ' ' || c == '\n') |>.toList.map (·.toString) |>.filter (· ≠ ""))
public meta def dbg (cuts : List Nat) (A : Cut2) : IO Unit := do
  IO.println s!"######## {A.i}"
  match run code (jumpTable code) cuts A.i A.S with
  | some lv => for lf in lv do
    IO.println s!"=== {(sh (toString (repr lf.stop)))}"
    for q in lf.conds do IO.println s!"  cond {q.2} {sh (toString (repr q.1))}"
    for r in allRegs do match lf.S.reg r with
      | some (.reg _) => pure ()
      | some v => IO.println s!"  {(toString (repr r)).drop 6} {sh (toString (repr v))}"
      | none => pure ()
    for v in lf.S.vregs do IO.println s!"  v {sh (toString (repr v))}"
    for w in lf.S.mem do IO.println s!"  mem {w.r} {w.off} {w.n} {sh (toString (repr w.v))}"
  | _ => IO.println "no"
#eval dbg cuts (arm 0 0)
#eval dbg cuts (armO 1)
#eval dbg cuts (armA 1)
#eval dbg cuts (armA 2)
#eval dbg cuts (arm 3 181)
#eval dbg cuts (arm 6 0)
#eval dbg cuts (head)
#eval dbg cuts (next)
#eval dbg cuts (grown)
#eval dbg cuts (app)
#eval dbg cuts (appA)
#eval dbg cuts (done 1)
end ProverAsm.Bus.X64.LeafFns.Form
