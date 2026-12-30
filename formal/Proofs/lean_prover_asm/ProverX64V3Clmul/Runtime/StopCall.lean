module

import ProverX64V3Clmul.Runtime.DfRun
public import Elf.X64.Sym.Walk
public import Elf.X64.Frame
public import Bridge.ProverAsm.Statement.Runtime.Basic
public import Elf.X64.Sym.Cfg.Rt

/-!
# A walk's leaves with the direction flag

`walk_df`: a walk's leaves, the direction flag kept. A call of a stop entry from a
walk's cut is `Elf.X64.Sym.Cfg.Rt`'s `stop_call`, from `stopS`.
-/

namespace ProverX64V3Clmul

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

public section

variable [Host] {k : Nat} {code : List Directive}

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_df {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  walk_keeps_df hp hw hwf hret hpc hm

end

end ProverX64V3Clmul
