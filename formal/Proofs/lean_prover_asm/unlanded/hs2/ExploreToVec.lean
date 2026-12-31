module

public import ProverAsm.Runtime.X64.Topology.Str.ToVecWalks
public meta import ProverAsm.Runtime.X64.Topology.Str.ToVecWalks
public meta import Lean.Elab.Command

/-! Exploration only (not committed, TopoIngest): the leaves of `to_vec`'s walks. -/

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo.ToVec ProverX64V3Clmul.Runtime.ToVecU8

#eval IO.println (repr ((run code jumpTargets [] 0 (cut [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])).map fun lv => lv.map fun lf => (lf.conds, lf.S.regs, lf.S.mem, lf.stop)))
#eval IO.println (repr ((run code jumpTargets [35] 14 (cut body)).map fun lv => lv.map fun lf => (lf.conds, lf.S.regs, lf.S.mem, lf.stop)))
#eval IO.println (repr ((run code jumpTargets [] 22 (cut body)).map fun lv => lv.map fun lf => (lf.conds, lf.S.regs, lf.S.mem, lf.stop)))
