module

public import ProverAsm.Runtime.X64.Topology.Str.MemchrWalks
public import ProverAsm.Runtime.X64.Topology.Str.TrimWalks
public import ProverAsm.Runtime.X64.Topology.Read.FinishGrowWalks
public import ProverAsm.Runtime.X64.Topology.Read.ReserveWalks
public meta import Lean.Elab.Command

/-! Exploration only (not committed, TopoP3): the statements of the walks. -/

run_cmd do
  let env ← Lean.getEnv
  for (ns, ws) in [(`Memchr, [`wEntry, `w33, `w16, `w42, `w53, `w63]),
      (`Trim, [`wEntry, `w19, `w22a, `w22b, `w22c, `w22d, `w65, `w107, `w120, `w123a, `w123b, `w123c, `w123d, `w166, `w194, `w197]),
      (`FinishGrow, [`wEntry, `w79, `w88]), (`Reserve, [`wEntry, `w26])] do
    let pre := `ProverAsm.Runtime.Topo ++ ns
    for w in ws do
      if env.contains (pre ++ w) then
        Lean.logInfo m!"{pre ++ w}\n{(env.find? (pre ++ w)).get!.type}"
