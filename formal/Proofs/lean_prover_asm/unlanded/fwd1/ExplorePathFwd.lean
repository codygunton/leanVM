module

public import ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks
public import ProverAsm.Runtime.X64.Topology.PathFwd.EqWalks
public import ProverAsm.Runtime.X64.Topology.PathFwd.StartsWithWalks
public import ProverAsm.Runtime.X64.Topology.PathFwd.StripPrefixWalks
public meta import ProverAsm.Runtime.X64.Topology.PathFwd.NextWalks
public meta import ProverAsm.Runtime.X64.Topology.PathFwd.EqWalks
public meta import ProverAsm.Runtime.X64.Topology.PathFwd.StartsWithWalks
public meta import ProverAsm.Runtime.X64.Topology.PathFwd.StripPrefixWalks
public meta import Lean.Elab.Command

/-! Exploration only (not committed, TopoP2): the statements of the walks and their states. -/

open ProverAsm.Runtime.Topo

run_cmd do
  let env ← Lean.getEnv
  for ns in [`PathNext, `ComponentEq, `StartsWith, `StripPrefix] do
    let pre := `ProverAsm.Runtime.Topo ++ ns
    for w in [`wE11, `wE21, `wE10, `wE20, `w38, `w44, `w63, `w63a, `w63b, `w82, `w105, `w119, `w150, `w150a, `w150b, `w170,
        `w132, `w132a, `w132b, `wEntry, `wBack, `wE00, `wE01, `w25, `w61, `w64, `w81a, `w81b, `w65, `w68, `w86a, `w86b, `w143] do
      if env.contains (pre ++ w) then
        Lean.logInfo m!"{pre ++ w}\n{(env.find? (pre ++ w)).get!.type}"
