import ProverAsm.Wave0.Cert.Root
import Lean.Util.CollectAxioms

/-!
# Receipt: coverage and axioms, on the tree that this module is compiled with

An error if one theorem of the certificate modules uses more than Lean's three axioms, if a function's certificate or link is
missing, or if a named result is missing.
-/

open Lean Elab Command Wave0.Cert in
run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (nm, i) in env.constants.map₁.toList do
    let some m := env.getModuleIdxFor? nm | continue
    let mod := env.header.moduleNames[m]!
    unless (`ProverAsm.Wave0.Cert).isPrefixOf mod do continue
    unless i matches .thmInfo _ do continue
    n := n + 1
    for a in (← liftCoreM (collectAxioms nm)) do
      unless std.contains a do throwError "{nm} uses {a}"
  let have? (s : String) := env.contains (`Wave0.Cert.FnG ++ Name.mkSimple s)
  let fns := (List.range 718).filter fun k => have? s!"fn_{k}" && have? s!"lk_{k}" && have? s!"tl_{k}"
  unless fns.length == 718 do throwError "functions: {fns.length} of 718"
  let pieces := (List.range 718).map fun k => ((List.range 100).filter fun j => have? s!"p_{k}_{j}").length
  logInfo m!"theorems of the certificate modules: {n}, all with propext, Classical.choice, Quot.sound at most"
  logInfo m!"functions: 718 of 718, in {pieces.sum} pieces"
  for nm in [``parse0, ``sym0_key, ``dyn0_key, ``img0, ``ae0_eq, ``xt0_ok, ``ro_facts, ``rel_facts, ``da_facts, ``blk_all,
      ``table_ok, ``raw_chain, ``structural0, ``header0, ``plt0Ok, ``code0Ok, ``ext0Ok, ``got0Ok, ``bytes0, ``tls0, ``rodata0Ok,
      ``relroPlace0, ``base0, ``dataAlign0, ``static0, ``low31_0, ``verify0, ``image0, ``p02Check0, ``p02P0, ``Proposed.P02_iff,
      ``Proposed.P02P_of_P02, ``Proposed.P03P_of_P03, ``Proposed.P03P_of_checks, ``Proposed.P03P_of_runs] do
    logInfo m!"{nm}: {(← liftCoreM (collectAxioms nm)).toList}"
