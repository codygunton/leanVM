import ProverAsm.Wave0.Disc.Root
import Lean.Util.CollectAxioms

/-!
# Receipt: coverage and axioms of the search's proof

An error if one theorem of its modules uses more than Lean's three axioms, or if a function's scan is missing. The statements
are printed for the reader.
-/

open Lean Elab Command Wave0.Disc in
run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut scans := 0
  for (nm, i) in env.constants.map₁.toList do
    let some m := env.getModuleIdxFor? nm | continue
    unless (`ProverAsm.Wave0.Disc).isPrefixOf env.header.moduleNames[m]! do continue
    unless i matches .thmInfo _ do continue
    n := n + 1
    for a in (← liftCoreM (collectAxioms nm)) do
      unless std.contains a do throwError "{nm} uses {a}"
  for k in List.range 718 do
    if env.contains (`Wave0.Disc.ScG ++ Name.mkSimple s!"sc_{k}") then scans := scans + 1
  unless scans == 718 do throwError "scans: {scans} of 718"
  logInfo m!"theorems of the search modules: {n}, all with propext, Classical.choice, Quot.sound at most"
  logInfo m!"scanned functions: {scans} of 718"
  for nm in [``search, ``found_of_verify, ``scs_all, ``syms_ok0, ``gots0, ``refs0, ``found0, ``search0, ``checkLinked0, ``p02_0] do
    logInfo m!"{nm}: {(← liftCoreM (collectAxioms nm)).toList}"

#check @Wave0.Disc.search0
#check @Wave0.Disc.checkLinked0
#check @Wave0.Disc.p02_0
#print Wave0.Host.P02
