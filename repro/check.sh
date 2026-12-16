#!/usr/bin/env bash
# Runs Expand.expandProgram (verdict) and expandProgramN (callees of main) on each PR942 program, one Lean process each (timeout 120s).
cd "$(dirname "$0")/../formal/Proofs/lean_vm" || exit 1
cp ../../../repro/PR942Programs.lean tests/LeanVMTests/Guest/PR942Programs.lean
trap "rm -f tests/LeanVMTests/Guest/PR942Programs.lean" EXIT
lake build LeanVMTests.Guest.PR942Programs >/dev/null || exit 1
for p in $(grep -o '^def prog_[a-z0-9_]*' tests/LeanVMTests/Guest/PR942Programs.lean | cut -c5-); do
  f=$(mktemp --suffix=.lean)
  cat > "$f" <<LEAN
import LeanVM.Guest.Expand
import LeanVMTests.Guest.PR942Programs
open LeanVM.Guest.Expand LeanVMTests.Guest.PR942Programs
mutual
def callsS (g : String) : NStmt → Bool
  | .call f _ _ => f == g
  | .callIf _ f _ => f == g
  | .dispatch _ fs _ _ => fs.contains g
  | .ite _ z n => callsL g z || callsL g n
  | .match_ _ arms => callsA g arms
  | _ => false
def callsL (g : String) : List NStmt → Bool
  | [] => false
  | s :: ss => callsS g s || callsL g ss
def callsA (g : String) : List (List NStmt) → Bool
  | [] => false
  | a :: as => callsL g a || callsA g as
end
def mainCallsOne (fs : List NFn) : Bool := fs.any fun (f : NFn) => f.name == "main" && callsL "one" f.body
#eval match expandProgram $p.program, expandProgramN $p.program with
  | .ok _, .ok fs => s!"$p: accepted; functions {fs.map NFn.name}; main calls one: {mainCallsOne fs}"
  | .error e, _ => s!"$p: rejected: {e}"
  | .ok _, .error e => s!"$p: inconsistent: {e}"
LEAN
  timeout 120 lake env lean "$f" 2>&1 || { r=$?; echo "$p: exit $r (124 = timeout after 120s)"; }
  rm -f "$f"
done
