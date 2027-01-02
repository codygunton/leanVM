#!/usr/bin/env bash
# Tests `escape-scan.py` on small files: each file below but the clean ones holds a proof escape in a
# layout that a search of the lines alone, or a lexer unlike Lean's, does not see.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$work" init -q

case_() { at "$1.lean" "$2"; }
# `at PATH EXPECTED`: the file at PATH in the work tree, for `ALLOWED`, which names files by their path.
at() {
  local name=$1 expected=$2 actual=0
  mkdir -p "$(dirname "$work/$name")"
  cat > "$work/$name"
  git -C "$work" add -A -f
  python3 -I "$here/escape-scan.py" "$work/$name" > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

case_ clean 0 <<'LEAN'
/-- sorry in a docstring -/
-- sorry in a line comment
/- sorry /- nested -/ axiom -/
theorem t : True := trivial
@[csimp] theorem u : @f = @g := rfl
LEAN
case_ plain 1 <<'LEAN'
theorem x : False := by native_decide
LEAN
# The kernel-skipping words are searched in the raw text, comments and strings included: no lexer
# of Lean's tokens can be fooled into hiding them.
case_ comment_native 1 <<'LEAN'
-- native_decide
theorem t : True := trivial
LEAN
case_ user_token 1 <<'LEAN'
macro "go--" c:command : command => `($c)
go-- set_option debug.skipKernelTC true in theorem bad : False := by native_decide
LEAN
case_ doc_token 1 <<'LEAN'
macro "run" "/-!" c:command : command => `($c)
run /-! set_option debug.skipKernelTC true in theorem bad : False := by native_decide
LEAN
case_ interpolated 1 <<'LEAN'
def a : String := s!"{ "\"" }"
def b : String := "/-"
set_option debug.skipKernelTC true in
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ bang_char 1 <<'LEAN'
def a : Bool := !'"'=='x'
def b : String := "/-"
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ bang_raw 1 <<'LEAN'
def a : Bool := !r"\"=="x"
def b : String := "/-"
theorem bad : False := by native_decide
def c : String := "-/"
LEAN
case_ attribute_bracket 1 <<'LEAN'
@[deprecated "use g [see the docs]" (since := "2026-01-01"), extern "evil_c_symbol"]
def f (x : Nat) : Nat := x
LEAN
case_ attribute_command 1 <<'LEAN'
attribute
  [extern "c"] r
LEAN
case_ bv_check 1 <<'LEAN'
theorem x (a : BitVec 8) : a = a := by bv_check "x.lrat"
LEAN
case_ decide_native_config 1 <<'LEAN'
theorem y : 1 = 1 := by decide (config := { native := true })
LEAN
case_ option_from_pieces 1 <<'LEAN'
run_cmd liftCoreM <| withOptions (·.setBool (.mkStr2 "debug" ("skipKernel" ++ "TC")) true) <| pure ()
LEAN
# `/-/- x -/` is one comment in Lean: the escape after it is code.
case_ nested_opener 1 <<'LEAN'
/-/- x -/
theorem x : False := by native_decide
LEAN
case_ nested_opener_options 1 <<'LEAN'
/-/- x -/
set_option debug.skipKernelTC true in
theorem x : False := trivial
LEAN
case_ nested_opener_closed 0 <<'LEAN'
/-/- x -/
theorem z : True := trivial
/- -/
LEAN
# `/--/` opens a doc comment that its own `-/` closes later.
case_ doc_opener 0 <<'LEAN'
/--/ sorry -/
theorem z : True := trivial
LEAN
# A `«»` name may hold `/-`, `-/` and `--`.
case_ guillemet_block 1 <<'LEAN'
def «/-» : Nat := 1
theorem x : False := by native_decide
def «-/» : Nat := 2
LEAN
case_ guillemet_line 1 <<'LEAN'
def «a--» : Nat := sorry
LEAN
case_ multiline_attribute 1 <<'LEAN'
@[noinline,
  extern "c"] def q := 1
LEAN
case_ bv_decide 1 <<'LEAN'
theorem x (a : BitVec 8) : a = a := by bv_decide
LEAN
case_ digit_glue 1 <<'LEAN'
def x := 1unsafe def y : Nat := 2
LEAN
# An option spelled from pieces: `addDecl` under it skips the kernel, and no search finds the option.
case_ pieces 1 <<'LEAN'
import Lean
open Lean Elab Command Meta
elab "prove_false" : command => do
  let key := Name.mkStr (Name.mkSimple ("deb" ++ "ug")) ("skip" ++ "Kern" ++ "elTC")
  liftCoreM <| withOptions (fun o => o.set key true) <|
    addDecl (.thmDecl { name := `oops, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
prove_false
theorem anything (p : Prop) : p := oops.elim
LEAN
# Text built at run time, parsed and elaborated as a command.
case_ parsed_text 1 <<'LEAN'
import Lean
open Lean Elab Command
elab "go" : command => do
  let src := "set_option deb" ++ "ug.skipK" ++ "ernelTC true in theorem oops : False := " ++ "True.intro"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok stx => elabCommand stx
  | .error e => throwError e
LEAN
# Each restricted word alone, so that a word dropped from `RESTRICTED` fails its case.
for word in addDecl addAndCompile addPreDefinitions withOptions modifyEnv setEnv elabCommand runParserCategory \
    evalTactic run_cmd run_elab run_meta evalExpr evalConst modifyScope setBool setOption \
    Lean.addDecl 'Lean.Elab.Command.elabCommand'; do
  case_ "restricted_${word##*.}" 1 <<LEAN
def f := $word
LEAN
done
# A restricted word as the start of a longer name, without `run_cmd`.
case_ restricted_prefix 1 <<'LEAN'
open Lean Elab Command in
elab "go" : command => elabCommandTopLevel (← `(theorem x : True := trivial))
LEAN
# A restricted word is allowed in the file `ALLOWED` names for it, at that path only, and no other word.
at formal/Proofs/lean_vm/LeanVM/KernelRfl.lean 0 <<'LEAN'
def f := withOptions (Elab.async.set · false)
LEAN
at formal/Proofs/lean_vm/LeanVM/Other/LeanVM/KernelRfl.lean 1 <<'LEAN'
def f := withOptions (Elab.async.set · false)
LEAN
at formal/Proofs/lean_vm/LeanVM/KernelRfl.lean 1 <<'LEAN'
def f := addDecl
LEAN
# `heavy_decide` is the only route to `native_decide` in `lean_prover_asm`: its file may name it, no other file of the
# package may, a model's or the tactic's test, and its file no other restricted word.
at formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean 0 <<'LEAN'
elab "heavy_decide" : tactic => do
  if proverAsm.kernelChecks.get (← getOptions) then
    evalTactic (← `(tactic| decide +kernel))
  else
    evalTactic (← `(tactic| native_decide))
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/Model/Keccak/Check.lean 1 <<'LEAN'
theorem t : (List.range 3).sum = 3 := by native_decide
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/HeavyTest.lean 1 <<'LEAN'
theorem t : (List.range 3).sum = 3 := by native_decide
LEAN
at formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean 1 <<'LEAN'
def f := addDecl
LEAN
# A pinned word: its reviewed number of uses in the file's code passes, one more is a hit, and a mention in a comment
# is not a use.
walk=formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean
at "$walk" 0 < "$here/../../$walk"
{ cat "$here/../../$walk"; printf '%s\n' '-- implemented_by' '/-- implemented_by -/' 'def g := 1'; } | at "$walk" 0
{ cat "$here/../../$walk"; echo 'def f := implemented_by'; } | at "$walk" 1
grep -qF 'beyond its 1 reviewed occurrences' "$work/$walk.out"
# A lone carriage return: Lean ends the line comment only at the newline, so `sorry` is code, while a reader with
# universal newlines ends it at the return and reads `/-` as an opener that hides `sorry`.
printf 'theorem t : 1 = 2 := by\n-- \r/-\n  sorry\n-- -/\n' | case_ lone_cr 1
grep -qF 'U+000D' "$work/lone_cr.lean.out"
# A byte that is not valid UTF-8 is a hit on its line, not a crash.
printf 'theorem t : True := trivial\n-- \377\n' | case_ bad_utf8 1
grep -qF 'bad_utf8.lean:2: not valid UTF-8' "$work/bad_utf8.lean.out"
if grep -q "^Traceback" "$work/bad_utf8.lean.out"; then exit 1; fi
# Compiled-only code by file and declaration, and the import-graph rule behind `RealRun`'s caches. The scan reads the
# tracked files of the work tree (`at` adds each one), as a project's modules.
pa=formal/Proofs/lean_prover_asm
rr=$pa/ProverX64V3Clmul/Runtime/RealRun
mkdir -p "$work/$pa"
echo 'name = "lean-prover-asm"' > "$work/$pa/lakefile.toml"
# The allowed name passes; another name in the same file, and the same name in another file, fail.
at $pa/cli/CheckHash.lean 0 <<'LEAN'
unsafe def main (args : List String) : IO UInt32 := pure 0
LEAN
at $pa/cli/Premises.lean 0 <<'LEAN'
unsafe def fetch (m : String) : IO Nat := pure 0
unsafe def run (args : List String) : IO UInt32 := pure 0
LEAN
at $pa/cli/CheckHash.lean 1 <<'LEAN'
unsafe def other (args : List String) : IO UInt32 := pure 0
LEAN
at $pa/cli/CheckHash.lean 1 <<'LEAN'
unsafe def main (args : List String) : IO UInt32 := pure 0
unsafe def mainx (args : List String) : IO UInt32 := pure 0
LEAN
at $pa/cli/Other.lean 1 <<'LEAN'
unsafe def main (args : List String) : IO UInt32 := pure 0
LEAN
at $pa/cli/CheckHash.lean 1 <<'LEAN'
@[implemented_by foo] def main := 1
LEAN
at $rr/Cache.lean 0 <<'LEAN'
/-- compiled code only (`implemented_by`) -/
@[noinline] unsafe def cached (f : Nat → Nat) (a : Nat) : Nat := f a
LEAN
at $rr/Cache.lean 1 <<'LEAN'
@[noinline] unsafe def cachedTwo (f : Nat → Nat) (a : Nat) : Nat := f a
LEAN
at $rr/Cache.lean 1 <<'LEAN'
@[implemented_by cached] def cached (f : Nat → Nat) (a : Nat) : Nat := f a
LEAN
at $rr/Code.lean 0 <<'LEAN'
unsafe def Rec.mapCached (R : Nat) : Nat := R
@[implemented_by Rec.mapCached] def Rec.labelMap (R : Nat) : Nat := R
LEAN
at $rr/Code.lean 1 <<'LEAN'
@[implemented_by Rec.mapCached] def Rec.other (R : Nat) : Nat := R
LEAN
at $rr/Code.lean 1 <<'LEAN'
unsafe def mapCached (R : Nat) : Nat := R
LEAN
at $rr/Fast.lean 0 <<'LEAN'
unsafe def tableCached (h : Nat) : Nat := h
@[implemented_by tableCached] def labelTable (h : Nat) : Nat := h
LEAN
at $rr/Fast.lean 1 <<'LEAN'
@[implemented_by tableCached] def labelTables (h : Nat) : Nat := h
LEAN
at $rr/Other.lean 1 <<'LEAN'
@[implemented_by tableCached] def labelTable (h : Nat) : Nat := h
LEAN
# Put the three cached files back as clean ones for the import cases.
for f in Cache Code Fast; do
  at $rr/$f.lean 0 <<'LEAN'
def x := 1
LEAN
done
# A module that imports a cache, directly or through others, holds no `heavy_decide`, native evaluation, `sym_walk`,
# `sym_part` or `sym_block`.
at $rr/Mid.lean 0 <<'LEAN'
module
public import ProverX64V3Clmul.Runtime.RealRun.Cache
theorem t : True := trivial
LEAN
at $pa/ProverX64V3Clmul/Runtime/Top.lean 0 <<'LEAN'
module
public import ProverX64V3Clmul.Runtime.RealRun.Mid
-- sym_walk heavy_decide in a comment
theorem t : True := trivial
LEAN
for word in sym_walk sym_part sym_block heavy_decide; do
  at $pa/ProverX64V3Clmul/Runtime/Top.lean 1 <<LEAN
module
public import ProverX64V3Clmul.Runtime.RealRun.Mid
theorem t : True := by $word
LEAN
  grep -qF "behind \`RealRun\`" "$work/$pa/ProverX64V3Clmul/Runtime/Top.lean.out"
done
at $rr/Mid.lean 1 <<'LEAN'
module
public import ProverX64V3Clmul.Runtime.RealRun.Fast
theorem t : True := by heavy_decide
LEAN
# A module that is not behind a cache is free of the rule.
at $pa/ProverAsm/Free.lean 0 <<'LEAN'
module
theorem t : True := by heavy_decide
LEAN
# Nothing outside `RealRun` and `cli` imports the cache files.
at $rr/Mid.lean 0 <<'LEAN'
module
public import ProverX64V3Clmul.Runtime.RealRun.Code
LEAN
at $pa/cli/Tool.lean 0 <<'LEAN'
import ProverX64V3Clmul.Runtime.RealRun.Cache
LEAN
at $pa/ProverAsm/Outside.lean 1 <<'LEAN'
module
public import ProverX64V3Clmul.Runtime.RealRun.Fast
LEAN
grep -qF 'which only `RealRun` and `cli` may' "$work/$pa/ProverAsm/Outside.lean.out"
echo "escape-scan: all cases behave"
