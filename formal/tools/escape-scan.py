#!/usr/bin/env python3
"""Forbid proof escapes in the `.lean` files under the given directories.

  python3 -I tools/escape-scan.py DIR...

Fails, listing each hit as `file:line: text`, on any of these, searched in the raw text, comments
and strings included, so that no lexer's reading of a file can hide one (a user token such as
`macro "go--"`, an interpolated string or `!'"'` fools any lexer written here):

* `native_decide`, `+native`, `native :=` (also `«native» :=`, whatever the value), `bv_decide`,
  `bv_check`, `unsafe`, `implemented_by`, `extern` (in an attribute or `attribute [...]` however it
  spans lines) and `#exit`;
* the ways to skip the kernel that `#print axioms` cannot see: `skipKernelTC` and any `skipKernel`
  option, a quoted `debug` option name, `addDeclCore`, `addDeclWithoutChecking`, `doCheck`,
  `ofReduceBool`, `trustCompiler`, native evaluation as a proof (`nativeEqTrue`, `Elf.Heavy`'s
  `nativeDecideProof` and `heavyEqProof`), adding to the environment past `addDecl` (`addConstAsync`,
  `commitConst`, `Kernel.Environment.add`), an axiom added by a metaprogram (`axiomDecl`), and `open
  private`, which reaches private definitions such as the kernel's environment's own;
* the metaprograms that add a declaration, change the options it is added under, or elaborate text or
  syntax built at run time (`RESTRICTED`: `addDecl`, `addAndCompile`, `addPreDefinitions`, `withOptions`,
  `modifyEnv`, `setEnv`, `elabCommand`, `runParserCategory`, `evalTactic`): `addDecl` skips the kernel when
  `debug.skipKernelTC` is set, and an option name spelled from pieces (`"skip" ++ "KernelTC"`) is no
  word a search finds. Each is allowed only in the files `ALLOWED` lists, with the reason it cannot
  skip the kernel there.
* the ways to run code at elaboration time, which can do all of the above with none of their words
  in the file (also `RESTRICTED`): `#eval`, `run_cmd`, `run_elab`, `run_meta`, `evalExpr`, `evalConst`,
  and `modifyScope`, `setBool` and `setOption`, which set an option (such as `debug.skipKernelTC`)
  from a name built from pieces. Each restricted word also counts as the start of a longer name
  (`elabCommandTopLevel`).

A word glued after a digit (`1unsafe`) still counts: Lean reads the digit as a literal of its own.

Outside comments, where `#print axioms` and the axiom footprint also catch them, fails on `sorry`,
`sorryAx`, `admit`, `admitGoal` and the keyword `axiom` anywhere, so an `axiom` declaration whatever
comes before it (`private axiom`, `meta axiom`, `@[simp] axiom`, ...). Comments (`--` to the end of
the line, `/- ... -/` nested, docstrings included) are blanked for these words, keeping the lines.
They are lexed as Lean's `whitespace` does: a `/-` that is not `/--` or `/-!` skips the character
after it before it counts nesting (`/-/- x -/` is one comment). String, raw string and character
literals and `«»` names are kept as code. A lexer that Lean's tokens desynchronize can hide these
words (`s!"{"/-"}"` opens a comment it does not see the end of); `axiom-footprint.sh`, which
`check-all.sh` and the CI run, still reports a declaration that depends on one: every declaration of
`elf` and `lean_sig_asm` and of the `Bridge` modules they prove (`ROOT.*` arguments, `Bridge.*` ones
included), and the other projects' end theorems.

Each file's bytes are read with no newline translation (`read_lean`), and the scan fails on a line
that holds a character of `UNSAFE`: a control character other than the newline (every carriage return
and tab included), a space other than ` ` (the line and paragraph separators included), a format
character (Unicode's category `Cf`: the byte order mark, the bidirectional controls, the zero-width
characters and others), or an invisible filler (U+034F, the Hangul fillers and the variation
selectors). Lean ends a line comment only at a newline, while Python's universal newlines and
`splitlines` also end a line at a lone carriage return and others, so such a character could hide
code from the scans that read these files (this one and `statement-scan.py`). Lean
reads `\r\n` as `\n` and keeps only a lone `\r`: rejecting every `\r` is stricter. The Lean source
of this tree holds none of these characters. A file that is not valid UTF-8 fails on the line of its
first bad byte, so that no scan depends on how Python and Lean each replace such a byte.

Directories named `.lake` (Lake's fetched packages and build outputs) are not searched, and symbolic
links to directories are not followed, but Lake builds a module through either like any other
(`import Pkg.«.lake».Hidden`): any file git tracks under a `.lake` directory, and any symbolic link
git tracks, fails the scan. It therefore needs a git work tree and fails without one. `.lean` files
only, so `lake-build.py`'s `--dev`, which names `skipKernelTC`, is exempt. The CI
(`.github/workflows/lean.yml`) and `check-all.sh` both run it.

Compiled-only code (`DECLS`): `unsafe` and `implemented_by` are allowed by file and declaration, for the `cli`
tools' `unsafe def main/run/fetch` and the `RealRun` caches that the compiled run keeps (`cached`, `mapCached`,
`labelMap`, `tableCached`, `labelTable`); the same word on another declaration of the same file is a hit.
Those caches are a rule of the import graph (`GUARDED`, `REALRUN_RULE`), read over all of `formal/`: a module that
imports `RealRun/Cache`, `RealRun/Code` or `RealRun/Fast`, directly or through others, holds no `heavy_decide`,
native evaluation as a proof, `sym_walk`, `sym_part` or `sym_block` (so no proof depends on what the compiled
code does differently), and no file outside `RealRun` and `cli` imports them directly.
"""
import concurrent.futures
import itertools
import os
import re
import subprocess
import sys

# Allowed only in the files `ALLOWED` lists.
RESTRICTED = ("addDecl|addAndCompile|addPreDefinitions|withOptions|modifyEnv|setEnv|elabCommand|runParserCategory|evalTactic|"
              "run_cmd|run_elab|run_meta|evalExpr|evalConst|modifyScope|setBool|setOption")
# Searched in the raw text, after no letter or `_` (a digit before one is a literal of its own).
WORDS = ("native_decide|unsafe|implemented_by|extern|bv_decide|bv_check|addDeclCore|"
         "addDeclWithoutChecking|doCheck|ofReduceBool|trustCompiler|nativeEqTrue|nativeDecideProof|heavyEqProof|"
         "addConstAsync|commitConst|"
         "Environment\\.add|axiomDecl")
START = r"(?<![^\W\d])"
RAW_PATTERN = re.compile(
    START + r"(?:" + WORDS + r")\b"
    # A restricted word also as the start of a longer name (`elabCommandTopLevel`).
    r"|" + START + r"(?:" + RESTRICTED + r")"
    r"|skipKernel"
    r"|[\"`(]debug\b"
    r"|#exit\b"
    r"|#eval\b"
    r"|\bopen\s+private\b"
    r"|\+native\b"
    r"|(?:\bnative\b|«native»)\s*:=")

# Searched outside comments: the axiom footprint reports them wherever they hide.
CODE_PATTERN = re.compile(START + r"(?:sorry|sorryAx|admit|admitGoal)\b|(?<![.«`'])" + START + r"axiom\b(?!['?!])")

# The benign uses of the restricted words, by file (its path in the repository) and word, with the reason. None of
# these files sets an option but `Elab.async`, so every `addDecl` here runs under the options of the
# command that called it, which the searches above see; and none elaborates text or syntax it did not
# build from its own quotations, but `DataLit.lean`'s literals, the symbolic executor commands' terms and the
# modules that `Bridge.RustcIngest.Core` writes from the pinned assembly.
ALLOWED = {
    ("formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean", "native_decide"):
        "`heavy_decide` closes a goal by native evaluation in development mode only; the axiom footprint shows its "
        "auxiliary axioms there (`--allow-native`), and the kernel mode (`lake-build.py --kernel-checks`) uses "
        "`decide +kernel`",
    ("formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean", "nativeEqTrue"):
        "named in `heavyAux`'s docstring, which names the auxiliary axioms as `nativeEqTrue` does",
    ("formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean", "nativeDecideProof"):
        "`heavy_decide` proves its goal by `Elf.nativeDecideProof` in development mode only",
    ("formal/Proofs/lean_prover_asm/ProverAsm/Heavy.lean", "evalTactic"):
        "`heavy_decide` runs one fixed quotation, `decide +kernel`",
    ("formal/Proofs/elf/Elf/Heavy.lean", "native_decide"):
        "`nativeDecideProof` names its auxiliary axioms as `native_decide` does, so that the axiom footprint and "
        "`#guard_axioms` know them",
    ("formal/Proofs/elf/Elf/Heavy.lean", "nativeEqTrue"):
        "`nativeDecideProof`, `native_decide`'s proof by native evaluation, under `proverAsm.kernelChecks` false "
        "only (`heavyEqProof`, `heavy_decide`); the kernel mode checks every use by the kernel",
    ("formal/Proofs/elf/Elf/Heavy.lean", "nativeDecideProof"):
        "defined here, used by `heavyEqProof` in development mode only",
    ("formal/Proofs/elf/Elf/Heavy.lean", "heavyEqProof"):
        "defined here: `Eq.refl` in kernel mode, `nativeDecideProof` in development mode",
    ("formal/Proofs/lean_vm/LeanVM/KernelRfl.lean", "withOptions"):
        "`kernel_rfl` sets `Elab.async` to false, so that `mkAuxLemma` adds its lemma, checked by the "
        "kernel, before the tactic returns",
    ("formal/Proofs/lean_vm/LeanVM/Guest/VcTactic.lean", "withOptions"):
        "`vc` sets `Elab.async` to false, so that the kernel checks each cut's auxiliary theorems at once "
        "and a rejection fails the tactic",
    ("formal/Proofs/lean_vm/LeanVM/Guest/OffsetOf.lean", "addDecl"):
        "`offset_blocks` adds a safe definition, each block's offset form, checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Guest/OffsetOf.lean", "modifyEnv"):
        "marks that definition noncomputable (`addNoncomputable`)",
    ("formal/Proofs/lean_vm/LeanVM/Guest/DataLit.lean", "addDecl"):
        "`data%` adds a safe definition of the elaborated data, checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Guest/DataLit.lean", "modifyEnv"):
        "marks that definition noncomputable (`addNoncomputable`)",
    ("formal/Proofs/lean_vm/LeanVM/Guest/DataLit.lean", "runParserCategory"):
        "parses a slice of the literal's own source text as a term, then elaborates it as usual: a term, "
        "never a command or an option",
    ("formal/Proofs/lean_vm/LeanVM/Guest/KernelLit.lean", "addDecl"):
        "`kernel_lit` and `kernel_rfl` add a safe definition and theorems by `Eq.refl`, checked by the "
        "kernel",
    ("formal/Proofs/lean_vm/LeanVM/Guest/KernelVal.lean", "addDecl"):
        "`kernel_val` adds a safe definition of a computed literal, checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Guest/KernelCopy.lean", "addDecl"):
        "`kernel_copy` adds safe copies of definitions and their equations, checked by the kernel",
    ("formal/Proofs/fast/Fast/Copy.lean", "addDecl"):
        "`copyDecl` adds a safe copy of a definition and its equation by `Eq.refl`, checked by the kernel",
    ("formal/Proofs/fast/Fast/Copy.lean", "addPreDefinitions"):
        "`copyDecl` elaborates a structural recursion's copy as a safe recursive definition, its equation "
        "then added by `addDecl`, checked by the kernel",
    ("formal/Proofs/fast/Fast/Copy.lean", "setEnv"):
        "`copyDecl` sets compiler attributes (`@[inline]`, `@[specialize]`) on the copy that `addDecl` or "
        "`addPreDefinitions` adds",
    ("formal/Proofs/fast/Fast/Copy.lean", "withOptions"):
        "`fast_copy_modules` sets `Elab.async` to false, so that the kernel checks each equation before "
        "the next copy and a rejection stops the command",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler.lean", "addDecl"):
        "`ram_compile` adds the compiled function's theorems, checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler.lean", "modifyEnv"):
        "records entries in the compiler's own environment extensions",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Basic.lean", "addDecl"):
        "adds safe definitions (prices, exposed bodies), checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Basic.lean", "modifyEnv"):
        "marks such a definition noncomputable (`addNoncomputable`)",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Basic.lean", "evalTactic"):
        "runs a fixed tactic from its own quotation (`omega`, `simp_all`, `decreasing_tactic`)",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Price.lean", "addDecl"):
        "adds the price equations, theorems checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Translate.lean", "addDecl"):
        "adds the translated function's cost theorems, checked by the kernel",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Compiler/Translate.lean", "modifyEnv"):
        "records the compiled function in the compiler's own environment extension",
    ("formal/Proofs/lean_vm/LeanVM/Ram/Price/Tactic.lean", "evalTactic"):
        "runs tactics from its own quotations (`omega`, `generalize`, `have`, `cases`)",
    ("formal/Proofs/lean_vm/tests/LeanVMTests/Guest/Vc.lean", "evalTactic"):
        "a test's tactic runs `subst_vars; exact Iff.rfl` from its own quotation",
    ("formal/Proofs/lean_vm/tests/LeanVMTests/Guest/Vc.lean", "run_meta"):
        "a test that walks the constants a definition reaches and logs them; it adds nothing",
    ("formal/Proofs/lean_vm/tests/LeanVMTests/Guest/Vc.lean", "#eval"):
        "prints compiled programs",
    ("formal/Proofs/lean_vm/scripts/decoder-tables-entries.lean", "#eval"):
        "a script that prints the decoder tables' entries",
    ("formal/Proofs/lean_vm/scripts/decoder-tables-inputs.lean", "#eval"):
        "a script that prints the decoder tables' inputs",
    ("formal/Proofs/lean_vm/scripts/decoder-owners.lean", "run_meta"):
        "a script that prints the values owning leanXMSS's reader's names; it adds nothing",
    ("formal/Proofs/lean_vm/scripts/decoder-owners-sphincs.lean", "run_meta"):
        "a script that prints the values owning leanSPHINCS's reader's names; it adds nothing",
    ("formal/Proofs/lean_vm/LeanVM/Guest/B1/FnFirewall.lean", "#eval"):
        "a firewall: reads the imported modules' headers and fails the build when one reaches a forbidden module",
    ("formal/Proofs/lean_vm/LeanVM/Guest/B2C/CertFirewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/B2C/CertFirewallVerifier.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/DecoderTables/Firewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/Bridge/Firewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/Fast/Firewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/GenericFirewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/Mode/Firewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/lean_vm/LeanVM/Guest/ViewFirewall.lean", "#eval"):
        "a firewall, as `FnFirewall.lean`",
    ("formal/Proofs/elf/Elf/X64/Sym/Tactic.lean", "#eval"):
        "`sym_block` and `sym_part` expand to an `#eval` from their own quotations",
    ("formal/Proofs/elf/Elf/X64/Sym/Tactic.lean", "runParserCategory"):
        "parses the symbolic executor command's own term, reprinted, as a term: never a command or an option",
    ("formal/Proofs/elf/Elf/X64/Sym/Tactic.lean", "addDecl"):
        "adds safe literal definitions for `sym_part` and theorems by `heavyEqProof`, checked by the kernel",
    ("formal/Proofs/elf/Elf/X64/Sym/Tactic.lean", "heavyEqProof"):
        "`sym_block` and `sym_part` prove their equation in the mode of the heavy checks",
    ("formal/Proofs/elf/Elf/X64/Sym/Tactic.lean", "nativeDecideProof"):
        "named in the module's docstring",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "#eval"):
        "`sym_walk` expands to an `#eval` of `addWalkThm`, from its own quotation",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "runParserCategory"):
        "parses `sym_walk`'s own term, reprinted, as a term: never a command or an option",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "addDecl"):
        "adds safe literal definitions of the walk's states and a theorem by `heavyEqProof` (`sym_walk`) or "
        "`Eq.refl` (`sym_walk_shared`), checked by the kernel",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "heavyEqProof"):
        "`sym_walk` proves its equation in the mode of the heavy checks",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "nativeDecideProof"):
        "named in the module's docstring",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "unsafe"):
        "`sym_walk_shared` builds the states' terms with a memo keyed by the values' addresses (`ptrAddrUnsafe`); "
        "it only shares the term's subterms, which the kernel checks by `Eq.refl`",
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "implemented_by"):
        "`addWalkThmShared`, the command's elaborator, is the `unsafe` builder; no proof term refers to it",
    ("formal/Proofs/elf/Elf/Arm/Sym/Tactic.lean", "#eval"):
        "`sym_block` expands to an `#eval` of `addBlockThm`, from its own quotation",
    ("formal/Proofs/elf/Elf/Arm/Sym/Tactic.lean", "runParserCategory"):
        "parses `sym_block`'s own term, reprinted, as a term: never a command or an option",
    ("formal/Proofs/elf/Elf/Arm/Sym/Tactic.lean", "addDecl"):
        "`sym_block` adds a theorem by `heavyEqProof`, checked by the kernel",
    ("formal/Proofs/elf/Elf/Arm/Sym/Tactic.lean", "heavyEqProof"):
        "`sym_block` proves its equation in the mode of the heavy checks",
    ("formal/Proofs/elf/Elf/Arm/Sym/Tactic.lean", "nativeDecideProof"):
        "named in the module's docstring",
    ("formal/Bridge/RustcIngest/Command.lean", "elabCommand"):
        "elaborates the modules that `Bridge.RustcIngest.Core` writes from the pinned assembly, whose only option "
        "is `Elab.async`",
}

# Allowed words pinned to their number of occurrences in the file's code, comments left out: one more is a
# hit, so that a new use needs its own review. Each is also in `ALLOWED`, with its reason.
# `sym_walk_shared`'s builder: five `unsafe` definitions and one `implemented_by`.
PINNED = {
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "unsafe"): 5,
    ("formal/Proofs/elf/Elf/X64/Sym/WalkCmd.lean", "implemented_by"): 1,
}
if not PINNED.keys() <= ALLOWED.keys():
    raise SystemExit(f"escape-scan.py: pinned with no reason in ALLOWED: {sorted(PINNED.keys() - ALLOWED.keys())}")

# `unsafe` and `implemented_by` allowed by file and declaration (names as written in the declaration line, so
# `Rec.mapCached` is not `mapCached`), with the reason. Any other declaration of the file with the word is a hit; a
# mention in a comment is not. The compiled code of these declarations is no part of any proof: the `cli` files
# are executables, and the `RealRun` caches are read by `implemented_by` in compiled code only.
CLI = "formal/Proofs/lean_prover_asm/cli/"
REALRUN = "formal/Proofs/lean_prover_asm/ProverX64V3Clmul/Runtime/RealRun/"
DECLS = {
    (CLI + "CheckHash.lean", "unsafe"): ({"main"}, "an executable's `main`"),
    (CLI + "Depends.lean", "unsafe"): ({"main"}, "an executable's `main`"),
    (CLI + "Premises.lean", "unsafe"): ({"main", "run", "fetch"}, "an executable that reads the environment"),
    (REALRUN + "Cache.lean", "unsafe"): ({"cached"}, "keeps the last result of a function, for compiled code"),
    (REALRUN + "Cache.lean", "implemented_by"): (set(), "named in the docstring only: no declaration"),
    (REALRUN + "Code.lean", "unsafe"): ({"Rec.mapCached"}, "the compiled code of `Rec.labelMap`"),
    (REALRUN + "Code.lean", "implemented_by"): ({"Rec.labelMap"}, "compiled code only: the same value, kept"),
    (REALRUN + "Fast.lean", "unsafe"): ({"tableCached"}, "the compiled code of `labelTable`"),
    (REALRUN + "Fast.lean", "implemented_by"): ({"labelTable"}, "compiled code only: the same value, kept"),
}
DECL_LINE = {
    "unsafe": r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)*unsafe\s+def\s+({})(?![\w.'!?])",
    "implemented_by": r"\s*@\[implemented_by\s+[\w.]+\]\s*def\s+({})(?![\w.'!?])",
}

# The modules whose compiled-only caches (above) must never be in a proof's way: a module that imports one, directly
# or through others, holds none of `REALRUN_BANNED` in its code, and no file outside `RealRun` and `cli` imports one
# directly.
GUARDED = tuple(REALRUN + f for f in ("Cache.lean", "Code.lean", "Fast.lean"))
REALRUN_BANNED = re.compile(
    r"(?<![^\W\d])(?:heavy_decide|native_decide|nativeEqTrue|nativeDecideProof|heavyEqProof|sym_walk\w*|sym_part|"
    r"sym_block)\b|\+native\b|(?:\bnative\b|«native»)\s*:=")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?([^\s]+)", re.M)

# The characters that Lean and these scans can read differently (see the docstring): the categories `Cc` but the
# newline, `Cf`, `Zs` but ` `, `Zl` and `Zp` of Unicode 15, and the invisible fillers.
UNSAFE = re.compile(
    "[\x00-\x09\x0b-\x1f\x7f-\x9f\u00a0\u00ad\u034f\u0600-\u0605\u061c\u06dd\u070f\u0890\u0891\u08e2\u115f\u1160"
    "\u1680\u180b-\u180f\u2000-\u200f\u2028-\u202f\u205f-\u206f\u3000\u3164\ufe00-\ufe0f\ufeff\uffa0\ufff9-\ufffb"
    "\U000110bd\U000110cd\U00013430-\U0001343f\U0001bca0-\U0001bca3\U0001d173-\U0001d17a\U000e0000-\U000e007f"
    "\U000e0100-\U000e01ef]")

RAW = re.compile(r'r(#*)"')

CHAR = re.compile(r"'(?:\\[^']{1,8}|[^'\\\n])'")


def blank(segment: str) -> str:
    return "".join("\n" if c == "\n" else " " for c in segment)


def ident_tail(text: str, i: int) -> bool:
    """Whether the character at `i` continues an identifier: the run of identifier characters
    before it starts with a letter or `_` (`x'`, `f!'`), not with `!`, `?` or `'` alone (`!'"'`)."""
    j = i
    while j > 0 and (text[j - 1].isalnum() or text[j - 1] in "_'!?"):
        j -= 1
    return j < i and (text[j].isalnum() or text[j] == "_")


def strip_comments(text: str) -> str:
    """The text with every comment's characters replaced by spaces (newlines kept)."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            # The third character is not read: `/--` and `/-!` count nesting after it, a plain `/-` skips it.
            out.append(blank(text[i:i + 3]))
            depth = 1
            i += 3
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == "r" and not ident_tail(text, i) and (i == 0 or text[i - 1] != ".") \
                and RAW.match(text, i):
            m = RAW.match(text, i)
            j = text.find('"' + m.group(1), m.end())
            j = n if j < 0 else j + 1 + len(m.group(1))
            out.append(text[i:j])
            i = j
        elif c == "«" and text.find("»", i) >= 0:
            j = text.find("»", i)
            out.append(text[i:j + 1])
            i = j + 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif c == "'" and not ident_tail(text, i) and CHAR.match(text, i):
            m = CHAR.match(text, i)
            out.append(m.group(0))
            i = m.end()
        else:
            out.append(c)
            i += 1
    return "".join(out)


def read_lean(path: str, reader: str = "Lean") -> tuple[str, list[str]]:
    """The text of `path`, with no newline translation, and a hit for each line that holds a character of `UNSAFE`,
    and one for the first byte that is not valid UTF-8 (the text then holds `U+FFFD` for each such byte). `reader`
    names the other reader of the file in the hits."""
    with open(path, "rb") as f:
        data = f.read()
    hits, seen = [], set()
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        line = data.count(b"\n", 0, e.start) + 1
        hits.append(f"{path}:{line}: not valid UTF-8")
        text = data.decode("utf-8", errors="replace")
    for m in UNSAFE.finditer(text):
        k = text.count("\n", 0, m.start())
        if k not in seen:
            seen.add(k)
            code = ord(m.group(0))
            hits.append(f"{path}:{k + 1}: the character U+{code:04X}, which {reader} and the scans can read "
                        "differently")
    return text, hits


def decl_line(word: str, names: set[str], line: str) -> bool:
    """Whether `line` is the declaration of one of `names` that holds `word`, and holds it once."""
    if not names:
        return False
    pattern = DECL_LINE[word].format("|".join(re.escape(n) for n in sorted(names)))
    return (re.match(pattern, line) is not None
            and len(re.findall(START + re.escape(word) + r"\b", line)) == 1)


def scan(path: str, top: str = "") -> list[str]:
    """The escapes in `path`; `top` is the repository's root, which `ALLOWED`'s paths start from."""
    text, hits = read_lean(path)
    original = text.split("\n")
    rel = os.path.relpath(os.path.realpath(path), top).replace(os.sep, "/") if top else ""
    allowed = {w for f, w in ALLOWED if rel == f}
    pinned = {w: n for (f, w), n in PINNED.items() if rel == f}
    decls = {w: d for (f, w), d in DECLS.items() if rel == f}
    counts: dict[str, int] = {}
    seen = set()
    # A match in the stripped text is a match in the raw text at the same place: blanking changes only
    # a comment's characters, and the character beside a code token that is in a comment is the
    # comment's first character (`-` or `/`) after the token, its closing `/` or the line's end before
    # it, which both lookbehinds, the lookahead and `\b` accept. So a text with no raw match has none
    # once stripped.
    # A pinned word counts where it is code: `strip_comments` keeps each character's place, so the match's
    # span holds the word in the stripped text exactly when it is outside a comment.
    stripped = strip_comments(text) if pinned or decls or CODE_PATTERN.search(text) else ""
    for pattern, source in ((RAW_PATTERN, text), (CODE_PATTERN, stripped)):
        for m in pattern.finditer(source):
            k = text.count("\n", 0, m.start())
            w = m.group(0)
            if source is text and w in pinned:
                if stripped[m.start():m.end()] != w:
                    continue
                counts[w] = counts.get(w, 0) + 1
                if counts[w] > pinned[w] and k not in seen:
                    seen.add(k)
                    hits.append(f"{path}:{k + 1}: `{w}` beyond its {pinned[w]} reviewed occurrences: "
                                f"{original[k].strip()}")
                continue
            if w in decls and source is text and (stripped[m.start():m.end()] != w or decl_line(w, decls[w][0], original[k])):
                continue
            if w not in allowed and k not in seen:
                seen.add(k)
                hits.append(f"{path}:{k + 1}: {original[k].strip()}")
    return hits


def git(path: str, *args: str) -> str:
    """`git args` run in `path`'s directory, its output; fails the scan outside a git work tree."""
    base = path if os.path.isdir(path) else os.path.dirname(path) or "."
    try:
        r = subprocess.run(["git", "-C", base, *args], capture_output=True, encoding="utf-8",
                           errors="surrogateescape")
    except OSError as e:
        raise SystemExit(f"error: {path}: cannot run git to list its tracked files: {e}")
    if r.returncode != 0:
        raise SystemExit(f"error: {path}: not in a git work tree: {r.stderr.strip()}")
    return r.stdout


def tracked_hits(path: str) -> list[str]:
    """The files git tracks at or under `path` that Lake may build but the walk does not search: under
    a `.lake` directory (in their path in the repo), or symbolic links."""
    if os.path.isdir(path):
        base, spec = path, "."
    else:
        base, spec = os.path.dirname(path) or ".", os.path.basename(path)
    outputs = [git(path, "rev-parse", "--show-prefix"), git(path, "ls-files", "-s", "-z", "--", spec)]
    prefix = outputs[0].rstrip("\n")
    hits = []
    for entry in filter(None, outputs[1].split("\0")):
        mode, f = entry.split(" ", 1)[0], entry.split("\t", 1)[1]
        shown = os.path.join(base, f) if spec == "." else path
        if ".lake" in (prefix + f).split("/"):
            hits.append(f"{shown}: tracked by git under a `.lake` directory")
        if mode == "120000":
            hits.append(f"{shown}: tracked symbolic link")
    return hits


def module_names(top: str, files: list[str]) -> dict[str, list[str]]:
    """The modules of the Lake projects under `top`/formal: module name to the files that hold it (paths from `top`).
    A project is a directory with a `lakefile.toml` or `lakefile.lean`; its files' module names start at it, or at
    its `cli` directory (`srcDir = "cli"`)."""
    projects = {os.path.dirname(f) for f in files if os.path.basename(f) in ("lakefile.toml", "lakefile.lean")}
    names: dict[str, list[str]] = {}
    for f in files:
        if not f.endswith(".lean"):
            continue
        d = os.path.dirname(f)
        while True:
            if d in projects:
                rel = f[len(d) + 1:-5] if d else f[:-5]
                mods = [rel.replace("/", ".")]
                if rel.startswith("cli/"):
                    mods.append(rel[4:].replace("/", "."))
                for mod in mods:
                    names.setdefault(mod, []).append(f)
            if not d:
                break
            d = os.path.dirname(d)
    return names


def realrun_hits(top: str, dirs: list[str]) -> list[str]:
    """The hits of the import-graph rule (`GUARDED`) in the files under `dirs`: a file that imports a guarded module
    outside `RealRun` and `cli`, and a module that imports one, directly or through others, with a word of
    `REALRUN_BANNED` in its code. The graph is that of all of `formal/`."""
    root = os.path.join(top, "formal")
    if not os.path.isdir(root):
        return []
    tracked = [f for f in git(top, "ls-files", "-z", "--", "formal").split("\0") if f]
    names = module_names(top, tracked)
    imports: dict[str, list[str]] = {}
    importers: dict[str, set[str]] = {}
    for f in tracked:
        if not f.endswith(".lean"):
            continue
        p = os.path.join(top, f)
        if not os.path.isfile(p):
            continue
        with open(p, "rb") as fh:
            data = fh.read().decode("utf-8", errors="replace")
        for m in IMPORT.finditer(data):
            for g in names.get(m.group(1).strip("«»"), []):
                imports.setdefault(f, []).append(g)
                importers.setdefault(g, set()).add(f)
    scanned = [os.path.realpath(d) for d in dirs]

    def in_scope(f: str) -> bool:
        p = os.path.realpath(os.path.join(top, f))
        return any(p == d or p.startswith(d + os.sep) for d in scanned)

    hits = []
    for g in GUARDED:
        for f in sorted(importers.get(g, ())):
            if in_scope(f) and not (("/RealRun/" in f) or f.startswith(CLI)):
                hits.append(f"{os.path.join(top, f)}:1: imports `{g}`, which only `RealRun` and `cli` may")
    behind, todo = set(), list(GUARDED)
    while todo:
        g = todo.pop()
        for f in importers.get(g, ()):
            if f not in behind:
                behind.add(f)
                todo.append(f)
    for f in sorted(behind | set(GUARDED)):
        if not in_scope(f):
            continue
        text, _ = read_lean(os.path.join(top, f))
        code = strip_comments(text)
        for m in REALRUN_BANNED.finditer(code):
            k = code.count("\n", 0, m.start())
            hits.append(f"{os.path.join(top, f)}:{k + 1}: `{m.group(0)}` in a module behind `RealRun`'s compiled-only "
                        f"caches: {text.split(chr(10))[k].strip()}")
            break
    return hits


def main(dirs: list[str]) -> int:
    if not dirs:
        print(__doc__, file=sys.stderr)
        return 2
    hits = []
    for d in dirs:
        hits += tracked_hits(d)
        top = git(d, "rev-parse", "--show-toplevel").strip()
        top = os.path.realpath(top)
        if os.path.isfile(d):
            hits += scan(d, top)
            continue
        paths = []
        for root, subdirs, files in os.walk(d):
            subdirs[:] = sorted(s for s in subdirs if s != ".lake")
            for name in sorted(files):
                if name.endswith(".lean"):
                    paths.append(os.path.join(root, name))
        if len(paths) < 64:
            results = [scan(p, top) for p in paths]
        else:
            with concurrent.futures.ProcessPoolExecutor() as pool:
                results = list(pool.map(scan, paths, itertools.repeat(top), chunksize=16))
        for r in results:
            hits += r
    tops = {os.path.realpath(git(d, "rev-parse", "--show-toplevel").strip()) for d in dirs}
    for top in sorted(tops):
        hits += realrun_hits(top, [d for d in dirs if os.path.realpath(git(d, "rev-parse", "--show-toplevel").strip()) == top])
    for h in hits:
        print(h)
    if hits:
        print(f"error: {len(hits)} proof escape(s) or line(s) that Lean and the scans can read differently",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
