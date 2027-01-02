# BuildSpeed: native checks in the normal build

## What changes

- `proverAsm.kernelChecks` is registered in `formal/Proofs/elf/Elf/Heavy.lean` (default `true`, the kernel), so the
  packages that do not set it (`elf`, `lean_sig_asm`) keep every check in the kernel. `lean_prover_asm` sets it
  `false` in its `leanOptions`, as before; `lake-build.py --kernel-checks` sets it `true`.
- Under `false`, `sym_walk`, `sym_part` and `sym_block` (and the Arm `sym_block`) prove `t = literal` by native
  evaluation of `decide (t = literal)` (`Elf.heavyEqProof`, through Lean's `nativeEqTrue`), and `heavy_decide` by
  native evaluation with a fallback to `decide +kernel`. `sym_walk_shared` stays in the kernel in both modes.
- Trust under `false`: exactly `native_decide`'s (the compiler and the interpreter). The command's own evaluation,
  its conversion of the value to a term and its memo are not trusted: the value is evaluated again.

## Where a theorem rests on a native check

- Each native check adds an auxiliary axiom `<decl>._native.native_decide.ax_<k>`. `#print axioms c` names every
  such axiom `c` depends on, in its module and in every module above, as axioms propagate through uses.
- `#guard_axioms c` does not name them in the normal build: it lets them through (`heavyAux`). In the kernel build it
  fails on any of them. It is a guard of the mode, not a list.
- The axiom footprint (`run/axioms.sh`, with its native allowance) lists them for the package.

## Is a landing checked by the kernel

- `pfv build NAME all` builds `lean_prover_asm` and `prover_end` in the normal mode, then `pfv-strict`, which
  compiles in kernel mode each file with a new or changed `heavy_decide` line. It does not run `--kernel-checks`
  on the whole package, and a `sym_walk`, `sym_part` or `sym_block` check is no `heavy_decide` line: a new walk is
  first checked by the kernel in the nightly kernel build (`lake-build.py DIR --kernel-checks`), after the landing.
  Before this change the normal build checked those walks by the kernel; to keep that for a landing, the gate needs
  a kernel build of the changed modules (pfv-strict extended to files with a new symbolic executor command).

## Commands

In the worktree, after the library change is merged:

    git cherry-pick a76adf17c8
    docs/ai/prover-fv/builds/native-switch.py a NAME --table <newest lean_prover_asm profile table of the nightly kernel build>
    git commit -am "formal(lean_prover_asm): native-switch.py output"

Optional refinement after a build that names its modules (`pfv a build NAME Proofs/lean_prover_asm +M ...`; a whole
build prints no fallback messages):

    docs/ai/prover-fv/builds/native-switch.py a NAME --fallbacks RUN
    docs/ai/prover-fv/builds/native-switch.py a NAME --fix RUN

Kernel mode, unchanged:

    python3 -I formal/lake-build.py formal/Proofs/lean_prover_asm --kernel-checks
