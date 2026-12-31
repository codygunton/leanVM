# glibc's memory functions

`ProverGlibc` proves `memmove` (also `memcpy`), `memset` and `memcmp` (as `bcmp`) of the C library file that `libraries.txt` names. glibc is under the LGPL, so its text is never committed.

- `build.sh [FILE]` does everything: `gen.py` cuts the text out of the library into `ProverGlibc/Text` (git-ignored), `lake build ProverGlibc` checks the proofs, and `check.lean` checks with Kraken's decoder that the text is the file's bytes.
- `ProverGlibc` is not a default target: a build of the whole project does not check it.

## How to land

The work is on two branches of the fork:

- `prover-fv/worker/a/glibc-mem`: the proofs on the text, and these scripts.
- `prover-fv/worker/a/glibc-contracts`: one commit on top of it, with `ProverGlibc/Fixed.lean` and `ProverGlibc/{Memmove,Memset,Memcmp}/Join.lean`. They prove the contracts of `Bridge/ProverAsm/Statement/Runtime/Libc.lean`, `bcmp`'s with one more premise. It does not build before step 1.

1. Two things must be on `main` first: `callrule-final` (`CallRule`, `DataRule` and `Runtime.Fixes`, which the contracts use), and the Kraken pin with the instructions that these functions use (branch `glibc-insns`, `ef07520` or later).
2. Merge `main` into `glibc-contracts`, which contains `glibc-mem`.
3. Run `build.sh` on a machine with the library file. If the contracts changed since, only `Fixed.lean` and the `Join.lean` files should need repair.
4. Build all projects, then land.
5. Delete this section.

`BcmpSpec` stays trusted after that. Its open item is PageLoad in `TCB-runtime.md`.
