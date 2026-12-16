# PR #942: the ten front-end/compiler differences, re-run on main

## Result

Nine of the ten still differ on main (`origin/main`, worktree `/tmp/kev-prs/pr942`, branch `salvage/pr942`). The tenth, case 6, no longer exists: #1076 removed the `keccak` form it was about, and the nearest current rule matches. No later PR fixed any of the other nine.

The Lean front end moved in #1006, from `formal/lean_vm/LeanVM/Guest/Expand.lean` to `formal/Proofs/lean_vm/LeanVM/Guest/Expand.lean`. #1017 added only the "`main` takes no parameters" check (`Expand.lean:2272`), which is none of the ten.

## How each case was run

- **Inputs.** Each input is the compiler's own test source, taken verbatim:
  - cases 1, 3, 4, 5, 9 and 10 from `crates/zkdsl_compiler/tests/suite/miscompiles.rs` (lines 73, 78, 138, 185, 245, and the second program of the loop at 203-207);
  - cases 2, 7 and 8 from `range_check.rs:152` and `stack_buf.rs:822,830,840`.
  - Two controls sit beside them: 2b (a bound of `2^30 + 1`) and 7b (no alias).
  - Case 6 uses the current `state=`/`len=` test (`miscompiles.rs:104`).
  - All are in `repro/programs/*.py`.
- **Compiler.** `crates/zkdsl_compiler/examples/pr942.rs` runs `parse` and `compile`, then runs the program with no witness if it compiled:
  `CARGO_TARGET_DIR=… cargo run --release -p zkdsl_compiler --example pr942 -- repro/programs/*.py`
- **Lean front end.**
  - The ASTs were rendered by `guest-export`'s own `render_programs`, pointed at `repro/programs` through a temporary local edit that I reverted. The output is in `repro/PR942Programs.lean`.
  - `repro/check.sh` then runs `Expand.expandProgram` on each program, one `lake env lean` process per program with a `timeout 120`. It also runs `expandProgramN` to list main's callees.
  - Note: `expandProgramN` alone accepts case 3. The error "no function `const`" comes only from `resolve` (`Expand.lean:2289-2291`, `idOf`), which `expandProgram` runs.

## The ten cases

| # | Input | Compiler on main | Lean front end on main | Still differs | Fixed by |
|---|---|---|---|---|---|
| 1 | `y = one() ** 0`, where `one()` pops witness `x` and asserts it | accepts. With no witness the run fails inside `one`: `Witness("no witness stream x")` | accepts, but `main` has no call of `one`: the call and its assertion are dropped. `powExpr` returns the constant 1 when `k = 0` before it evaluates the base (`Expand.lean:1137-1140`) | **yes** (the meaning differs) | — |
| 2 | `assert log x < 1073741824` (`2^30`) | accepts (cap `1 << MAX_LOG_MEMORY`, `lower.rs:962`) | rejects: "range-check bound GEN ** 1073741824 exceeds 2^16 (the minimum memory size)" (`Expand.lean:1544`) | **yes** (a valid program is rejected) | — |
| 2b | control: `< 1073741825` | rejects: "exceeds 2^30" | rejects, but says "exceeds 2^16" | no (same verdict, different message) | — |
| 3 | `r = match(log(GEN), range(0, 2), lambda j: const(36893488147419103233))` | accepts. The run succeeds | rejects: "no function `const`". The arms are taken as a fused call because `allCalls` holds for any `.call` that is not `@inline`, builtins included (`Expand.lean:1576-1580`) | **yes** (a valid program is rejected) | — |
| 4 | `if x == 1: return` before the end of `main` | rejects: "`return` in `main` is allowed only as its last statement" (`lower.rs:1868`) | accepts. `lowerReturn` returns at once in `main` (`Expand.lean:1460`) | **yes** (an invalid program is accepted) | — |
| 5 | `return 1 / (x + 2)` in `main` | rejects: "`return` in `main` takes no value" (`lower.rs:1875`) | accepts (`Expand.lean:1460`) | **yes** | — |
| 6 | PR's case: `keccak(..., cap=s, pad_tail=1)`. Re-run with the current form: `keccak(..., tail=t, state=s, len=64)` | the PR's form no longer exists: #1076 removed it, and the compiler has no `pad_tail` in `src/` any more. The current form is rejected: "keccak state= is a duplex step: it takes no len=" (`lower/builtins.rs:37`) | rejects the current form with the same message (`Expand.lean:1877`) | **no** | #1076 (ae8153db6b) removed the `cap=`/`pad_tail=` form. Its successor rule matches |
| 7 | `row = hb * GEN ** (2^128-1); row[GEN ** 2] = 5` | rejects: "heap index 340282366920938463463374607431768211455 out of bounds for `hb`" | accepts. `checkHeapBound` returns without a check when `chk (ga.exp + extra)` is `none`, i.e. past `u128` (`Expand.lean:645`) | **yes** | — |
| 7b | control: `hb[GEN ** (2^128-1)] = 5` | rejects | rejects (same message) | no | — |
| 8 | `def wide(s: StackBuf(4294967295), i)` | rejects at once: "a call's arguments and returns outgrow 2^32 frame cells" (`lower.rs:82`) | **does not finish**: killed by `timeout 120` (exit 124). `Expand.lean` has no call-area cap: no "outgrow" or `2^32` check | **yes** | — |
| 9 | `def f(): main()` | rejects: "`main` is the entry point, so it cannot be called" (`lower/call.rs:457`) | accepts, with functions `[main, f]`. There is no "entry point" check in `Expand.lean` | **yes** | — |
| 10 | `@inline def f(s: StackBuf(2))` called with a `StackBuf(3)` | rejects: "`f` parameter 0 is a StackBuf(2), got a StackBuf(3)" (`lower/call.rs:107`) | accepts. The same check exists only for non-inline calls (`Expand.lean:1371-1372`) | **yes** | — |

All verdicts above come from runs I made on main. The compiler's and the front end's outputs are copied from `cargo run --example pr942` and `repro/check.sh`.

## PR #942's state

- **Size.** Two commits, 84+/13- over `formal/lean_vm/LeanVM/Guest/{Expand,Source}.lean`. Those paths are gone since #1006, so the patch no longer applies as is.
- **Fix.** Its fix for case 6 is obsolete since #1076.
- **Regression test.** `ExpandDrift.lean` was dropped in its second commit (c125ad9d8e).
- **Uncovered.** It does not transcribe `lower/hoist.rs`; it documents that gap instead.
- **Salvage.** Fixing these is a joint decision about the compiler's accepted language and `Expand.lean`, per AGENTS.md. A salvage would re-port the nine remaining fixes onto `formal/Proofs/lean_vm/LeanVM/Guest/Expand.lean`.

## Committed

On branch `salvage/pr942`, as a reproduction worth keeping:
- `repro/programs/*.py`: the 12 inputs.
- `repro/PR942Programs.lean`: their ASTs, from `guest-export`'s renderer.
- `repro/check.sh`: runs the Lean front end on each program, with timeouts. It copies the module into `tests/` and removes it again.
- `crates/zkdsl_compiler/examples/pr942.rs`: the compiler-side harness.
- This report.

Nothing was fixed.
