module

public import ProverAsm.Runtime.X64.Eprint.PoolEntry
public import ProverAsm.Runtime.X64.Eprint.OnceSites
public import ProverAsm.Runtime.X64.Eprint.ExecSites

/-!
# The 14 calls of `std::io::stdio::__eprint` in the prover pin

`__eprint` meets its contract for a message of literals and arguments without options (`eprint_message`, `eprint_ends`, `MainEnds.lean`). Each call site gives
`EprintPre` from what the caller has just before the call (`Site`, `Site.lean`; `site_call` for a walk that builds the message in the frame, `SiteCall.lean`).
The table lists, for each site of the pinned assembly (line of the call, `prover-x86v3clmul.s`), the theorem and what it still assumes. "Argument object" is the
state of the argument's value in memory, which the code before the walk builds (`TextObj`, `RefObj`); "`Site`" is the runtime's state, `stderr` free, the
frame, the image's words; "template" is `ConstAt`, the template's bytes in the image.

| Line | Function, directive | Message | Theorems | What it still assumes |
|---|---|---|---|---|
| 180937 | `execute_once`, 1726 | `{path}` | `once_prof_call`, `once_prof_message`, `once_prof_ends` | `Site`, template, the argument object; `ArgOk` of `String` is proved (`string_argOk`) |
| 181236 | `execute_once`, 2019 | `{total}` | `once_cycles_call`, `once_cycles_message`, `once_cycles_ends` | the same |
| 181961 | `execute_once`, 2726 | three arguments, the first with a width | open | options in the template (width, fill) and `Formatter::pad` with a width |
| 185813 | `walk::<Mem>`, 595 | `&String` and three `u64` in hexadecimal | open | options in the template (`{:#x}`), `u64`'s `LowerHex` and `pad_integral` with a prefix (the function is ingested, `FmtLowerHex`) |
| 186475 | `walk::<Mem>`, 1211 | `&String` | `mem186475_call`, `mem186475_message` | `Site`, template, the argument object; `ArgOk` of `&String` is proved (`refString_argOk`) |
| 188271 | `walk::<Mem>`, 2932 | `&String`, `String`, `String` | `mem188271_call`, `mem188271_message` | the same |
| 188303 | `walk::<Mem>`, 2960 | `&String`, `String` | `mem188303_call`, `mem188303_message` | the same |
| 188333 | `walk::<Mem>`, 2986 | `&String`, `String` | `mem188333_call`, `mem188333_message` | the same |
| 212807 | `walk::<Segment>`, 1727 | `&String` | `seg212807_call`, `seg212807_message` | the same |
| 215055 | `walk::<Segment>`, 3867 | `&String` and three `u64` in hexadecimal | open | as line 185813 |
| 215099 | `walk::<Segment>`, 3903 | `&String`, `String`, `String` | `seg215099_call`, `seg215099_message` | the same |
| 215131 | `walk::<Segment>`, 3931 | `&String`, `String` | `seg215131_call`, `seg215131_message` | the same |
| 215648 | `walk::<Segment>`, 4419 | `&String`, `String` | `seg215648_call`, `seg215648_message` | the same |
| closure of the pool, `ParallelPoolClosure02` | 721 | `parallel: cannot spawn pool worker {id}: {e}` | `pool_eprintPre`, `pool_message`, `pool_message_at`, `site_of_run`, `site_of_turn` (`PoolSite.lean`, `PoolEntry.lean`) | `StderrEntry` at the closure's entry, the thread ids not used up, `ArgOk` of `std::io::Error`'s `Display` (not ingested) |

Every `<site>_message` returns the end of the call (`CallBack`): `__eprint` returns to the caller's next directive with `EprintPost`, or it is at its stop after a
failed `write` (`AtStderrCause`). `once_*_ends` and `site_ends` give the ends in one given execution (`CallEnds`), where a `write` may block.

The premises that every theorem shares are `EprintEnv` (the stack, the placed code of `__eprint` and the writer, `__tls_get_addr`, the contracts of `write` and
`__errno_location`) and `DisplayCode` (the placed code of `Formatter::pad` and of the two `Display` functions), whose contracts are discharged by the code. The
walks' starts are just after the last call before the message, so the argument objects that the callees (`pretty_integer`) build are premises at the start of the
walk, to be given by the proof of the code before it.
-/
