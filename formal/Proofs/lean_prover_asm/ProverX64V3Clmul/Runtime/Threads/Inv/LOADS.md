# Every load of the pool's code, by view class

Written by `scripts/load-classes.py` (run it from `formal/Proofs/lean_prover_asm`; it exits 1 when a load is in no
class). Regions: the workers' loop `W` (`Closure0Closure1Closure12`, its park path at 69-106 and 139-179 included),
`drain` `D`, one site's dispatch `E` (`execute_once`, directives 231-450: the head, the opening, the wake loop, the
join and the release; all 71 dispatches share the kit's head and tail shapes), and the two other wake loops, `X`
(`XWake`'s `xwakeSeg`) and `K` (`SkipSite`, `ProverProveLayer`).

The classes, and what the invariant says of a view there:

- **private**: the thread's stack, TLS and `errno`, and a worker's `Thread`'s two `Arc` counts (the first 16 bytes
  of its record) (`Cls.pv`). A step reads them from its state's copy (`Cls.sm`, `Priv.sm`). No other thread touches
  the counts inside the window or after `out`: thread 0 made the `Thread` before S0; its three wake loops read only
  the parker word `+40`, through the handle it loaded (`E` 438, `X` 154, `K` 5111: `unpark` takes `&self`, no
  clone); `drain` and the dispatch never load the record; thread 0 drops its handle only at the pool's teardown,
  outside the run.
- **tracked**: the pool's words (`Site.Trk`). Their values are the protocol's, in `Pub`/`Pre`.
- **read-only** (the class owed next, `Cls.ro` with fixed values): `p+576`/`p+584` (the array's pointer and length),
  the job `p+512..535` (fixed from before S0 to the window's end, so it belongs to the site), the job's vtable,
  `TOPOLOGY`, `POOL` and the GOT slots.
- **own**: worker `i`'s bytes (`x64Own`). The worker writes them; thread 0 reads the parked byte and xchg's the
  parker word. The parked byte's value only picks a branch, but that branch decides whether a wake is owed, which
  is `hw`'s business. The owner's xchg is locked, so thread 0's view of the byte is memory's.
- **start-Once** (owed: a `ShW` whose owner is a worker's START, `once_mem` the instance): slot `j`'s `Once` word
  (+8) and the handle it publishes (+0). In every wake loop thread 0 reads the `Once` word first (`E` 433, `X` 149,
  `K` 5106), tests it (`E` 434) and skips the slot unless it is `0` (`E` 435). It reads the handle only after that
  (`E` 436, `X` 152, `K` 5109), so `pub_view` gives it the handle.
- **start**: the start's relational slot (`.start`).
- **excluded**: a path no phase stands on. `W` 116-131 is taken only when `id::ID` is 0 or `CURRENT` ≤ 2. Both are
  private TLS that a started worker has set: `CURRENT` by the start's `init_current`, while `ID ≠ 0` is owed by the
  start slot (HANDOFF 4f). `D` 124-211 are landing pads, reached only by unwinding, which `noPanic` excludes.
- **before S0 / after out / no dispatch**: thread 0's code outside the invariant's window.

## After `out`: what a free worker reads, and what keeps it from thread 0

After `out`, thread 0 runs code that belongs to no site, bound only by `Disc` over `IdleW` (`BetweenRun.lean`:
`IdleBytes` (Design), `L.statics`, the counter and `exited`). A free worker (idle, gated, parked, or still in its
start: `exited` counts only the workers that joined) reads:

| bytes | read at | kept by |
| --- | --- | --- |
| its stack, TLS (`CURRENT`, `id::ID`, `WORKER_ID`, `IN_TASK`), `errno` | everywhere | `IdleBytes` (the worker's TLS, `errno`, stack) and `Cls.sm` |
| generation `p` | W 51, 63, 76, 103, 191, 207 | `IdleBytes` (`InRange L.p 8`) |
| entry word `p+256` | W 195, 201 (gated) | `IdleBytes` (`poolEntry`) |
| exited `p+384` | W 205 (the exit's own `lock inc`) | `IdleW` (`poolExited`) |
| array pointer and length `p+576..591` | W 14, 21 (start), 69, 72, 95, 98 (park path) | **NONE**: the NAMED hypothesis of `PoolOk` ("thread 0 keeps `p+576..591` after `out`"), on BETWEEN's ledger; `IdleBytes` gains it in the seam's trusted group (plan owner) |
| slot `i`: handle +0, `Once` +8, parked byte +16 | W 31, 244 (start), 75, 102 | `IdleBytes` (`InRange L.wp (workerBytes * L.T)`) |
| the record `h`: `Arc` counts (+0, +8, private), parker word (+40, own) | W 27, 39, 83, 86, 89, 139, 145, 154, 160, 261, 274 | `IdleBytes` (`L.record i`, `threadBytes` = 48): `h = L.record i` because the loop's facts say `CURRENT = L.record i + 16` (`LoopOk`; the start ghost establishes it at a worker's first loop entry, HANDOFF 4f) |
| GOT slots (`syscall`, `__errno_location`, `pthread_setspecific`), `COUNTER`, `DTORS`, the start's statics | W 48, 49 (start); 116-184 (excluded path) | `L.statics` ⊆ `IdleW` (their docstring lists them) |
| `TOPOLOGY`, the job `p+512..535`, the vtable, the counter | `drain` only | not read at a free phase (`drain` runs only joined; `roF` leaves them out) |

| region | directive | operand | class | what |
| --- | --- | --- | --- | --- |
| W | 14 | `[r14+584]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 21 | `[r14+576]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 24 | `[rax+@_RNvNtNtCs8ZKwes1zzDd_3std6thread7current7CURRENT@DTPOFF]` | private | TLS (`WORKER_ID`, `IN_TASK`, `CURRENT`) |
| W | 27 | `[rax+-16]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 31 | `[r13+8]` | start | slot `i`'s `Once` +8 |
| W | 36 | `[rsp+24]` | private | stack |
| W | 39 | `[rdi+0]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 48 | `[rip:syscall@GOTPCREL]` | read-only | GOT slot |
| W | 49 | `[rip:__errno_location@GOTPCREL]` | read-only | GOT slot |
| W | 51 | `[r14+0]` | tracked | generation `p` |
| W | 63 | `[r14+0]` | tracked | generation `p` |
| W | 69 | `[r14+584]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 70 | `[rsp+8]` | private | stack |
| W | 72 | `[r14+576]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 74 | `[rsp+56]` | private | stack |
| W | 75 | `[rax+rdx*W64+16]` | own | parked byte, slot `i` + 16 (thread 0 reads it) |
| W | 76 | `[r14+0]` | tracked | generation `p` |
| W | 79 | `[rsp+16]` | private | stack |
| W | 80 | `[rax+0]` | private | TLS (`CURRENT`, `id::ID`, through `[rsp+16]`/`[rsp+48]`) |
| W | 83 | `[r12+-16]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 86 | `[r12+40]` | own | parker word `h+40` (also thread 0's wake) |
| W | 89 | `[r12+0]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 90 | `[rsp+64]` | private | stack |
| W | 95 | `[r14+584]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 96 | `[rsp+8]` | private | stack |
| W | 98 | `[r14+576]` | read-only | array pointer/length `p+576`/`p+584` |
| W | 101 | `[rsp+56]` | private | stack |
| W | 102 | `[rcx+rsi*W64+16]` | own | parked byte, slot `i` + 16 (thread 0 reads it) |
| W | 103 | `[r14+0]` | tracked | generation `p` |
| W | 110 | `[rsp+16]` | private | stack |
| W | 112 | `[rsp+48]` | private | stack |
| W | 113 | `[rax+0]` | private | TLS (`CURRENT`, `id::ID`, through `[rsp+16]`/`[rsp+48]`) |
| W | 116 | `[rip:_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER]` | excluded | `ThreadId::new` (only when `id::ID` is 0) |
| W | 122 | `[rip:_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER]` | excluded | `ThreadId::new` (only when `id::ID` is 0) |
| W | 124 | `[rsp+48]` | private | stack |
| W | 131 | `[rip:_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS]` | excluded | `DTORS` (only on `Thread::new`'s path, `CURRENT` ≤ 2) |
| W | 135 | `[rip:pthread_setspecific@GOTPCREL]` | read-only | GOT slot |
| W | 139 | `[r12+0]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 143 | `[rsp+16]` | private | stack |
| W | 145 | `[r12+40]` | own | parker word `h+40` (also thread 0's wake) |
| W | 154 | `[r13+0]` | own | parker word `h+40` (also thread 0's wake) |
| W | 160 | `[r13+0]` | own | parker word `h+40` (also thread 0's wake) |
| W | 163 | `[rsp+24]` | private | stack |
| W | 177 | `[rax+0]` | private | `errno` (`__errno_location`'s answer) |
| W | 184 | `[rip:pthread_setspecific@GOTPCREL]` | read-only | GOT slot |
| W | 191 | `[r14+0]` | tracked | generation `p` |
| W | 195 | `[r14+256]` | tracked | entry word `p+256` |
| W | 201 | `[r14+256]` | tracked | entry word `p+256` |
| W | 205 | `[r14+384]` | tracked | exited `p+384` |
| W | 207 | `[r14+0]` | tracked | generation `p` |
| W | 216 | `[rsp+8]` | private | stack |
| W | 220 | `[rsp+8]` | private | stack |
| W | 244 | `[r13+8]` | start | slot `i`'s `Once` +8 |
| W | 258 | `[rsp+24]` | private | stack |
| W | 261 | `[rax+0]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| W | 263 | `[rsp+24]` | private | stack |
| W | 274 | `[r12+0]` | private | `Arc` count of `h` (from `CURRENT`; the worker's record's first 16 bytes, `x64Pv`) |
| D | 8 | `[rdi+512]` | read-only | the job `p+512..535` (per site) |
| D | 12 | `[rdi+520]` | read-only | the job `p+512..535` (per site) |
| D | 13 | `[rdi+528]` | read-only | the job `p+512..535` (per site) |
| D | 14 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY+16]` | read-only | `TOPOLOGY` and its `Once` word |
| D | 18 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY]` | read-only | `TOPOLOGY` and its `Once` word |
| D | 19 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY+8]` | read-only | `TOPOLOGY` and its `Once` word |
| D | 20 | `[rbx+128]` | tracked | counter `p+128` |
| D | 48 | `[rbx+128]` | tracked | counter `p+128` |
| D | 54 | `[r13+40]` | read-only | the vtable's `call` word |
| D | 57 | `[rbx+128]` | tracked | counter `p+128` |
| D | 84 | `[rbx+128]` | tracked | counter `p+128` |
| D | 93 | `[rbx+128]` | tracked | counter `p+128` |
| D | 130 | `[rbx+544]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 132 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 138 | `[rbx+548]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 142 | `[rbx+552]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 150 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 155 | `[r14+0]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 170 | `[rip:syscall@GOTPCREL]` | read-only | GOT slot |
| D | 174 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | excluded | landing pad (unwinding; `noPanic`) |
| D | 181 | `[rbx+548]` | excluded | landing pad (unwinding; `noPanic`) |
| E | 244 | `[rax+@_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF]` | private | TLS `IN_TASK` |
| E | 249 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY+16]` | read-only | `TOPOLOGY` and its `Once` word |
| E | 255 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY]` | read-only | `TOPOLOGY` and its `Once` word |
| E | 256 | `[rip:_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY+8]` | read-only | `TOPOLOGY` and its `Once` word |
| E | 259 | `[rip:_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL+8]` | read-only | `POOL` and its `Once` word |
| E | 263 | `[rip:_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL]` | read-only | `POOL` and its `Once` word |
| E | 267 | `[r15+536]` | before S0 | the opening up to its tail (`SitePrem.tail`): not in the invariant |
| E | 269 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | before S0 | the opening up to its tail (`SitePrem.tail`): not in the invariant |
| E | 275 | `[r15+540]` | before S0 | the opening up to its tail (`SitePrem.tail`): not in the invariant |
| E | 289 | `[r15+0]` | tracked | generation `p` (the bump) |
| E | 290 | `[r15+584]` | read-only | array length `p+584` |
| E | 300 | `[r15+256]` | tracked | entry word `p+256` (the close) |
| E | 307 | `[r15+256]` | tracked | entry word `p+256` (the close) |
| E | 311 | `[r15+384]` | tracked | exited `p+384` (the wait) |
| E | 317 | `[r15+384]` | tracked | exited `p+384` (the wait) |
| E | 324 | `[r15+544]` | after out | the release: after `out`, not in the invariant |
| E | 325 | `[rsp+40]` | private | stack |
| E | 326 | `[rsp+32]` | private | stack |
| E | 328 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | after out | the release: after `out`, not in the invariant |
| E | 334 | `[r15+548]` | after out | the release: after `out`, not in the invariant |
| E | 338 | `[r15+552]` | after out | the release: after `out`, not in the invariant |
| E | 339 | `[r15+560]` | after out | the release: after `out`, not in the invariant |
| E | 343 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | after out | the release: after `out`, not in the invariant |
| E | 349 | `[r14+0]` | after out | the release: after `out`, not in the invariant |
| E | 352 | `[rsp+16]` | private | stack |
| E | 355 | `[rip:_RNvNtNtCs8ZKwes1zzDd_3std9panicking11panic_count18GLOBAL_PANIC_COUNT]` | after out | the release: after `out`, not in the invariant |
| E | 361 | `[rsp+24]` | private | stack |
| E | 362 | `[rsi+0]` | after out | the release: after `out`, not in the invariant |
| E | 379 | `[rsp+8]` | private | stack |
| E | 382 | `[rsp+1488]` | private | stack |
| E | 383 | `[rsp+112]` | private | stack |
| E | 387 | `[rip:.Lanon.607ba1a7bd7acfc380732952602b524f.15]` | no dispatch | the inline path (fewer than two tasks) |
| E | 388 | `[rsp+800]` | private | stack |
| E | 413 | `[rip:malloc@GOTPCREL]` | no dispatch | the inline path (fewer than two tasks) |
| E | 419 | `[r15+576]` | read-only | array pointer `p+576` |
| E | 421 | `[rip:syscall@GOTPCREL]` | read-only | GOT slot |
| E | 430 | `[r12+rbp*W8+40]` | own | slot `j`'s parked byte (worker `j`'s; the value picks the branch) |
| E | 433 | `[r12+rbp*W8+32]` | start-Once | slot `j`'s `Once` word (worker `j`'s start completes it) |
| E | 436 | `[r12+rbp*W8+24]` | start-Once | slot `j`'s handle, published by that `Once`: read only at `0` (the test at 434, skip at 435) |
| E | 438 | `[rsi+40]` | own | worker `j`'s parker word (the handle + 40) |
| X | 135 | `[r13+576]` | read-only | array pointer `p+576` |
| X | 137 | `[rip:syscall@GOTPCREL]` | read-only | `syscall`'s GOT slot |
| X | 146 | `[r14+r12*W8+40]` | own | slot `j`'s parked byte (worker `j`'s; the value picks the branch) |
| X | 149 | `[r14+r12*W8+32]` | start-Once | slot `j`'s `Once` word (worker `j`'s start completes it) |
| X | 152 | `[r14+r12*W8+24]` | start-Once | slot `j`'s handle, published by that `Once`: read only at `0` (the test at 150, skip at 151) |
| X | 154 | `[rsi+40]` | own | worker `j`'s parker word (the handle + 40) |
| K | 5093 | `[r13+576]` | read-only | array pointer `p+576` |
| K | 5103 | `[r14+r15*W8+40]` | own | slot `j`'s parked byte (worker `j`'s; the value picks the branch) |
| K | 5106 | `[r14+r15*W8+32]` | start-Once | slot `j`'s `Once` word (worker `j`'s start completes it) |
| K | 5109 | `[r14+r15*W8+24]` | start-Once | slot `j`'s handle, published by that `Once`: read only at `0` (the test at 5107, skip at 5108) |
| K | 5111 | `[rsi+40]` | own | worker `j`'s parker word (the handle + 40) |
| K | 5119 | `[rip:syscall@GOTPCREL]` | read-only | `syscall`'s GOT slot |

0 load(s) in no class.
