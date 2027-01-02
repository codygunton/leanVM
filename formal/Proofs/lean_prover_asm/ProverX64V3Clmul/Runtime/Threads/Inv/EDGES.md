# Every edge of the pool's code between phases, against Gen.Ev's arms

Written by `scripts/phase-edges.py` (run it from `formal/Proofs/lean_prover_asm`; it exits 1 on an edge without an arm).
The phase table `PHASES` is the x86 `Cls.ph` the classification is built on, at each directive of the workers' loop `W`,
`drain` `D` and one dispatch `E` (`execute_once`): a phase, or alternatives `a|b` the registers pick after a load of a
pool word; `none` (no phase: a claim, an excluded path, a landing pad); `pre` (thread 0 outside the window). In
`drain`, `leave` is `exit` for a worker and `close` for thread 0 (`Cls.wk`, off `drain`'s return address). A callee
outside the regions is read at the phase of its return place. Listed: every edge that changes phase, and every edge
ruled out by a fact (with the fact); an edge that stays in its phase is a stay arm (what it writes is the case's
business, `Inv/LOADS.md`). The rows marked "start ghost" are item 2's; the others' facts are the phase's own (`Cls.sm`,
`RoAg`).

| region | directive | to | how | phases | arm |
| --- | --- | --- | --- | --- | --- |
| W | 16 | W 252 | taken | start→none | infeasible: the start ghost (item 2: the start's relational slot): `WORKER_ID` < the array's length |
| W | 28 | W 282 | taken | start→idle | infeasible: the start ghost (item 2: the start's relational slot): R15 is the TLS block, not `rsp + 32` |
| W | 51 | W 52 | next | start→idle | start→idle (load of the generation) |
| W | 51 | W 52 | next | start→gated | start→gated (load of the generation) |
| W | 63 | W 64 | next | idle→gated | idle→gated (load of the generation) |
| W | 71 | W 214 | taken | idle→none | infeasible: `PlaceFact .idleCF`: CF set (`[rsp+8]` < RSI, the array's length: `LoopOk`, `.idleL` at 70) |
| W | 82 | W 107 | taken | idle→none | infeasible: idle's facts: `CURRENT` = the worker's record + 16, above 2 (private; `LoopOk`, the start ghost sets it, HANDOFF 4f) |
| W | 84 | W 282 | taken | idle→start | infeasible: idle's facts: R15 = `rsp + 32` (set at 47, not written after) |
| W | 91 | W 92 | fall | idle→none | infeasible: idle's facts: ZF clear at 90-91 (the `Arc` count's `lock dec` at 89 leaves it ≥ 1: the count is ≥ 2 from the `lock inc` at 83, `CntFact`), so `drop_slow` (92-93) is at no phase |
| W | 97 | W 218 | taken | idle→none | infeasible: `PlaceFact .idleCF`: CF set (`[rsp+8]` < RSI, the array's length: `LoopOk`, `.idleL` at 96) |
| W | 103 | W 104 | next | idle→gated | idle→gated (load of the generation) |
| W | 191 | W 192 | next | idle→gated | idle→gated (load of the generation) |
| W | 199 | W 190 | taken | gated→idle | gated→idle |
| W | 201 | W 202 | next | gated→take | gated→take (locked step on the entry word) |
| W | 205 | W 206 | next | exit→idle | exit→idle (locked step on exited) |
| W | 207 | W 208 | next | idle→gated | idle→gated (load of the generation) |
| D | 10 | D 105 | taken | take→none | infeasible: take's facts: the job pointer `p+512` is not null (read-only, `RoAg`) |
| D | 16 | D 110 | taken | take→none | infeasible: `TOPOLOGY`'s `Once` word reads complete (read-only, `RoAg`) |
| D | 20 | D 21 | next | take→leave | take→exit/close (a load of the counter) |
| D | 27 | D 113 | taken | take→none | infeasible: `TOPOLOGY`'s count is not 0 (read-only, `RoAg`) |
| D | 48 | D 49 | next | take→got | take→got (the counter's xadd) |
| D | 50 | D 97 | taken | got→leave | got→exit/close (a ticket past the tasks) |
| D | 56 | claim | call of the claim (back at `take`: `Claims.done`) | got→none | got→claim (the call) |
| D | 57 | D 58 | next | take→leave | take→exit/close (a load of the counter) |
| D | 84 | D 85 | next | take→got | take→got (the counter's xadd) |
| D | 86 | D 97 | taken | got→leave | got→exit/close (a ticket past the tasks) |
| D | 92 | claim | call of the claim (back at `take`: `Claims.done`) | got→none | got→claim (the call) |
| D | 93 | D 94 | next | take→leave | take→exit/close (a load of the counter) |
| D | 104 | W 205 | ret | leave→exit | stays |
| D | 104 | E 300 | ret | leave→close | stays |
| E | 286 | E 287 | next | st0→st1 | st0→st1 (store to the counter) |
| E | 287 | E 288 | next | st1→st2 | st1→st2 (store to exited) |
| E | 288 | E 289 | next | st2→bump | st2→bump (store to the entry word) |
| E | 289 | E 290 | next | bump→wake | bump→wake (locked step on the generation) |
| E | 292 | E 560 | taken | wake→(outside) | infeasible: the array's length `p+584` is not 0 (read-only, `RoAg`) |
| E | 296 | E 298 | fall | wake→take | wake→take |
| E | 307 | E 308 | next | close→wait | close→wait (locked step on the entry word) |
| E | 311 | E 312 | next | wait→out | wait→out (load of exited) |
| E | 317 | E 318 | next | wait→out | wait→out (load of exited) |
| E | 428 | E 298 | taken | wake→take | wake→take |

0 edge(s) without an arm.

Arms no edge uses: none.
