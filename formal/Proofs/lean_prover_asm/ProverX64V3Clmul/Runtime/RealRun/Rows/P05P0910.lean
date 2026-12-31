module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverX64V3Clmul.Runtime.RealRun.Rows.HrkCalls
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Runtime.RealRun.Input

/-!
# P.05 and P.09/P.10 (form B) on a record: one call of Prove

`pool_at_run_masked` (P.05, `Execute/ExecOnce/RowsMasked.lean`) and `BuildEach` (P.09 and P.10, form B: the statement of
`prove_build_each`, `Shim/P0910/BuildStatement.lean`) take the same premises at Prove's call; `BuildEach` adds the placements of
`execute_once`, `segments::run` and `execute`'s memory walk, `md.Ok x.adv`, and the execution `r` itself.

**One stop**: `call`, the entry of `leanvm_prover_prove` (directive 0), the arrival of the call to check (the first, or a later one
with `nth`: a later call is the one with a pool and with `M`, `t` from the earlier calls). `r` (BuildEach) is the record's run
from there: a record has stops, not each step, so `Trace r` and `r 0 = ⟨b.m0, …⟩` are what the record is of, not checked.

**Ghosts**, of the context `b : Shim.Ctx` and the call:
- `b.k`, `cd`, `k`, `ks`, `ke`: the placements on the record's host. `b.m0`: the state at `call`.
- `b.S`: the callees' stack, chosen as the mapped bytes below the frame (`RSP - frameSize` down to the thread's stack mapping's
  `lo`, as much as `StackOk` needs); `S`, `Sc`, `Sw`: the model's stacks, chosen; `b.rt`, `b.σ₀`: the model's runtime, `σ₀`'s live
  blocks from `stop.live` when the record traces the heap.
- `b.buf`, `b.cap`: the output's buffer, read from the output's struct at RSI. `x`: the input, decoded from RDI's 192 bytes
  (program, public input, advice, rate); `R`: the input's areas (its vectors' buffers).
- `tb`: the thread's `fs_base`; `cell = tb + dtpoff(WORKER_ID)`; `off = dtpoff(SCRATCH)` (`image.json`'s `dtpoff`).
- `M`, `t`: what earlier calls left: at the first call `M = ∅`, `t = none` (or `TABLES`' header if built); at a later call the
  pool's and the tables' memory, read from `POOL`'s and `TABLES`' words.
- `ex`, `Rp`: the statement's executor's run of `x` (computed from `x`, not from the record).

**What stays `not checked`, by kind.** A contract holds over all states and no run decides it; a model choice is a ghost the
theorem quantifies and the row picks; the rest are state premises whose check is not written yet (the check it needs in
brackets). `InputAt` and `ValidInput` are checked (`inputAtB`, `validInputB`); so are the placements, `StackOk`, RSP's
alignment and DF.

| premise | kind |
|---|---|
| `ProveLibrary` (RuntimeContracts, DfKept, stacks) and `RandomStateMasked` for P.05, `ProveLibraryDf` (RuntimeContracts, LibDf, stacks) and `HrkCallsOn` for P.09/P.10, `GetenvDbgProfSpec` | contract (`HrkCallsOn`: also checked call by call on the run, `Rows/HrkCalls.lean`) |
| the stacks `Sc`, `Sw`, `S`; `M` and `t` (`MemSafe`, `mapped M`, keys off `M`, `hMx`); `Trace r`, `r 0` | model choice |
| `notOwn`, `GotSlots σ₀`, `RtPre b.rt b.S σ₀ m0` | model choice of `σ₀`; with `σ₀ := Stop.σ`, check not written (`rtPreB`) |
| `ListPlaced`, `MorePlaced` | check not written (`placedB` over the lists) |
| `BuildRunLink`, `ExecLink`, `LayoutSecs`, `addrOf gPowTablesLabel ≠ 0` | check not written (the host's labels and tables) |
| `ExecOnlyAt`, `JumpTableAt`, `HintsJtAt` | check not written (`bytesB` on the read-only objects) |
| `OutputAt` | check not written (`wordAtB` on the output's struct) |
| the objects apart and not wrapping; `GotApart`; the input's areas off the output, buffer, stack; `GotOffStack`, `StartStatics` | check not written (`noWrapB`, `apartB`, `regionsApartB` on `D.regs` and the host's slots) |
| `CallImage` (`LinkOk`, `FileAt`, `LoaderAt`, `HeldApart`) | check not written (`fileAtB`, `slotBoundB`, `linkOkB`) |
| `HoleUnmapped` | check not written (`holeB` exists; not wired) |
| `ReadyCall` | check not written (`wordAtB` on the statics, the threads' `SCRATCH`) |
| `cellEq`, `inputHole`, `inputMapped`, `apart`, `live` | check not written (`dtpoff`, `mappedAtB` on `D.regs`, `apartB`, `stop.live`) |
| `Exec.execute … = .ok ex`, `ReplayFacts`, `ReplayParts`; `md.Ok x.adv` (P.09/P.10) | check not written (the statement's executor on the decoded `x`) |
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def proveSym : String := "leanvm_prover_prove"

/-- **The callees' stack `b.S`, chosen**: every byte of the thread's stack mapping below the frame (`RSP - frameSize` down to the
mapping's `lo`), 8 kept back for the return address of the deepest call. -/
def calleeStack (s : Stop) : Nat :=
  (s.reg .rsp).toNat - ProverX64V3Clmul.Shim.frameSize - s.thread.stackLo - 8

/-- The decoded input's shape and `R`'s regions, as ghosts. -/
def inputGhosts (D : InputDec) : String :=
  s!"x: logSize {D.x.prog.logSize}, {D.x.adv.hints.length} hint pcs, {D.x.adv.streams.length} streams, " ++
    s!"mainFrame {D.x.adv.mainFrame}, rho {D.x.rho}; R = {D.regs.map fun r ↦ (r.1.toNat, r.2)}"

/-- A check on the input decoded from RDI's words at `call` (`decodeInput`). -/
def onInput (name : String) (f : Stop → InputDec → Bool) : Premise :=
  ⟨name, ["call"], fun c ↦ c.at "call" fun s ↦
    match decodeInput s (s.reg .rdi) with
    | .error e => (.fails s!"rdi = {(s.reg .rdi).toNat}: {e}", "")
    | .ok D => (verdictOf (f s D) s!"rdi = {(s.reg .rdi).toNat}, {inputGhosts D}", inputGhosts D)⟩

/-- The premises that the two share, at the stop `call`, with the library's premise `lib` and the premise `keys` on the random keys. -/
def proveCallPremises (lib keys : Premise) : List Premise :=
  placedAt "Placed Prove.LeanvmProverProve.code b.k" ProverX64V3Clmul.Prove.LeanvmProverProve.code proveSym "call" ++
  placedAt "Placed Prove.CpuProveExecution.code cd" ProverX64V3Clmul.Prove.CpuProveExecution.code
    "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution" "call" ++ [
  needs "ListPlaced, MorePlaced (each listed function placed)" "placedB over proverFunctions ++ proverFunctionsMore (one premise per function)",
  needs "BuildRunLink (BuildLink, hrkPathError's address ≠ 0)" "the host's labels (Rec.image.labels/objects)",
  needs "LayoutSecs szs secs sp sq sv (the layout tables' sections)" "the host's tables (Rec.image.tables)",
  needs "ExecLink" "the host's labels",
  needs "ExecOnlyAt b.σ₀ tb (frameSize + b.S) 1 R b.buf b.cap b.m0 (the executor's read-only objects at the entry)"
    "bytesB on each read-only object (tables, vtables) with the host's labels",
  needs "addrOf gPowTablesLabel ≠ 0" "the host's labels",
  lib,
  contract "GetenvDbgProfSpec b.rt b.rt.budget",
  model "b.rt.budget + 6128 ≤ Sc, Sc + workerFrame ≤ Sw, Sc + workerFrame + drainFrame + 232 ≤ S + walkFrame"
    "the model's stacks: chosen",
  -- LegalCall b x R tb cell off M t, by its fields
  onInput "LegalCall.hyp: EntryHyp b x R: InputAt R m0 rdi x (inputAtB, inputAt_of; R = InRegions of the struct and its areas)"
    fun s D ↦ inputAtB s (s.reg .rdi) D,
  needs "EntryHyp: OutputAt m0 rsi b.buf b.cap 1" "outputAtB (wordAtB on the output's struct)",
  ⟨"EntryHyp: StackOk m0 (frameSize + b.S)", ["call"], fun c ↦ c.at "call" fun s ↦
    let n := calleeStack s
    (verdictOf (stackB s (ProverX64V3Clmul.Shim.frameSize + n)) s!"rsp = {(s.reg .rsp).toNat}, stack lo = {s.thread.stackLo}",
      s!"b.S = {n}")⟩,
  ⟨"EntryHyp: RSP ≡ 8 mod 16", ["call"], fun c ↦ c.at "call" fun s ↦
    (verdictOf ((s.reg .rsp).toNat % 16 == 8) s!"rsp = {(s.reg .rsp).toNat}", "")⟩,
  ⟨"EntryHyp: DF clear", ["call"], fun c ↦ c.at "call" fun s ↦ (verdictOf (dfB s) "DF set", "")⟩,
  needs "EntryHyp: JumpTableAt m0 b.k, HintsJtAt m0" "bytesB on the jump tables with the host's labels",
  needs "EntryHyp: the objects (stack, input, output, jump table, buffer) do not wrap and are apart" "noWrapB, apartB on b.objs (Stop.reg)",
  model "EntryHyp: the objects not the runtime's (notOwn), GotSlots σ₀, rt: RtPre b.rt b.S σ₀ m0"
    "σ₀ is the model's runtime: chosen from stop.live",
  needs "EntryHyp: the objects and the hints' jump table apart from the GOT slots (GotApart)" "gotApartB on the host's GOT slots",
  needs "EntryHyp: the input's areas off the output, buffer, stack" "apartB on R's regions",
  needs "EntryHyp: GotOffStack m0 b.S, StartStatics" "the host's GOT slots and statics' labels",
  needs "LegalCall.image: CallImage proveImageAll σ₀ tb off … (LinkOk, FileAt, LoaderAt, HeldApart)"
    "the image's checks: fileAtB (the tables' bytes), loaderAtB (GOT slots bound: slotBoundB), linkOkB",
  needs "LegalCall.hole: HoleUnmapped m0.dmem" "holeB",
  needs "LegalCall.ready: ReadyCall σ₀ tb cell off M t (TOPOLOGY, POOL, the scratch lines, TABLES, the dlog table)"
    "readyB on the statics' words (wordAtB), the threads' SCRATCH; at the first call: POOL uninit",
  model "LegalCall.safe: MemSafe proveImageAll σ₀ M; mapped M; keys off M" "M is chosen from the earlier calls",
  needs "LegalCall.cellEq: cell = tb + dtpoff(WORKER_ID)" "Rec.image.dtpoff and fs_base",
  needs "LegalCall: inputHole, inputMapped (the input's areas mapped, off the hole)" "mappedAtB on R's regions",
  needs "LegalCall.apart: the held memory off the call's bytes; live: the stack off the live blocks" "apartB; stop.live",
  model "hMx: M off execOnly.readOnly" "M is chosen",
  onInput "ValidInput x, 1 ≤ x.rho ≤ 4 (validInputB, validInput_of)" fun _ D ↦
    validInputB D.x && decide (1 ≤ D.x.rho) && decide (D.x.rho ≤ 4),
  keys,
  needs "Exec.execute x.prog x.input x.adv = .ok ex; ReplayFacts, ReplayParts of it" "the statement's executor on the decoded x (compiled)"]

/-- **P.05**, `pool_at_run_masked`. -/
def p05 : Row where
  id := "P.05:pool_at_run_masked"
  thm := "ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_masked"
  stops := [{ id := "call", sym := some proveSym, directive := some 0 }]
  premises := proveCallPremises (contract "ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off (RuntimeContracts, DfKept, stacks)")
    (contract "RandomStateMasked b.rt (b.S - fsz) (startWrites tb) tb (the random keys)")

/-- **P.09/P.10** (form B), `BuildEach`.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say. -/
def p0910 : Row where
  id := "P.09/P.10:BuildEach"
  thm := "ProverAsm.Wave0.Build.BuildEach (prove_build_on)"
  stops := [{ id := "call", sym := some proveSym, directive := some 0 }] ++ hrkStops
  premises := proveCallPremises (contract "ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off (RuntimeContracts, LibDf, stacks)")
    (contract "HrkCallsOn r b.rt b.rt.budget e V (the five functions for random bytes, if a call returns)") ++
    placedAt "Placed Execute.ExecuteExecuteOnce.code k" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code
      "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once" "call" ++
    placedAt "Placed Execute.SegmentsRun.code ks" ProverX64V3Clmul.Execute.SegmentsRun.code
      "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run" "call" ++
    placedAt "Placed Execute.ExecuteMem.code ke" ProverX64V3Clmul.Execute.ExecuteMem.code
      "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB2_3MemEB6_" "call" ++ [
    needs "md.Ok x.adv (for md = .alloc: eventsFit x.adv)" "decide eventsFit on the decoded advice",
    pathMaskPremise "call" "PathMaskAt b.m0.dmem (the 16 bytes of .LCPI1124_0; pathMask_of)",
    model "Trace r, r 0 = ⟨b.m0, addrOf b.k⟩" "the record is of one run from call: its stops, not each step"] ++ hrkPremises

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
