module

public import ProverX64V3Clmul.Runtime.RealRun.CallImage
public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.HrkCalls
public import ProverAsm.Model.Segments.EventsFit
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem

/-!
# P.05 and P.09/P.10 on a record: one call of Prove

`pool_at_run_masked` (P.05, `Execute/ExecOnce/RowsMasked.lean`) and `BuildEach` (P.09 and P.10: the statement of
`prove_build_each`, `Shim/P0910/BuildStatement.lean`) take the same premises at Prove's call; `BuildEach` adds the placements of
`execute_once`, `segments::run` and `execute`'s memory walk, `md.Ok x.adv`, and the execution `r` itself.

**One stop**: `call`, the first arrival at the entry of `leanvm_prover_prove`: the first call of the process. A later call has a pool, a `TABLE` and an `M` from the calls before it:
its checks are not written, and `call` is never one.

**Ghosts**, of the context `b : Shim.Ctx` and the call (`CallImage.lean`):
- `b.k`, `cd`, `k`, `ks`, `ke`: the placements on the record's host. `b.m0`: the state at `call`.
- `b.S`: the mapped bytes below the frame, 8 kept back. `b.rt.budget`: `callBudget`. `Sc`, `Sw`, `S`: the least that the inequalities allow. `b.σ₀`: `Stop.σC`.
- `b.buf`, `b.cap`: the output's buffer, read from the struct at RSI. `x`: the input, decoded from RDI's 192 bytes; `R`: the input's areas, as far as they are data memory (`InMem`).
- `tb`: the thread's FS base; `cell`: its `WORKER_ID`; `off`: `SCRATCH`'s `@DTPOFF`; `M`: the dispatcher's own thread-locals (`OwnThread`); `t = none`.
- `szs`, `secs`, `sp`, `sq`, `sv`: three sections at the labels that the premise names (`callSecs`). `md`: `.alloc`, which asks `eventsFit x.adv`. `ex`: the statement's executor's run of `x`. `r 0`: the state at `call`.

`LegalCall`, `ExecOnlyAt` and `hMx` have the checks of the image, the statics' first values and the caller's part (`callParts`), from which `CallImageOf.lean` proves them.

**Not checked**: the contracts of the library; the runtime's invariant, a model choice; `Trace r`; `ReplayParts`, which `ProverEnd.replay_of_execute` proves of each run of the executor.

**P.09/P.10 and the random bytes.** The row takes `HrkCallsOn r b.rt b.rt.budget e V` and `PathMaskAt b.m0.dmem` in the place of `RandomStateMasked`. `PathMaskAt` is checked at `call` (`pathMask_of`). `HrkCallsOn` is a contract over all states, so its keys stay `not checked`; the evidence is the `+` checks of `Rows/HrkCalls.lean`, one set for each call of `getrandom`, `syscall`, `read`, `open64` and `__errno_location` in the pinned code, on the real return of each.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64

@[expose] public section

def proveSym : String := "leanvm_prover_prove"

/-- The decoded input's shape and `R`'s regions, as ghosts. -/
def inputGhosts (D : InputDec) : String :=
  s!"x: logSize {D.x.prog.logSize}, {D.x.adv.hints.length} hint pcs, {D.x.adv.streams.length} streams, " ++
    s!"mainFrame {D.x.adv.mainFrame}, rho {D.x.rho}; R = {D.regs.map fun r ↦ (r.1.toNat, r.2)}"

/-- A check on the input decoded from RDI's words at `call` (`decodeInput`). -/
def onInput (name : String) (f : Stop → InputDec → Bool) : Premise :=
  { name := name, stops := ["call"], check := fun c ↦ c.at "call" fun s ↦
    match decodeInput s (s.reg .rdi) with
    | .error e => (.fails s!"rdi = {(s.reg .rdi).toNat}: {e}", "")
    | .ok D => (verdictOf (f s D) s!"rdi = {(s.reg .rdi).toNat}, {inputGhosts D}", inputGhosts D) }

/-- The parts of `callParts` that `sel` takes: the text of a failure names the parts. -/
def onCallParts (name : String) (sel : String → Bool) : Premise :=
  { name := name, stops := ["call"], check := fun c ↦ c.at "call" fun s ↦ c.onHost fun h ↦ letI : Host := h
    match decodeInput s (s.reg .rdi) with
    | .error e => (.fails s!"rdi = {(s.reg .rdi).toNat}: {e}", "")
    | .ok D =>
      let g := s!"b.S = {callStack s}, buf = {(outBuf s).1.toNat}, cap = {(outBuf s).2}, tb = {(s.tbs 0).toNat}, M: the own thread-locals, t = none, {(s.liveBV.getD []).length} live blocks"
      match (callParts c.rcd s D).filter fun p ↦ sel p.1 && !p.2 () with
      | [] => (.holds, g)
      | bad => (.fails (", ".intercalate (bad.map (·.1))), g) }

/-- The library's stack `b.rt.budget`: chosen, as `libStack` of the other rows. -/
def callBudget : Nat := 2048

/-- `SegRun.workerFrame`, `WalkMem.walkFrame`, `segRunFrame` and `execute_once`'s `frameSize` (their modules import the executor's proofs; `CallImageOf.lean` checks the numbers). -/
def callFrames : List Nat := [2096, 2688, 5136, 2896]

def callSc : Nat := callBudget + 6128
def callSw : Nat := max (callSc + 2096) (callBudget + 51888)
def callS : Nat := callSc + 2096 + drainFrame + 232 - 2688

/-- An inequality of the model's stacks, at the numbers chosen. -/
def stackLe (name : String) (a b : Stop → Nat) : Premise :=
  atStop "call" name (fun s ↦ decide (a s ≤ b s)) (fun s ↦ s!"{a s} > {b s}") s!"b.rt.budget = {callBudget}, Sc = {callSc}, Sw = {callSw}, S = {callS}, b.S: the mapped stack below the frame"

/-- The names of the premises, in P.09's statement and in P.05's. -/
def callKeys : List (String × String) := [("ListPlaced", "hl"), ("MorePlaced", "hm"), ("Placed", "hp"), ("Placed#2", "hcd"), ("BuildRunLink", "L"), ("LayoutSecs", "E"), ("ExecLink", "hlk"),
  ("ExecOnlyAt", "hxo"), ("Ne", "hT0"), ("GetenvDbgProfSpec", "hge"), ("le", "h1"), ("le#2", "h2"), ("le#3", "h3"), ("LegalCall", "I"), ("forall", "hMx"),
  ("ValidInput", "hv"), ("le#4", "le"), ("le#5", "le#2"), ("RandomStateMasked", "hrk"), ("execute", "hex"), ("ReplayParts", "hparts")]

/-- The premises that the two share, at the stop `call`, by P.09's names; `B`: the name of the library's premise. -/
def proveCallPremises (B : String) : List Premise := contractsOf s!"{B}.contracts" ++ [
  stackLe s!"{B}.contracts.Contracts.RuntimeFits" (fun _ ↦ callBudget) fun _ ↦ callS + 5136 + 2896,
  atHost "call" s!"{B}.contracts.Contracts.eq_cell" (fun h s ↦ letI : Host := h; mappedAtB s (s.tbs 0 + addrOf workerIdDtpoffLabel) 8)
    (fun h s ↦ letI : Host := h; s!"cell = {(s.tbs 0 + addrOf workerIdDtpoffLabel).toNat} is not mapped") "cell := the thread's WORKER_ID, by the program's DTPOFF",
  placedPremise "Placed" ProverX64V3Clmul.Prove.LeanvmProverProve.code, codeAt proveSym "call",
  placedPremise "Placed#2" ProverX64V3Clmul.Prove.CpuProveExecution.code, codeAt "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution" "call",
  atHost "call" "ListPlaced" (fun h _ ↦ letI : Host := h; proverFunctions.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h; s!"not placed: {(proverFunctions.filter fun F ↦ !placedB F.2).map (·.1)}") s!"{proverFunctions.length} functions",
  atHost "call" "MorePlaced" (fun h _ ↦ letI : Host := h; proverFunctionsMore.all fun F ↦ placedB F.2)
    (fun h _ ↦ letI : Host := h; s!"not placed: {(proverFunctionsMore.filter fun F ↦ !placedB F.2).map (·.1)}") s!"{proverFunctionsMore.length} functions",
  atHost "call" "BuildRunLink" (fun h _ ↦ letI : Host := h; linksB) (fun _ _ ↦ "linksB"),
  atHost "call" "ExecLink" (fun h _ ↦ letI : Host := h; linksB) (fun _ _ ↦ "linksB"),
  atHost "call" "LayoutSecs" (fun h _ ↦ letI : Host := h; layoutSecsB) (fun _ _ ↦ "layoutSecsB") "szs, secs := three sections at the three labels (callSecs)",
  onCallParts "ExecOnlyAt" fun p ↦ p.startsWith "LinkOk" || p.startsWith "FileAt" || p.startsWith "HeldApart",
  atHost "call" "Ne" (fun h _ ↦ letI : Host := h; decide (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)) (fun _ _ ↦ "the label is at 0"),
  .notChecked s!"{B}.df" "a contract of the C library over all states",
  stackLe s!"{B}.build" (fun _ ↦ callBudget + 128448) callStack,
  stackLe s!"{B}.layout" (fun _ ↦ 2 * callBudget + 9936) callStack,
  stackLe s!"{B}.once" (fun _ ↦ callS + 5136 + 2896 + 1696) callStack,
  stackLe s!"{B}.worker" (fun _ ↦ callBudget + 51888) fun _ ↦ callSw,
  .notChecked "GetenvDbgProfSpec" "a contract of the C library over all states",
  stackLe "le" (fun _ ↦ callBudget + 6128) fun _ ↦ callSc,
  stackLe "le#2" (fun _ ↦ callSc + 2096) fun _ ↦ callSw,
  stackLe "le#3" (fun _ ↦ callSc + 2096 + drainFrame + 232) fun _ ↦ callS + 2688,
  onCallParts "LegalCall" fun _ ↦ true,
  onCallParts "forall" (["LinkOk.off", "HeldApart.cellsOff"].contains ·),
  onInput "ValidInput" fun _ D ↦ validInputB D.x,
  onInput "le#4" fun _ D ↦ decide (1 ≤ D.x.rho),
  onInput "le#5" fun _ D ↦ decide (D.x.rho ≤ 4),
  .notChecked "RandomStateMasked" "a contract of the C library over all states",
  onInput "execute" fun _ D ↦ (LeanVM.Prover.Exec.execute D.x.prog D.x.input D.x.adv).isOk,
  .notChecked "ReplayParts" "a statement on the model: of the statement's executor alone; ProverEnd.replay_of_execute proves it, with Rp, of each of its runs"]

/-- **P.05**, `pool_at_run_masked`: its premises on the state at the call. The states that its conclusion speaks of (the keys `c1:…`) are not checked here. -/
def p05 : Row where
  id := "P.05:pool_at_run_masked"
  thm := "ProverX64V3Clmul.Execute.ExecOnce.pool_at_run_masked"
  work := ["P.05"]
  stops := [{ id := "call", sym := some proveSym, directive := some 0 }]
  premises := (proveCallPremises "B").map (Premise.renameTo callKeys) ++ [
    .notChecked "c1:*" "free: S', σ, m: the conclusion's own states (`PoolParts` at any state of the pool's setup), bound by its ∀"]

/-- **P.09/P.10**, `BuildEach`.

**Limit:** a stop excludes, at the places from the last cut up to it, the next cut with its claim, not the cut's address: a run that is at
1856, 2009 or 2656 without the claim there and fails an allocation later meets this theorem's stop arm. Excluding the address needs the
library's stopping contracts (`SpecOrStop`) to keep the caller's frame up to the stop, which they do not say. -/
def p0910 : Row where
  id := "P.09/P.10:BuildEach"
  thm := "ProverAsm.Wave0.Build.BuildEach"
  work := ["P.09", "P.10"]
  stops := [{ id := "call", sym := some proveSym, directive := some 0 }] ++ hrkStops
  premises := (proveCallPremises "ProveLibraryDf").filter (·.name != "RandomStateMasked") ++ [
    atStop "call" "CallRule" callRuleB fun s ↦ s!"rsp {s.reg .rsp}, df {s.df}",
    .notChecked "HrkCallsOn.errno" "a contract over all states",
    .notChecked "HrkCallsOn.getrandom" "a contract over all states: checked call by call on the run by the `+ HrkCallsOn.` premises",
    .notChecked "HrkCallsOn.syscall" "a contract over all states: checked call by call on the run by the `+ HrkCallsOn.` premises",
    .notChecked "HrkCallsOn.read" "a contract over all states: checked call by call on the run by the `+ HrkCallsOn.` premises",
    .notChecked "HrkCallsOn.open64" "a contract over all states: checked call by call on the run by the `+ HrkCallsOn.` premises",
    pathMaskPremise "call" "PathMaskAt",
    placedPremise "Placed#3" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code, codeAt "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once" "call",
    placedPremise "Placed#4" ProverX64V3Clmul.Execute.SegmentsRun.code, codeAt "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments3run" "call",
    placedPremise "Placed#5" ProverX64V3Clmul.Execute.ExecuteMem.code, codeAt "_RINvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4walkNtB2_3MemEB6_" "call",
    onInput "Ok" fun _ D ↦ ProverAsm.Model.Segments.eventsFit D.x.adv,
    .notChecked "Trace" "a contract over all steps: the record has stops, not each step",
    atHost "call" "eq_r" (fun h s ↦ letI : Host := h; (placeOf ProverX64V3Clmul.Prove.LeanvmProverProve.code).any (pcB s)) (fun _ s ↦ s!"pc {s.pc}") "r 0 := the state at the stop"] ++ hrkPremises

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
