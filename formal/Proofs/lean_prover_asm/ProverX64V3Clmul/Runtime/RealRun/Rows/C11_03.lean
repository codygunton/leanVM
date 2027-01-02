module

public import ProverX64V3Clmul.Runtime.RealRun.CutState
public import ProverX64V3Clmul.Runtime.RealRun.Rows.ExecuteStops
public import ProverX64V3Clmul.Runtime.RealRun.Rows.P05P0910

/-!
# C11.03: Execute's own code after `cpu::execute::execute` returned a run

`WriteExecuteResult` (`Shim/C11/WriteExecuteTarget.lean`), which is `SuccessReturns` of Execute's join: from the return of `cpu::execute::execute` with a run, Execute writes the run's words, or only their number, and returns.

**Two traces of its own**, `execute-plain` and `execute-keccak`: the standard ones do not call this entry. **Four stops**: Execute's entry, the entry of `cpu::execute::execute`, the return of this call, and Execute's return.

**Ghosts**: `c.m`: the state at the entry; `c.x`, `c.R`: the input there; `c.buf`, `c.cap`: the output's buffer, in words of 8 bytes. `m2`: the state at the call. `st`: the state at its return. `k`: the placement. `c.n`, `c.Sw`, `c.rt`, `c.σ`, `c.M`, `c.t`, `c.pool`, `σ`, `M`, `t`, `p`, `bl`, `e` have no value here.

**Open**: most of `Legal`, and of `AtExecute` all but the arguments and the buffer, `Ran` and `ExecuteBack` have no check. So the row is no pass.

**What a run shows beside the premises** (`+`): the result's slot has a run and no fault, and at Execute's return the output has the number of the words that the buffer's first three words give, with status 0. The buffer is large enough in both traces: status 3 is not seen.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64

@[expose] public section

def execIn : String := "leanvm_prover_execute@0"
def coreIn : String := "cpu_execute@0"
def coreRet : String := "ret<cpu_execute@0"
def execRet : String := "ret<leanvm_prover_execute@0"

/-- A check on the input at Execute's entry. -/
def onExecInput (name : String) (f : Stop → InputDec → Bool) : Premise :=
  { name := name, stops := [execIn], check := fun c ↦ c.at execIn fun s ↦
    match decodeInput s (s.reg .rdi) with
    | .error e => (.fails s!"rdi = {(s.reg .rdi).toNat}: {e}", "")
    | .ok D => (verdictOf (f s D) s!"rdi = {(s.reg .rdi).toNat}, {inputGhosts D}", inputGhosts D) }

/-- A premise on Execute's entry and the call of `cpu::execute::execute`. -/
def atCore (name : String) (f : Stop → Stop → Bool) (values : Stop → Stop → String) : Premise :=
  { name := name, stops := [execIn, coreIn], check := fun c ↦ c.at execIn fun s ↦ c.at coreIn fun m ↦ (verdictOf (f s m) (values s m), "") }

/-- `c.base`. -/
def execBase (s : Stop) : BitVec 64 := s.reg .rsp - 968#64

def rowC11_03 : Row where
  id := "C11.03"
  thm := "Deployment.C11.Target.WriteExecuteResult"
  work := ["C11.03"]
  traces := ["execute-plain", "execute-keccak"]
  stops := executeStops ++ [{ id := coreRet, after := some coreIn, ret := true }]
  premises := [
    atHost execIn "AllPlaced.ListPlaced" (fun h _ ↦ letI : Host := h; proverFunctions.all fun F ↦ placedB F.2) fun h _ ↦ letI : Host := h; s!"not placed: {(proverFunctions.filter fun F ↦ !placedB F.2).map (·.1)}",
    atHost execIn "AllPlaced.MorePlaced" (fun h _ ↦ letI : Host := h; proverFunctionsMore.all fun F ↦ placedB F.2) fun h _ ↦ letI : Host := h; s!"not placed: {(proverFunctionsMore.filter fun F ↦ !placedB F.2).map (·.1)}",
    placedPremise "Placed" ProverX64V3Clmul.Prove.LeanvmProverExecute.code, codeAt "leanvm_prover_execute" execIn,
    onExecInput "Legal.valid" fun _ D ↦ validInputB D.x,
    onExecInput "Legal.input" fun s D ↦ inputAtB s (s.reg .rdi) D,
    { atStop execIn "Legal.output" (fun s ↦ let b := outBuf s; decide (s.reg .rsi ≠ 0) && decide ((s.reg .rsi).toNat % 8 = 0) && mappedAtB s (s.reg .rsi) 32 && decide (b.1 ≠ 0) && decide (b.1.toNat % 8 = 0) && mappedAtB s b.1 (8 * b.2) && noWrapB b.1 (8 * b.2))
      (fun s ↦ s!"rsi {(s.reg .rsi).toNat}, buf {(outBuf s).1.toNat}, cap {(outBuf s).2}") with proved := false },
    { atStop execIn "Legal.width" (fun s ↦ decide ((outBuf s).2 < 2 ^ 32)) (fun s ↦ s!"cap {(outBuf s).2}") "c.cap: the output's second word" with proved := false },
    atStop execIn "Legal.align" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {(s.reg .rsp).toNat}",
    atStop execIn "Legal.df" dfB fun _ ↦ "DF is set",
    atStop execIn "Legal.outWrap" (fun s ↦ noWrapB (s.reg .rsi) 32) fun s ↦ s!"rsi {(s.reg .rsi).toNat}",
    atHost execIn "Legal.execLink" (fun h _ ↦ letI : Host := h; linksB) fun _ _ ↦ "linksB",
    atHost execIn "Legal.tables" (fun h _ ↦ letI : Host := h; decide (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)) fun _ _ ↦ "the label is at 0",
    pathMaskPremise execIn "Legal.mask",
    onExecInput "Legal.fits" fun _ D ↦ ProverAsm.Model.Segments.eventsFit D.x.adv,
    .notChecked "Legal.areas" "open: no check has the runtime's memory for this entry's stack and a buffer of words",
    .notChecked "Legal.out" "open: no check has the runtime's memory for this entry's stack and a buffer of words",
    .notChecked "Legal.buffer" "open: no check has the runtime's memory for this entry's stack and a buffer of words",
    .notChecked "Legal.got" "open: no check is written for this entry",
    .notChecked "Legal.live" "open: no check is written for this entry",
    .notChecked "Legal.apart" "open: no check is written for this entry",
    .notChecked "Legal.inputMapped" "open: no check is written for this entry",
    .notChecked "Legal.inputHole" "open: no check is written for this entry",
    .notChecked "Legal.room" "open: no check is written for this entry's two stacks",
    .notChecked "Legal.run" "open: the checks at Prove's entry are for Prove's stack and a buffer of bytes",
    .notChecked "Legal.kept" "open: the checks at Prove's entry are for Prove's stack and a buffer of bytes",
    .notChecked "Legal.pool" "open: the checks at Prove's entry are for Prove's stack and a buffer of bytes",
    .notChecked "Legal.image" "open: the checks at Prove's entry are for Prove's stack and a buffer of bytes",
    .notChecked "Legal.execOnly" "open: the checks at Prove's entry are for Prove's stack and a buffer of bytes",
    .notChecked "Legal.contracts.Contracts.RuntimeFits" "open: no check is written for this entry",
    .notChecked "Legal.contracts.Contracts.cell" "open: no check is written for this entry",
    .notChecked "Legal.link" "open: no check has the links of both images",
    .notChecked "Legal.thread" "free: the thread pointer of the host, which the theorem takes as the thread's FS base: no record refutes it",
    .notChecked "Legal.back" "open: no check compares the return address with the library's entries",
    .notChecked "Legal.outside" "open: no check compares the return address with each function",
    .notChecked "Legal.contracts.Contracts.MemcpySpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.MemmoveSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.MemsetSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.BcmpSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.MallocSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.CallocSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.ReallocSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.PosixMemalignSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.FreeSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.FutexWakeSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.TlsGetAddrSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.PltJmp" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.Log10Spec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.CxaThreadAtexitSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.TopologyInitSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.PoolInitSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.DrainSpec" "a contract over all states",
    .notChecked "Legal.contracts.Contracts.OnceCallSpec" "a contract over all states",
    .notChecked "Legal.contracts.forall" "a contract over all states",
    .notChecked "Legal.contracts.forall#2" "a contract over all states",
    .notChecked "Legal.library" "a contract over all states",
    .notChecked "Legal.profile" "a contract over all states",
    .notChecked "AtExecute.frame" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.made" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.args" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.memory" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.places" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.loaded" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.built" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.witness" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.copies" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.blocks" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.kept" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.same" "open: no check reads this at the call of cpu::execute::execute",
    .notChecked "AtExecute.mapped" "open: no check reads this at the call of cpu::execute::execute",
    atCore "AtExecute.result" (fun s m ↦ m.reg .rdi == execBase s + 64#64) fun s m ↦ s!"rdi {(m.reg .rdi).toNat}, rsp at the entry {(s.reg .rsp).toNat}",
    atCore "AtExecute.program" (fun s m ↦ m.reg .rsi == execBase s + 704#64) fun s m ↦ s!"rsi {(m.reg .rsi).toNat}, rsp at the entry {(s.reg .rsp).toNat}",
    atCore "AtExecute.input" (fun s m ↦ m.reg .r8 == execBase s + 656#64) fun s m ↦ s!"r8 {(m.reg .r8).toNat}, rsp at the entry {(s.reg .rsp).toNat}",
    { atCore "AtExecute.out" (fun s m ↦ m.reg .r15 == s.reg .rsi && wordAtB m (s.reg .rsi + 16#64) 8 0 && wordAtB m (s.reg .rsi + 24#64) 8 0) fun s m ↦ s!"r15 {(m.reg .r15).toNat}, rsi at the entry {(s.reg .rsi).toNat}" with proved := false },
    -- `sameOff_of` (`CutStateOf.lean`) with no free region.
    atCore "AtExecute.buffer" (fun s m ↦ sameOffB s m [] (outBuf s).1 (8 * (outBuf s).2)) fun _ _ ↦ "a byte of the output's buffer changed before the call of cpu::execute::execute",
    .notChecked "Ran" "open: no check relates the run in the slot to the executor's run of the program",
    { name := "BackFrom", stops := [coreIn, coreRet], proved := false, check := fun c ↦ c.at coreIn fun m ↦ c.at coreRet fun f ↦
      (verdictOf (f.pc == wordVal m (m.reg .rsp) 8 && f.reg .rsp == m.reg .rsp + 8#64) s!"pc {f.pc}, rsp {(f.reg .rsp).toNat}; rsp at the call {(m.reg .rsp).toNat}", "") },
    .notChecked "ExecuteBack" "open: no check reads what the call leaves of the runtime and of the shared memory",
    { name := "+ the result's slot has a run", stops := [coreIn, coreRet], check := fun c ↦ c.at coreIn fun m ↦ c.at coreRet fun f ↦ let w := wordVal f (m.reg .rdi) 8; (verdictOf (w != 2 ^ 64 - 1) s!"word 0 is {w}: a fault", "") },
    { name := "+ at the return: status 0, and the number of the words", stops := [execIn, execRet], check := fun c ↦ c.at execIn fun s ↦ c.at execRet fun e ↦
      let b := outBuf s; let n := wordVal e (s.reg .rsi + 16#64) 8; let w := fun (i : Nat) ↦ wordVal e (b.1 + BitVec.ofNat 64 (8 * i)) 8; let rax := (e.reg .rax).toNat % 2 ^ 32
      (verdictOf (rax == 0 && decide (n ≤ b.2) && n == 3 + 3 * w 1 + w 2 && wordVal e (s.reg .rsi + 24#64) 8 == 0) s!"status {rax}, number {n}, first words {w 0}, {w 1}, {w 2}", s!"{n} words of {b.2}: {w 0} cycles, {w 1} cells, {w 2} unwritten reads") }]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
