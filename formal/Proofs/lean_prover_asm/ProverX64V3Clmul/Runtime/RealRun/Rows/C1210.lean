module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import ProverX64V3Clmul.Execute.ExecOnce.Disp
public import ProverX64V3Clmul.Runtime.RealRun.Pool

/-!
# C12.10 and C12.13 on a record: a pooled site's dispatch head and its join, at `execute_once`'s site

Both theorems are for each site (`DispCode code K`). The instance here is `execute_once`'s (`ExecOnce.Disp.eoD`, `eoK`: head
244, back 300, the wake loop 418..447, the close 301..315, the release 320, the end 381). The other 21 sites are the same row
with their own `K`, `D` and symbol.

**C12.10** (`Deployment.C12.Target.readyDispatchSelection D k c n Sd Sw`): `Placed code k`, `Sd + drainFrame + 8 ≤ c.S`,
`Sw + 8 ≤ c.S`, `FutexWakeSpec Sw`, and at the head `AtHeadK K k c σ lines n st`.
- **One stop** `head`: directive 244 of `execute_once`, the first arrival.
- **Ghosts**: `c : DispCtx`: `base` = RSP + 16 at `head` (the kit's frame, `AtHeadK.rsp`), `X : DispPool` from `POOL`'s and
  `TOPOLOGY`'s words (`p`, `wp`, `T`) and the threads' `fs_base`s (`tbs`, `it` = `tbs 0 + dtpoff(IN_TASK)`, `cell` = `tbs 0 +
  dtpoff(WORKER_ID)`), `rt`, `S`, `lo` the model's; `n` = RBX at `head` (`K.nS`); `σ`, `lines`: the model's runtime (from `stop.live`
  when the record traces the heap) and the threads' scratch lines (each thread's `SCRATCH` words).

**C12.13** (`Deployment.C12.Target.joinedDispatchRelease`): at the wait's entry `m` (`drain`'s entry, `retOf m = k + K.back`),
`before` the memory at the head, `o` the state from which the run is asked.
- **Four stops** of one thread: `call` (directive 299, `execute_once`'s call of `drain`, the first arrival: a dispatch that
  took the pooled route, so `2 ≤ n` and `2 ≤ T`; the first arrival at the head may be an inline dispatch with `n = 1`), `drain`
  (`drain`'s entry, first arrival after `call`, same thread: `m`), `back` (directive 300, `K.back`, first arrival after `call`:
  the theorem's `Eventually` starts at `o`, the state at `drain`), `release` (directive 320, `D.un`, the wait's end, first
  arrival after `call`: the memory that `post` speaks of). A stop cannot look back, so the head of this dispatch is not recorded:
  `n` is RBX at `call` (`eoD.kr = [rbx]` keeps it from the head), and the premises of the head's frame and memory are not checked.
- **`post`'s workers' numbers**: `WorkerIdsSet` at `call` (the head's memory `before` is not recorded) and at `release`, the
  two ends of `post`'s `WorkerIdsSet T wp tbs before → WorkerIdsSet T wp tbs d`. No real caller supplies `post` yet: the `Safe`
  premise is missing state (`Witness/Joint/C1213.lean`), so these checks are the only test of that clause.
- **Ghosts**: `c`, `σ`, `lines` as C12.10; `J`, `μ`, `priv`, `offs`, `kn`, `out`, `expected`: the row's choices (the quiet window's
  invariant and measure are the kit's, `offs` and `kn` the site's table, `out`/`expected` the result's bytes at `back`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def executeOnceSym : String := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once"
def drainSym : String := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- The keys of `AtHeadK K k c σ lines n st` under `pre`, at the head's stop `e`: `c.base := RSP − 16`, `n := RBX` (`K.nS`). -/
def headKeys (pre e : String) : List Premise := [
  atStop e s!"{pre}.df" dfB fun _ ↦ "DF set",
  byChoice s!"{pre}.pc" "st is the stop at directive 244 = eoK.head of execute_once's placement k",
  byChoice s!"{pre}.rsp" "c.base := RSP − 16 at the head",
  needs s!"{pre}.it" "eval of K.itS at the head = tbs 0 + dtpoff(IN_TASK): dtpoff labels of the host (Rec.image.dtpoff), Stop.reg",
  byChoice s!"{pre}.cnt" "n := RBX at the head, and K.nS = .reg .rbx",
  atStop e s!"{pre}.nLt" (fun s ↦ decide ((s.reg .rbx).toNat < 2 ^ 64)) fun s ↦ s!"rbx {s.reg .rbx}",
  needs s!"{pre}.inv" "headInvB: HeadInv K c σ lines (frame, IN_TASK clear, POOL ready or uninit, TOPOLOGY's counts): poolReadyB, wordAtB, σ from stop.live",
  needs s!"{pre}.regs" "each of headRegs' registers at the head equal to its expression: Stop.reg",
  needs s!"{pre}.itW" "IN_TASK's address in a slot, a frame word (wordAtB at c.base + itO) or a register",
  needs s!"{pre}.zt" "the zero test cI of the count: decide on the code, or eval under headEnv",
  needs s!"{pre}.nt" "the two-thread test nt under headEnv: Stop.reg"]

/-- `needs` for each part `whole.p` of `ps`, with the one check `check` to come. -/
def needsParts (whole : String) (ps : List String) (check : String) : List Premise := ps.map fun p ↦ needs s!"{whole}.{p}" check

/-- A word of `POOL` at drain, `POOL` at RDI (`reg m rdi = c.X.p`). -/
def poolWordK (key : String) (o n v : Nat) : Premise :=
  atStop "eo_drain" key (fun s ↦ wordAtB s (s.reg .rdi + BitVec.ofNat 64 o) n v) fun s ↦ s!"rdi {s.reg .rdi}, the {n} bytes at {o}: {wordVal s (s.reg .rdi + BitVec.ofNat 64 o) n}"

/-- **C12.10**, at `execute_once`'s site. -/
def c1210 : Row where
  id := "C12.10"
  thm := "Deployment.C12.Target.readyDispatchSelection"
  stops := [{ id := "eo_head", sym := some executeOnceSym, directive := some 244 }]
  premises := placedAt "Placed" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code executeOnceSym "eo_head" ++ headKeys "AtHeadK" "eo_head" ++ [
    model "le" "free: Sd, c.S, the stacks of the model: chosen",
    model "le#2" "free: Sw, c.S, the stacks of the model: chosen",
    contract "FutexWakeSpec"]

/-- **C12.13**, at `execute_once`'s site. -/
def c1213 : Row where
  id := "C12.13"
  thm := "Deployment.C12.Target.joinedDispatchRelease"
  stops := [
    { id := "eo_call", sym := some executeOnceSym, directive := some 299 },
    { id := "eo_drain", sym := some drainSym, directive := some 0, after := some "eo_call", sameThread := true },
    { id := "eo_back", sym := some executeOnceSym, directive := some 300, after := some "eo_call", sameThread := true },
    { id := "eo_release", sym := some executeOnceSym, directive := some 320, after := some "eo_call", sameThread := true }]
  premises := placedAt "Placed" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code executeOnceSym "eo_call" ++ [
    needs "not_DispatchStatics" "¬ DispatchStatics c.X.cell c.X.it: dtpoff labels and the statics' labels of the host",
    model "lt" "a statement on the model: the site's constants, K.back = 300 < D.un = 320 (eoK, eoD)",
    model "lt#2" "a statement on the model: the site's constants, D.un = 320 < K.done = 381 (eoK, eoD)",
    atStop "eo_call" "le" (fun s ↦ decide (2 ≤ (s.reg .rbx).toNat)) (fun s ↦ s!"rbx {s.reg .rbx}") "n := RBX at the drain call, kept from the head (eoD.kr)",
    model "le#2" "free: S, c.S, the stacks of the model: chosen",
    model "FrameOk.S8" "free: c.S, the stack of the model: chosen",
    model "FrameOk.lo" "free: c.lo, c.S: the model's stack below the frame, chosen",
    needs "FrameOk.top" "c.base := RSP − 16 at this dispatch's head, which is not recorded (a stop cannot look back from the call)",
    model "FrameOk.f24" "a statement on the model: the site's constant eoK.fsz = 2912",
    needs "FrameOk.al" "c.base := RSP − 16 at this dispatch's head, which is not recorded (a stop cannot look back from the call)",
    byChoice "it" "c.X.it := tbs 0 + addrOf inTaskDtpoffLabel",
    contract "DrainSpecMachine"] ++
    needsParts "PoolReady" ["PoolReadyCore", "CellsGot", "LateOff", "forall", "WorkerIdsSet"]
      "the memory before, at this dispatch's head, which is not recorded (a stop cannot look back from the call)" ++ [
    needs "DrainPre.StackOk" "StackOk m (S + drainFrame) at drain: the mapped stack below RSP against the model's S",
    atStop "eo_drain" "DrainPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
    needs "DrainPre.TopologyAt" "topologyAtB at drain",
    atStop "eo_drain" "DrainPre.NoWrap" (fun s ↦ noWrapB (s.reg .rdi) ProverAsm.Runtime.poolBytes) fun s ↦ s!"rdi {s.reg .rdi}",
    poolWordK "DrainPre.WordAt" ProverAsm.Runtime.poolCounter 8 0,
    needs "DrainPre.JobAt" "the job's words at drain against job c n",
    atHost "eo_drain" "DrainPre.WordAt#2" (fun h s ↦ letI : Host := h; wordAtB s s.workerIdCell 8 0) fun h s ↦ letI : Host := h; s!"cell {s.workerIdCell}",
    atHost "eo_drain" "DrainPre.lt" (fun h s ↦ letI : Host := h; decide (0 < s.threadCount)) fun h s ↦ letI : Host := h; s!"T = {s.threadCount}",
    atStop "eo_drain" "DrainPre.df" dfB fun _ ↦ "DF set",
    needs "reg" "reg m .rdi = c.X.p at drain: Stop.reg against POOL's address",
    byChoice "cell" "c.X.cell := c.X.tbs 0 + addrOf workerIdDtpoffLabel (Stop.workerIdCell)",
    model "RtAt.Inv" "free: rt.Inv, a free predicate",
    needs "RtAt.LiveApart" "LiveApart σ m.dmem at drain: σ from stop.live",
    needs "RtAt.GotSlots" "GotSlots σ m.dmem at drain: σ from stop.live",
    needs "TlsScratch" "TlsScratch σ T tbs off lines m.dmem: tlsScratchB, σ from stop.live",
    needs "forall" "scratchRet m (S + drainFrame) off the runtime (OffRt): σ from stop.live",
    atHost "eo_drain" "PoolThere.two" (fun h s ↦ letI : Host := h; decide (2 ≤ s.threadCount)) fun h s ↦ letI : Host := h; s!"T = {s.threadCount}",
    atStop "eo_drain" "PoolThere.align" (fun s ↦ decide ((s.reg .rdi).toNat % 128 = 0)) fun s ↦ s!"rdi {s.reg .rdi}"] ++
    needsParts "PoolThere" ["array", "live", "start", "made", "ids"] "poolAtB, poolLiveB, the threads' fs_base at drain" ++ [
    atHost "eo_drain" "PoolThere.vals" (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)"] ++
    needsParts "PoolThere" ["far", "apart", "late", "ro", "vtable"] "the pool's memory against the runtime's and the statics (σ from stop.live)" ++ [
    model "CounterRoom.le" "a statement on the model: 0 ≤ a natural number",
    needs "CounterRoom.lt" "the job's task count at drain, below 2 ^ 64 with T",
    poolWordK "JoinAt.entry" ProverAsm.Runtime.poolEntry 8 0,
    poolWordK "JoinAt.exited" ProverAsm.Runtime.poolExited 8 0,
    poolWordK "JoinAt.lock" ProverAsm.Runtime.poolDispatchLock 4 1,
    poolWordK "JoinAt.poison" (ProverAsm.Runtime.poolDispatchLock + 4) 1 0,
    poolWordK "JoinAt.panicLock" ProverAsm.Runtime.poolPanicLock 5 0,
    poolWordK "JoinAt.payload" ProverAsm.Runtime.poolPanicPayload 8 0,
    atStop "eo_drain" "JoinAt.mapped" (fun s ↦ mappedAtB s (s.reg .rdi) ProverAsm.Runtime.poolBytes) fun s ↦ s!"rdi {s.reg .rdi}",
    atStop "eo_drain" "JoinAt.nw" (fun s ↦ noWrapB (s.reg .rdi) ProverAsm.Runtime.poolBytes) fun s ↦ s!"rdi {s.reg .rdi}",
    needs "JoinAt.noPanic" "noPanicB at drain",
    atHost "eo_drain" "JoinAt.panicNw" (fun h _ ↦ letI : Host := h; noWrapB (addrOf globalPanicCountLabel) 8) fun _ _ ↦ "the label wraps"] ++
    needsParts "WFRo" ["noWrap", "mapped", "disjointOf"] "the regions of unEnv K c p m at drain: Stop.reg, mappedAtB" ++ [
    atHost "eo_drain" "WordAt.Mapped" (fun h s ↦ letI : Host := h; mappedAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1) fun _ _ ↦ "IN_TASK is not mapped",
    atHost "eo_drain" "WordAt.wordOf" (fun h s ↦ letI : Host := h; wordAtB s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1 1)
      (fun h s ↦ letI : Host := h; s!"IN_TASK = {wordVal s (s.tbs 0 + addrOf inTaskDtpoffLabel) 1}") "c.X.it := tbs 0 + addrOf inTaskDtpoffLabel",
    needs "forall#2" "the itO frame word at drain holds c.X.it: wordAtB",
    needs "forall#3" "the lockO frame word at drain holds POOL's dispatch lock: wordAtB",
    needs "forall#4" "out apart from IN_TASK and from the pool: apartB on out's choice",
    needs "QuietOpen.shut" "POOL's entry word at the state o (eo_back's first state after drain): wordAtB",
    contract "QuietOpen.opens",
    contract "QuietOpen.same",
    contract "QuietOpen.mapped",
    needs "QuietOpen.woken" "the workers' futex words between drain and o",
    contract "QuietOpen.others",
    contract "QuietOpen.quiet",
    contract "QuietOpen.last"] ++
    needsParts "Ok" ["pool", "pne", "nw", "slotNw", "slotMap", "slotApart"] "the slot context at drain: Stop.reg, mappedAtB" ++ [
    needs "retOf" "retOf m = addrOf (k + K.back): the return word at drain's RSP (wordAtB)",
    needs "forall#5" "J's drain entries keep the callee-saved registers: Stop.reg at each drain entry",
    needs "forall#6" "the known registers kn at m: Stop.reg",
    needs "check" "Quiet.check on the code window: decide on the code",
    needs "forall#7" "the table's entries end at or before un − back: decide on the code",
    needs "isInstr" "the directive before un − back is an instruction: decide on the code",
    needs "forall#8" "each state satisfying the table's assertion at un − back has RSP at the frame: decide on the code",
    contract "forall#9",
    atHost "eo_call" "+ post's WorkerIdsSet T wp tbs (at the drain call, after the head)"
      (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)",
    atHost "eo_release" "+ post's WorkerIdsSet T wp tbs d (at the release, D.un)"
      (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
