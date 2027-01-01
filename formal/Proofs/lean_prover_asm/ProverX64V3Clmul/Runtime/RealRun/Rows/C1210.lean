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
- **Four stops** of one thread: `head` (as above, `before`), `drain` (`drain`'s entry, first arrival after `head`, same thread:
  `m`), `back` (directive 300, `K.back`, first arrival after `drain`: the theorem's `Eventually` starts at `o`, the state at `drain`),
  `release` (directive 320, `D.un`, the wait's end, first arrival after `head`: the memory that `post` speaks of).
- **`post`'s workers' numbers**: `WorkerIdsSet` at `head` and at `release`, the two ends of `post`'s
  `WorkerIdsSet T wp tbs before → WorkerIdsSet T wp tbs d`. No real caller supplies `post` yet: the `Safe` premise is
  missing state (`Witness/Joint/C1213.lean`), so these checks are the only test of that clause.
- **Ghosts**: `c`, `σ`, `lines` as C12.10; `J`, `μ`, `priv`, `offs`, `kn`, `out`, `expected`: the row's choices (the quiet window's
  invariant and measure are the kit's, `offs` and `kn` the site's table, `out`/`expected` the result's bytes at `back`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def executeOnceSym : String := "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once"
def drainSym : String := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- **C12.10**, at `execute_once`'s site. -/
def c1210 : Row where
  id := "C12.10"
  thm := "Deployment.C12.Target.readyDispatchSelection (eoD)"
  stops := [{ id := "eo_head", sym := some executeOnceSym, directive := some 244 }]
  premises := placedAt "Placed ExecuteExecuteOnce.code k" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code executeOnceSym "eo_head" ++ [
    model "Sd + drainFrame + 8 ≤ c.S, Sw + 8 ≤ c.S" "the stacks of the model: chosen",
    contract "FutexWakeSpec Sw",
    { name := "AtHeadK.df", stops := ["eo_head"], check := fun c ↦ c.at "eo_head" fun s ↦ (verdictOf (dfB s) "DF set", "") },
    needs "AtHeadK.pc, rsp: c.base = RSP + 16" "Stop.reg; c.base is chosen from it",
    needs "AtHeadK.it: K.itS at the head = tbs 0 + dtpoff(IN_TASK)" "dtpoff labels of the host (Rec.image.dtpoff), Stop.reg",
    needs "AtHeadK.cnt, nLt: n = RBX" "Stop.reg",
    needs "AtHeadK.inv: HeadInv K c σ lines (frame, IN_TASK clear, POOL ready or uninit, TOPOLOGY's counts)"
      "headInvB: poolReadyB (POOL's words, workers' slots), wordAtB, σ from stop.live"]

/-- **C12.13**, at `execute_once`'s site. -/
def c1213 : Row where
  id := "C12.13"
  thm := "Deployment.C12.Target.joinedDispatchRelease (eoD)"
  stops := [
    { id := "eo_head", sym := some executeOnceSym, directive := some 244 },
    { id := "eo_drain", sym := some drainSym, directive := some 0, after := some "eo_head", sameThread := true },
    { id := "eo_back", sym := some executeOnceSym, directive := some 300, after := some "eo_head", sameThread := true },
    { id := "eo_release", sym := some executeOnceSym, directive := some 320, after := some "eo_head", sameThread := true }]
  premises := placedAt "Placed ExecuteExecuteOnce.code k" ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code executeOnceSym "eo_head" ++ [
    needs "¬ DispatchStatics c.X.cell c.X.it" "dtpoff labels and the statics' labels of the host",
    model "K.back < D.un < K.done, 2 ≤ n, S + drainFrame + 8 ≤ c.S" "the site's constants and the model's stacks; n = RBX at head",
    needs "FrameOk K c, ctx.Ok, (unEnv K c p m).WFRo" "the frame's words at drain (wordAtB), Stop.reg",
    needs "c.X.it = tbs 0 + dtpoff(IN_TASK), c.X.cell = tbs 0 + dtpoff(WORKER_ID)" "dtpoff labels of the host, fs_base",
    contract "DrainSpecMachine c.rt S c.X.cell c.X.off",
    needs "PoolReady σ T p wp cell ⟨tbs, off, lines⟩ before (at head)" "poolReadyB, σ from stop.live",
    needs "DrainPre S T job cell 0 0 m, reg m .rdi = p (at drain)" "drainPreB, Stop.reg",
    needs "RtAt c.rt σ m.dmem, TlsScratch σ T tbs off lines m.dmem, scratchRet off the runtime" "the model's runtime ghost: σ from stop.live",
    needs "PoolThere, CounterRoom T job.tasks 0, JoinAt p m.dmem (at drain)" "wordAtB on POOL's words: counter 0, entry open",
    atHost "eo_drain" "+ PoolThere.vals: WorkerIdsSet T wp tbs m.dmem (at drain), each started worker's WORKER_ID its index"
      (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)",
    needs "WordAt m.dmem c.X.it 1 1 (IN_TASK set), the itO/lockO frame words" "wordAtB",
    needs "out apart from IN_TASK and from the pool" "apartB on out's choice",
    contract "QuietOpen Host.exe c.rt S T wp σ … o m J μ (the quiet window)",
    needs "retOf m = addrOf (k + K.back), J's drain entries keep the callee-saved registers" "Stop.reg; the return word at drain's RSP (wordAtB)",
    needs "the known registers kn at m, Quiet.check on the code window, the table at w" "Stop.reg; Quiet.check is decide on the code",
    contract "∀ stk mem, Placed … → W.SlotsOk ∧ Safe W … (the claims' safety; post with WorkerIdsSet before → at the end: no real caller supplies it yet)",
    atHost "eo_head" "+ post's WorkerIdsSet T wp tbs before (at head)"
      (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)",
    atHost "eo_release" "+ post's WorkerIdsSet T wp tbs d (at the release, D.un)"
      (fun h s ↦ letI : Host := h; workerIdsSetB s) (fun h s ↦ letI : Host := h; s.workerIdsText)
      "T, wp, tbs: Stop.threadCount, Stop.workers, Stop.tbs (workerIdsSet_of)"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
