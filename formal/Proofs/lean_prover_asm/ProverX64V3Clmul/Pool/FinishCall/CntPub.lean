module

public import ProverX64V3Clmul.Pool.FinishCall.Drain
public import ProverX64V3Clmul.Pool.FinishCall.ExecCnt
public import ProverX64V3Clmul.Pool.FinishCall.Head

/-!
# The count pass's job published in `segments::run`, to `drain`'s call (x86-64)

`cnt_pub`: from `POOL`'s test (`3965`), under `PHyp` and `PPool` for the count pass's vtable
(`cntVt`) and trampoline, with two threads at least and the task count `n` the frame's word at `80`:
the lock taken, the job published (environment `R + 704`, `n` tasks), the workers woken, and
`drain(p)` called with its precondition (`DCall`, returning to `4007`, the lock's address in the frame
at `128`). The lock, the wake loop and the call are `Pub`'s, `Wake`'s and `Drain`'s, at the count
pass's directives (`cntLock`, `cntWake`, `cntDrain`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun

@[expose] public section

section
variable [Host]

/-- **The count pass's publication** (`3965` to `drain`'s call). -/
theorem cnt_pub {k : Nat} (hp : Placed Execute.SegmentsRun.code k) {rt : Runtime} {S Sw Sd : Nat}
    {R it cell p wp : BitVec 64} {T w0 n : Nat} {σ : RtState} {d : DataMem}
    (hy : PHyp cntVt finishCountsTrampoline rt S Sw Sd R it cell T w0 σ d)
    (hpp : PPool cntVt S R it cell p wp T σ d) (hT2 : 2 ≤ T) (hwake : FutexWakeSpec Sw)
    (hn : n < 2 ^ 64) (hnW : WordAt d (R + 80#64) 8 n) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3965)) (hrsp : reg st.data .rsp = R) (hdf : st.data.df = false)
    (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe)
      (DCall k Sd 4007 128 ⟨R + 704#64, vtA cntVt, n, Kraken.label! finishCountsTrampoline⟩ rt σ R
        cell p wp T w0 Sw d) st := by
  have hnS : NVal cntLock.nS R n st.data := fun rs ro ↦ by
    show (Sym.load 0 (80 + 8) 8).eval _ = _
    exact renv_word (by rw [hd]; exact hnW)
  refine Eventually.bind (pub_lock hp cntLock hy hpp hT2 hn hpc hrsp hdf hd hnS)
    fun st2 ⟨hpc2, hl⟩ ↦ ?_
  obtain ⟨-, hc⟩ := wctx_of (Sw := Sw) cntLock.lo_lt hy hpp hT2 hl
  have hpm : Mapped st2.data.dmem p poolBytes ∧ NoWrap p poolBytes :=
    ⟨fun i hi ↦ hl.kept _ ((PoolAt.bytes hpp.pre.pool).1 i hi), (PoolAt.bytes hpp.pre.pool).2⟩
  refine Eventually.bind (wake0 hp cntWake hT2 hpc2 hl hc hpm) fun st3 h3 ↦ ?_
  refine Eventually.bind (wake_loop hp cntWake hc hwake _ 0 rfl st3 h3) fun st4 h4 ↦ ?_
  exact pub_call hp cntWake cntDrain rfl cntLock.lo_lt hy hpp hT2 hl h4

end

end

end ProverX64V3Clmul.Pool.FinishCall
