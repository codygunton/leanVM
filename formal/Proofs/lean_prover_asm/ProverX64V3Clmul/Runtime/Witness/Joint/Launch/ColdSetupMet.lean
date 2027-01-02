import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.DispatchMet
import ProverX64V3Clmul.Pool.EarlyTarget
import ProverAsm.Heavy

/-!
# P.05: the pool's setup in the segments' dispatch, at one state with two threads

**`cold_setup_met`**: all premises of `Deployment.P05.Target.cold_setup` hold at the state of `dispatch_cold_two` (two threads in `TOPOLOGY`, no pool, a launch of two
segments), and the row's statement applied there: the run comes to an end of the setup or to the dispatch's lock.

**What it does not show**: that a run of the prover comes to this state, or that the setup returns. The C library of this host makes no thread: a new thread's start
is an open obligation.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime

/-- **The row's premises hold together**, with the statement applied: from the call of the setup at 2006, the run comes to an end of the setup (`PoolEndIn`) or to 2028. -/
theorem cold_setup_met : ∃ (_ : Host) (c : Execute.SegRun.Top.Ctx) (tb : BitVec 64) (off : Nat) (st : MachineState), c.threads = 2 ∧
    Eventually (step1 Host.exe) (fun st' ↦ DispKit.PoolEndIn tb off st st' ∨ st'.pc = Host.addrOf (c.k + 2028)) st := by
  obtain ⟨_, rt, S, tb, off, Sd, c, I, σ, line, lv, tbl, J, Rd, Wr, W, E, st, hT, -, h⟩ := dispatch_cold_two
  refine ⟨_, c, tb, off, st, hT, ?_⟩
  exact (Deployment.P05.Target.cold_setup_holds (Sd := Sd) h.code h.init h.site h.fit h.align h.stack.1 h.stack.2.1 h.clear h.inTask h.pc h.rsp h.df rfl).mono
    fun _ h ↦ h.imp_right (·.1)

#guard_axioms cold_setup_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
