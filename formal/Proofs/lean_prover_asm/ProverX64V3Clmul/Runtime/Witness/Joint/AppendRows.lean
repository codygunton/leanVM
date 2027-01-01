import ProverX64V3Clmul.Runtime.Witness.Joint.AfterJoin
import ProverX64V3Clmul.Runtime.StopAbort
import ProverX64V3Clmul.Trace.Append.Body.RowAppendTarget
import ProverX64V3Clmul.Pool.FinishCall.CountPassTarget

/-!
# C6.04 to C6.08: the premises on the host

The premises on the host of `FinishPcCounts`, `AppendXorMul`, `AppendSetDeref` and `AppendJumpKeccak` are among those of `p08_append_joint` (`Joint/AfterJoin.lean`), as the count pass and the append are
parts of `finish`. `append_rows_joint` has those of `AppendResizeTasks`, whose growths have contracts with the ends `AppendStops`.

**No pre-state is shown.** No theorem here says that a state inside `segments::finish` or `RowSet::append` meets the other premises.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun.Top
open Deployment.C6.Target (AppendStops)

attribute [local instance high] instLabelsOfHost

/-- **C6.05: the premises on the host hold together**, with 10456 bytes of stack for each callee (`S`). No pre-state is shown. -/
theorem append_rows_joint : ∃ (_ : Host) (rt : Runtime) (k : Nat), NativeRustcX64.Placed RowSetAppend.code k ∧
    GrowOneStopFor AppendStops eventGrowOneSym 32 8 rt 10456 ∧ MallocSpec rt 10456 ∧ ReserveStopFor AppendStops coreReserveSym 24 8 rt 10456 := by
  obtain ⟨_, Sw, k, tb, off, -, h, hx, hs, hR, hd, hw⟩ := after_join
  obtain ⟨-, -, ⟨_, f3⟩, -, -, -, -, -, -, ⟨_, f10⟩, ⟨_, f11⟩, ⟨_, f12⟩⟩ := h.finish hx
  have F : FinishCalls (wrt 1312) (8000 + WalkMem.walkFrame) (7440 + SegRun.workerFrame) tb (tb + addrOf workerIdDtpoffLabel) off :=
    .of_contracts hR (h.finish hx) h.merge.rustAlloc (by decide) hw (by decide) (by decide)
  exact ⟨_, wrt 1312, _, f3,
    fun σ v m hm hl ↦ ((event_abort f10 f12 F.malloc F.realloc (by decide)).stop σ v m hm hl).mono fun _ x ↦ x.imp_right .inl,
    F.malloc.up (by decide),
    fun σ v m hm hc hl ↦ (reserve_core_few f11 f12 F.malloc F.realloc (by decide) (by decide) (by decide) (by decide) (by decide) σ v m hm hc hl).mono
      fun _ x ↦ x.imp_right .inl⟩

#guard_axioms append_rows_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
