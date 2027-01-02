module

public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverX64V3Clmul.Ntt.Transform.Whole
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverX64V3Clmul.Ntt.Transform.FirstData
import ProverX64V3Clmul.Runtime.ReservePcsSeg
import ProverAsm.Heavy

/-!
# C4.04: the first data in the window of `transform`

`FirstData` is the run from the entry of `transform` to the first gathered pass, or to the end of the transpose with the
window's first rows. `FirstData_holds` proves it from `Call.Parts.firstData`.

`first_data_premises_two` (`Witness/CommitRows.lean`) shows a state with all premises of the row: the entry of
`transform` at the commitment's first call, with two threads and the real Merkle sink.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64.Keep

@[expose] public section

/-- C4.04 — `ntt/encode.rs::transform` and `ntt/source.rs::transpose_into`.
`WholeParts` binds the actual transpose closure, allocator, TLS and drain; `Entry` is the live
window/NTT input supplied at 3567, not a populated window. For the staged route the result includes
`Call.Late` (runtime, initialized tiles and returned scratch lines) via `TpEnd`, and specifies each
row against `laneMsg` (leading zero lanes, then the message lanes in reverse order). The direct
route reaches the first gathered-pass TLS cut without transposing; a partial window must take it.
The only other ends are a failed allocation (`AllocAbort`), the growth of a thread's scratch, and the C library's own end
(`LibAbort`): a claim on a worker also registers a thread-local's destructor, and the library may have no memory for the
record. -/
def FirstData [Host] : Prop :=
  ∀ (c : Call) (Ss k Sc St Sg Sr : Nat),
    c.exe = Host.exe → c.Parts Ss k Sc St Sg Sr → c.Entry c.inTask →
    Eventually (step1 Host.exe) (fun st => (ProverX64V3Clmul.Runtime.AllocAbort st ∨ LibAbort st) ∨
      (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨
      (¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧
        c.TpEnd k c.inTask st ∧
        ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts,
          BytesAt st.data.dmem (off c.a.w (8 * (r * c.a.numNtts + l)))
            ((c.a.lane l).getD r 0).toBytes)) ⟨c.m0, Host.addrOf k⟩

end

public section

theorem FirstData_holds [Host] : FirstData := fun _ _ _ _ _ _ _ _ H E =>
  H.firstData E rfl fun _ _ _ h =>
    h.imp_left fun h => ProverX64V3Clmul.Runtime.AllocAbort.of_stop (h.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits)

end

#guard_axioms FirstData
#guard_axioms FirstData_holds

end Deployment.C4.Target
