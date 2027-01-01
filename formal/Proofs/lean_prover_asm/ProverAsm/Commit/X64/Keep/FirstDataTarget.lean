module

public import ProverX64V3Clmul.Ntt.Transform.Whole
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Commit.X64.Keep.KeepWindowTarget
import ProverX64V3Clmul.Ntt.Transform.FirstData
import ProverX64V3Clmul.Runtime.ReservePcsSeg
import ProverAsm.Heavy

/-!
# C4.04: the first data in the window of `transform`

`FirstData` is the run from the entry of `transform` to the first gathered pass, or to the end of the transpose with the
window's first rows. `FirstData_holds` proves it from `Call.Parts.firstData`.

`first_data_premises_two` shows a state with all premises of the row: the entry of `transform` at the commitment's first
call (`keep_window_premises_two`), with two threads and the real Merkle sink.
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
The only other end is a failed allocation (`AllocAbort`): the growth of a thread's scratch. A claim on a worker also
registers a thread-local's destructor. The C library's own end there (no memory for the record) joins this end with the
rebuild of the runtime's contracts. -/
def FirstData [Host] : Prop :=
  ∀ (c : Call) (Ss k Sc St Sg Sr : Nat),
    c.exe = Host.exe → c.Parts Ss k Sc St Sg Sr → c.Entry c.inTask →
    Eventually (step1 Host.exe) (fun st => ProverX64V3Clmul.Runtime.AllocAbort st ∨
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
    (h.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits).elim .of_alloc fun h => .of_raw h.1 h.2

/-- The entry of `transform` at a call of the commitment, as a call of the row. -/
theorem entry_of_window [Host] {rt : Runtime} {Sr Ss lanes : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 m : MachineData}
    (h : KeepWindowPremises rt Sr Ss lanes σ0 T pool wp cell tb sc msg m0 m) :
    ∃ (c : Call) (k Sc St Sg Sm : Nat), c.m0 = m ∧ c.exe = Host.exe ∧ c.Parts Ss k Sc St Sg Sm ∧ c.Entry c.inTask := by
  obtain ⟨_, kt, Sc, St, Sg, Sm, -, rfl, H, -, b, w, buf, σ, lines, cx, pin, a, -, -, -, -, -, -, -, -, -, hP⟩ := h
  obtain ⟨-, -, -, -, -, hD, -, hI, ⟨Ss', hpre⟩, -, hm⟩ := id hP
  let c : Call := ⟨rt, Host.exe, Sr, Ss', σ, T, pool, wp, cell, { sc with lines := lines }, keepArgs m0 msg b w buf,
    readJobP cx σ0 T sc lanes m0 msg pin a, readJ m0 lanes pin, readHeap lanes m0 pin, m⟩
  exact ⟨c, kt, Sc, St, Sg, Sm, rfl, rfl, H,
    .of_clauses ⟨hpre, Nat.le_trans (Nat.le_add_left _ _) H.tlsStack, hm.argSource, hm.argResult⟩ hD hI hm⟩

open ProverAsm.Runtime.LibcWitness (wrt wrtR)
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit.Room (Rooms)

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

/-- **All premises of the row hold together in a state**, at the commitment's first call of `transform`. The premises here
are the host's, as in `keep_window_premises_two`. -/
theorem first_data_premises_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64) :
    ∃ (c : Call) (k Sc St Sg Sm : Nat), c.exe = Host.exe ∧ c.Parts (sinkStack 64) k Sc St Sg Sm ∧ c.Entry c.inTask := by
  obtain ⟨m, h⟩ := keep_window_premises_two hF hT hP hR hbc hroom
  obtain ⟨c, k, Sc, St, Sg, Sm, -, h1, h2, h3⟩ := entry_of_window h
  exact ⟨c, k, Sc, St, Sg, Sm, h1, h2, h3⟩

end

#guard_axioms FirstData
#guard_axioms FirstData_holds
#guard_axioms first_data_premises_two

end Deployment.C4.Target
