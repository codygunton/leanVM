module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# C404

`ProverFV.Draft.C4.FirstData`. `transform`'s entry: the first data of the window and its transpose. The stop `entry` is the first arrival at `transform`.

The variables, and how each is read from the record:

- `c : Call`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun st => AtStop st ∨ (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨ ¬ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧ c.TpEnd k c.inTask st ∧ ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts, BytesAt st.data.dmem (Stat …

`Call.Parts` and `Call.Entry` are predicates of the call `c`, read off the window's frame at `transform`'s entry: none of their parts but `Parts.code` has a check yet.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC404 : Row :=
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  { id := "C404", thm := "ProverFV.Draft.C4.FirstData", work := ["C4.04"]
    stops := [{ id := s_t, sym := some c_t }]
    premises := [
      .notChecked "exe" "c.exe is the host's executable by construction of the record",
      placedPremise "Parts.code" (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code),
      .notChecked "Parts.tile" "no check yet: ∃ kt, Placed code kt",
      .notChecked "Parts.run" "no check yet: ∃ kg, Placed code kg",
      .notChecked "Parts.handOver" "no check yet: ∃ kh, Placed code kh",
      .notChecked "Parts.deepTask" "no check yet: ∃ kd, Placed code kd",
      .notChecked "Parts.replicate" "no check yet: ∃ kr, Placed code kr",
      .notChecked "Parts.replTask" "no check yet: ∃ kt, Placed code kt",
      .notChecked "Parts.register" "no check yet: ∃ kr, Placed code kr",
      .notChecked "Parts.alloc" "no check yet: ∃ ka, Placed code ka",
      .notChecked "Parts.finish" "no check yet: ∃ kf, Placed code kf",
      .notChecked "Parts.numeric" "no check yet: ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt",
      .notChecked "Parts.tls" "a contract over all states",
      .notChecked "Parts.tlm" "a contract over all states",
      .notChecked "Parts.lib" "a contract over all states",
      .notChecked "Parts.drain" "a contract over all states",
      .notChecked "Parts.drainRepl" "a contract over all states",
      .notChecked "Parts.memcpy" "a contract over all states",
      .notChecked "Parts.tlmStack" "no check yet: tlmStack St + 624 ≤ c.S",
      .notChecked "Parts.claimStack" "no check yet: Sg + 1384 ≤ c.S",
      .notChecked "Parts.replRoom" "no check yet: c.rt.budget ≤ Sr",
      .notChecked "Parts.replTls" "no check yet: Sc + 176 + 624 ≤ c.S",
      .notChecked "Parts.replBound" "no check yet: replStack Sr + drainFrame + 176 + 624 ≤ c.S",
      .notChecked "Parts.sinkStack" "no check yet: Ss + 160 ≤ Sg",
      .notChecked "Parts.room" "no check yet: c.rt.budget + 2384 ≤ Sg",
      .notChecked "Entry.pre" "a contract over all states",
      .notChecked "Entry.itOk" "no check yet: c.ItOk c.inTask",
      .notChecked "Entry.arg" "no check yet: ∀ (q : BitVec 64), InRange (off (rspOf c.m0) 8) 8 q → ¬c.σ.own q ∧ ¬sc",
      .notChecked "Entry.offShared" "no check yet: c.OffShared c.inTask",
      .notChecked "Entry.pub" "no check yet: c.PubShared c.inTask",
      .notChecked "Entry.tp" "no check yet: c.TpShared c.inTask",
      .notChecked "Entry.inl" "no check yet: c.InlShared c.inTask",
      .notChecked "Entry.tls" "no check yet: c.ScratchTls c.inTask",
      .notChecked "Entry.inTaskTls" "no check yet: c.InTaskTls c.inTask",
      .notChecked "Entry.pass" "no check yet: c.PassShared c.inTask",
      .notChecked "Entry.caller" "no check yet: c.CallerOff c.inTask",
      .notChecked "Entry.callerPool" "no check yet: c.CallerPool c.inTask",
      .notChecked "Entry.mid" "no check yet: c.MidRo c.inTask",
      .notChecked "Entry.sink" "no check yet: c.SinkOff c.inTask",
      .notChecked "Entry.vt" "no check yet: ∀ v ∈ transformVtables, c.VtOff c.inTask v.1",
      .notChecked "Entry.clear" "no check yet: get? c.m0.dmem c.inTask = some 0",
      .notChecked "Entry.lanes" "no check yet: c.a.numNtts ≤ 4096",
      .notChecked "Entry.msgNe" "no check yet: c.a.msgPtr ≠ 0",
      .notChecked "Entry.winNe" "no check yet: c.a.w ≠ 0",
codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
