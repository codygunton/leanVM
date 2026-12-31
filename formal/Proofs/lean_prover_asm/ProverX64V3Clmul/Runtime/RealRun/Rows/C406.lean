module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# C406

`ProverFV.Draft.C4.DeepAndHandOver`. `transform`'s deep pass and hand-over: the call `c` at `transform`'s entry (the stop `entry`, `c.m0`) and its state at directive 842 (`mid`).

The variables, and how each is read from the record:

- `c : Call`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ0 : RtState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `sc0 : Scratches`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `mCommit : MachineData`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `b : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `w : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `buf : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `pin : JPins`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `mid : MachineState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun sel => c.MidEnd k c.inTask sel ∧ Eventually (step1 exe) (fun st => AtStop st ∨ c.Returned st ∧ ExactPlanAt c.T c.a (reg c.m0 rdi) st.data.dmem) sel) mid

`AtM` is the state at `mid`: no check yet.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC406 : Row :=
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  let c_m := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_m := s!"{c_m}@842"
  { id := "C406", thm := "ProverFV.Draft.C4.DeepAndHandOver", work := ["C4.06"]
    stops := [{ id := s_t, sym := some c_t }, { id := s_m, sym := some c_m, directive := some 842, after := some s_t, sameThread := true }]
    premises := [
      .notChecked "exe" "c.exe is the host's executable by construction of the record",
      .notChecked "a" "no check yet: c.a = keepArgs mCommit msg b w buf",
      .notChecked "exists" "no check yet: ∃ cx flags, c.j = readJobP cx σ0 c.T sc0 4 mCommit msg pin flags",
      .notChecked "J" "no check yet: c.J = readJ mCommit 4 pin",
      .notChecked "H" "no check yet: c.H = readHeap 4 mCommit pin",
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
      .notChecked "TransformPreOnce.forall" "no check yet: ∀ (q : BitVec 64), scratchRet c.m0 c.S q → ¬InHole q ∧ ¬c.j.Fresh q",
      .notChecked "TransformPreOnce.forall#2" "no check yet: ∀ (q : BitVec 64), JobByte c.J c.H c.m0.dmem q → ¬(2 ≤ c.T ∧ LateMem c",
      .notChecked "TransformPreOnce.forall#3" "no check yet: ∀ (q : BitVec 64), HeapAt c.H c.m0.dmem q → ¬DispatchReads c.pool c.wp",
      .notChecked "TransformPreOnce.forall#4" "no check yet: ∀ (q : BitVec 64), c.j.Fresh q → ¬DispatchReads c.pool c.wp c.T c.cell",
      .notChecked "TransformPreOnce.forall#5" "no check yet: ∀ (d d' : DataMem), c.j.Same d d' → ∀ (q : BitVec 64), ¬c.J q → ¬c.j.F",
      .notChecked "TransformPreOnce.DispatchOff" "no check yet: DispatchOff c.S c.σ c.T c.pool c.wp c.sc c.m0",
      .notChecked "TransformPreOnce.JobOff" "no check yet: JobOff c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0",
      .notChecked "TransformPreOnce.InTaskOff" "no check yet: InTaskOff (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.a c.j c.J c.H c.m0",
      .notChecked "TransformPreOnce.exists" "a contract over all states",
      .notChecked "TransformPreOnce.SinkAdmissibleOnce" "a contract over all states",
      .notChecked "TransformPreOnce.CallerMem" "no check yet: CallerMem c.S c.σ c.T c.pool c.wp c.cell c.sc c.a (c.sc.tbs 0 + addrOf",
      .notChecked "SinkSpec" "a contract over all states",
      .notChecked "Steps" "no check yet: c.j.Steps",
      .notChecked "Composes.refl" "no check yet: ∀ (d : DataMem), c.j.Same d d",
      .notChecked "Composes.symm" "no check yet: ∀ (d d' : DataMem), c.j.Same d d' → c.j.Same d' d",
      .notChecked "Composes.writes" "no check yet: ∀ (f : ℕ) (xs : List K) (d : DataMem), SameOutside d (c.j.eff f xs d) ",
      .notChecked "Composes.heap" "no check yet: ∀ (f : ℕ) (xs : List K) (d : DataMem) (p : BitVec 64), HeapAt c.H (c.j",
      .notChecked "Composes.mapped" "no check yet: ∀ (d : DataMem) (p : BitVec 64), c.j.Inv d → c.J p → (get? d p).isSome",
      .notChecked "Composes.inv" "no check yet: ∀ (d d' : DataMem), AgreeJH c.J c.H d d' → c.j.Inv d → c.j.Inv d'",
      .notChecked "Composes.invSame" "no check yet: InvSame c.j.Same c.j.Inv",
      .notChecked "Composes.notDone" "no check yet: ∀ (d d' : DataMem), AgreeJH c.J c.H d d' → ∀ (f : ℕ), ¬c.j.Done d f → ",
      .notChecked "Composes.notDoneSame" "no check yet: ∀ (d d' : DataMem), c.j.Same d d' → ∀ (f : ℕ), ¬c.j.Done d f → ¬c.j.Do",
      .notChecked "Composes.fits" "no check yet: ∀ (d d' : DataMem), AgreeJH c.J c.H d d' → ∀ (k f n : ℕ), c.j.Fits k f",
      .notChecked "Composes.fitsSame" "no check yet: ∀ (d d' : DataMem), c.j.Same d d' → ∀ (k f n : ℕ), c.j.Fits k f n d → ",
      .notChecked "Composes.pre" "no check yet: ∀ (d d' : DataMem), AgreeJH c.J c.H d d' → ∀ (f : ℕ) (xs : List K), c.",
      .notChecked "Composes.preSame" "no check yet: ∀ (d d' : DataMem), c.j.Same d d' → ∀ (f : ℕ) (xs : List K), c.j.Pre f",
      .notChecked "Composes.step" "no check yet: ∀ (G F : BitVec 64 → Prop) (f : ℕ) (xs : List K) (m e m' : DataMem), c",
      .notChecked "forall" "no check yet: ∀ (q : BitVec 64), InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) ",
      .notChecked "AtM" "no check yet: c.AtM k c.inTask c842 (fun x => True) mid",
codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
