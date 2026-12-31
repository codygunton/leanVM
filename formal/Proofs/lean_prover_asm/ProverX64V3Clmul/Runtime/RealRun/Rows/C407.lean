module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform

/-!
# C407

`ProverFV.Draft.C4.KeepWindowReturn`. `commit_keeping`'s call of `transform` at `prove_execution` directive 3567 (the stop `site`) and `transform`'s entry after it (`entry`).

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Ss : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `lanes : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ0 : RtState`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `T : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `pool : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `wp : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `cell : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `tb : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `sc : Scratches`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `msg : List K`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m0 : MachineData`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kt : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `St : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sg : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `Sm : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `b : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `w : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `buf : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `lines : ℕ → BitVec 64 × ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `cx : Ctx`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `pin : JPins`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `a : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun st => AtStop st ∨ st.pc = addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧ TransformPost rt Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := lines } (keepArgs m0 msg b w buf) (readJobP cx σ0 T sc lanes m0 msg pin a) …

`retOf`: the return address at `transform`'s RSP is the address after the call at 3567 (directive 3568).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC407 : Row :=
  let c_p := symOf (ProverX64V3Clmul.Prove.CpuProveExecution.code)
  let s_p := s!"{c_p}@3567"
  let c_t := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code)
  let s_t := c_t
  { id := "C407", thm := "ProverFV.Draft.C4.KeepWindowReturn", work := ["C4.07"]
    stops := [{ id := s_p, sym := some c_p, directive := some 3567 }, { id := s_t, sym := some c_t, after := some s_p, sameThread := true }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Prove.CpuProveExecution.code),
      .notChecked "tbs" "tb is the thread's fs_base and sc.tbs 0 is read from the same threads: no value yet",
      placedPremise "WholeParts.code" (ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code),
      .notChecked "WholeParts.tile" "no check yet: ∃ kt, Placed code kt",
      .notChecked "WholeParts.run" "no check yet: ∃ kg, Placed code kg",
      .notChecked "WholeParts.handOver" "no check yet: ∃ kh, Placed code kh",
      .notChecked "WholeParts.deepTask" "no check yet: ∃ kd, Placed code kd",
      .notChecked "WholeParts.replicate" "no check yet: ∃ kr, Placed code kr",
      .notChecked "WholeParts.replTask" "no check yet: ∃ kt, Placed code kt",
      .notChecked "WholeParts.register" "no check yet: ∃ kr, Placed code kr",
      .notChecked "WholeParts.alloc" "no check yet: ∃ ka, Placed code ka",
      .notChecked "WholeParts.finish" "no check yet: ∃ kf, Placed code kf",
      .notChecked "WholeParts.numeric" "no check yet: ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt",
      .notChecked "WholeParts.tls" "a contract over all states",
      .notChecked "WholeParts.tlm" "a contract over all states",
      .notChecked "WholeParts.lib" "a contract over all states",
      .notChecked "WholeParts.drain" "a contract over all states",
      .notChecked "WholeParts.drainRepl" "a contract over all states",
      .notChecked "WholeParts.memcpy" "a contract over all states",
      .notChecked "WholeParts.tlmStack" "no check yet: tlmStack St + 624 ≤ Sr",
      .notChecked "WholeParts.claimStack" "no check yet: Sg + 1384 ≤ Sr",
      .notChecked "WholeParts.replRoom" "no check yet: rt.budget ≤ Sm",
      .notChecked "WholeParts.replTls" "no check yet: Sc + 176 + 624 ≤ Sr",
      .notChecked "WholeParts.replBound" "no check yet: replStack Sm + drainFrame + 176 + 624 ≤ Sr",
      .notChecked "WholeParts.sinkStack" "no check yet: Ss + 160 ≤ Sg",
      .notChecked "WholeParts.room" "no check yet: rt.budget + 2384 ≤ Sg",
      retIsK s_t "retOf" (ProverX64V3Clmul.Prove.CpuProveExecution.code) 3568,
      .notChecked "le" "no check yet: b ≤ 1",
      .notChecked "lt" "no check yet: 0 < w",
      .notChecked "le#2" "no check yet: w ≤ 2 ^ b",
      .notChecked "DispatchRt.RtAt" "no check yet: RtAt rt σ m.dmem",
      .notChecked "DispatchRt.forall" "no check yet: ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ [] → b ∈ σ.live",
      .notChecked "DispatchRt.PoolReady" "no check yet: PoolReady σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "DispatchRt.forall#2" "no check yet: ∀ (q : BitVec 64), PoolMem pool wp T m.dmem q → PoolMem pool wp T m0.d",
      .notChecked "DispatchRt.forall#3" "no check yet: ∀ i < T, ∀ (p : BitVec 64), InRange (lineBlock (lines i)).1 (lineBlock",
      .notChecked "DispatchRt.forall#4" "no check yet: ∀ b ∈ σ.live, b ∉ σ0.live → ∀ (p : BitVec 64), InRange b.1 b.2 p → RtM",
      .notChecked "DispatchRt.forall#5" "no check yet: ∀ (p : BitVec 64), σ.own p → σ0.own p ∨ (get? m0.dmem p).isNone = true",
      .notChecked "DispatchRt.SameThreads" "no check yet: SameThreads σ0 σ",
      .notChecked "exists" "no check yet: ∃ σp mp, PinStart rt σ0 T pool wp cell lanes sc m0 pin σp mp",
      .notChecked "TransformPreOnce.forall" "no check yet: ∀ (q : BitVec 64), scratchRet m Sr q → ¬InHole q ∧ ¬(readJobP cx σ0 T ",
      .notChecked "TransformPreOnce.forall#2" "no check yet: ∀ (q : BitVec 64), JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin",
      .notChecked "TransformPreOnce.forall#3" "no check yet: ∀ (q : BitVec 64), HeapAt (readHeap lanes m0 pin) m.dmem q → ¬Dispatch",
      .notChecked "TransformPreOnce.forall#4" "no check yet: ∀ (q : BitVec 64), (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q → ",
      .notChecked "TransformPreOnce.forall#5" "no check yet: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "TransformPreOnce.DispatchOff" "no check yet: DispatchOff Sr σ T pool wp { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "TransformPreOnce.JobOff" "no check yet: JobOff Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines := li",
      .notChecked "TransformPreOnce.InTaskOff" "no check yet: InTaskOff ({ tbs := sc.tbs, off := sc.off, lines := lines }.tbs 0 + ad",
      .notChecked "TransformPreOnce.exists" "a contract over all states",
      .notChecked "TransformPreOnce.SinkAdmissibleOnce" "a contract over all states",
      .notChecked "TransformPreOnce.CallerMem" "no check yet: CallerMem Sr σ T pool wp cell { tbs := sc.tbs, off := sc.off, lines :=",
      .notChecked "SinkSpec" "a contract over all states",
      .notChecked "Steps" "no check yet: (readJobP cx σ0 T sc lanes m0 msg pin a).Steps",
      .notChecked "Composes.refl" "no check yet: ∀ (d : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d",
      .notChecked "Composes.symm" "no check yet: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "Composes.writes" "no check yet: ∀ (f : ℕ) (xs : List K) (d : DataMem), SameOutside d ((readJobP cx σ0 ",
      .notChecked "Composes.heap" "no check yet: ∀ (f : ℕ) (xs : List K) (d : DataMem) (p : BitVec 64), HeapAt (readHea",
      .notChecked "Composes.mapped" "no check yet: ∀ (d : DataMem) (p : BitVec 64), (readJobP cx σ0 T sc lanes m0 msg pin",
      .notChecked "Composes.inv" "no check yet: ∀ (d d' : DataMem), AgreeJH (readJ m0 lanes pin) (readHeap lanes m0 pi",
      .notChecked "Composes.invSame" "no check yet: InvSame (readJobP cx σ0 T sc lanes m0 msg pin a).Same (readJobP cx σ0 ",
      .notChecked "Composes.notDone" "no check yet: ∀ (d d' : DataMem), AgreeJH (readJ m0 lanes pin) (readHeap lanes m0 pi",
      .notChecked "Composes.notDoneSame" "no check yet: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "Composes.fits" "no check yet: ∀ (d d' : DataMem), AgreeJH (readJ m0 lanes pin) (readHeap lanes m0 pi",
      .notChecked "Composes.fitsSame" "no check yet: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "Composes.pre" "no check yet: ∀ (d d' : DataMem), AgreeJH (readJ m0 lanes pin) (readHeap lanes m0 pi",
      .notChecked "Composes.preSame" "no check yet: ∀ (d d' : DataMem), (readJobP cx σ0 T sc lanes m0 msg pin a).Same d d'",
      .notChecked "Composes.step" "no check yet: ∀ (G F : BitVec 64 → Prop) (f : ℕ) (xs : List K) (m e m' : DataMem), (",
      .notChecked "forall" "no check yet: ∀ (q : BitVec 64), InRange buf (8 * winWords m0 b) q → ¬(readJobP cx σ",
codeAt c_p s_p,
codeAt c_t s_t] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
