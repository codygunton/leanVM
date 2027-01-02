import ProverX64V3Clmul.Shim.ProveJoin.Rows.Exec
import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Heavy

/-!
# C8.08 and C8.10 at the caller: `prove_execution` from the bus to the tables' claims
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-! ## `prove_execution` from the bus to the table sumcheck -/

/-- **What `prove_execution` holds from its call of the table sumcheck on**: the commitment for the opening, the columns' views, the bus's five claims and its point. `a` names the columns and the layout, as the bus
had them; `s` is the specification's state after the bus. -/
structure AfterBus (own : List (BitVec 64 × Nat)) (T : Nat) (x : ProverAsm.Statement.Input) (W : Witness) (z : List E × E) (mx : MachineData) (a : BalanceArgs) (s : BusState) (q : BitVec 64) (stack : List K) (bufs : DataBufs)
    (zb : BitVec 64) (m : MachineData) : Prop where
  data : a.L = W.layout ∧ a.colsA = W.cols
  views : Views own W q a
  columns : ∀ i < a.cols.length, KsAt m.dmem (a.colBufs.getD i 0) (a.cols.getD i [])
  commitment : CommitmentKept own T x W z mx q stack bufs zb m
  claims : ClaimsHeld own m.dmem (xf mx 480) (busProofOf a s).claims
  point : VecHeld own m.dmem (xf mx 504) s.point

/-- **What the bus's result holds**, its blocks in `bus`: the claims at 480, the point at 504 and the three sides' forms from 528. Each block is
named once, and the transcript's proof, which the bus may have moved, has another; the claims' `Vec`, which grows later, holds its whole block. -/
structure BusHeld (bus : List (BitVec 64 × Nat)) (mx : MachineData) (a : BalanceArgs) (s : BusState) (m : MachineData) : Prop where
  claims : ClaimsHeld bus m.dmem (xf mx 480) (busProofOf a s).claims
  point : VecHeld bus m.dmem (xf mx 504) s.point
  forms : ∀ l < 3, FormsHeld bus m.dmem (xf mx (528 + 24 * l)) (sideForms a s l)
  drops : Named bus (proofFree m.dmem (xf mx 960) ++ busFree m.dmem (xf mx 480))
  claimsBlock : VecOwn bus m.dmem 56 (xf mx 480)

open ProverX64V3Clmul.DropGlue (vecFree) in
/-- **The six inputs at `p` have their own blocks**, which the code frees after the table sumcheck: the array, and for each table its coefficients' and its products' buffers (`inputs`), unless their capacity is `0`. The
other held blocks are `rest`. -/
def InputsOwn (own rest : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) : Prop :=
  ∃ inputs, own = (p, 6 * tableInputBytes) :: (inputs ++ rest) ∧
    inputs.map (·.1) = (List.range 6).flatMap fun t ↦ vecFree d (ProverAsm.Statement.Commit.off p (tableInputBytes * t)) ++ vecFree d (ProverAsm.Statement.Commit.off p (tableInputBytes * t + 24))

/-- The jobs of `prove_execution` up to the table sumcheck's call, and up to its return. -/
def execJobAllocsTable [Host] (calls : List LibSite) : Prop := ∃ c1 c2, execJobAllocs c1 ∧ leafJobAllocs c2 ∧ calls = c1 ++ c2
def execJobAllocsAfter [Host] (calls : List LibSite) : Prop := ∃ c1 c2, execJobAllocsTable c1 ∧ tableJobAllocs c2 ∧ calls = c1 ++ c2

/-- **The state at the call of `table_sumcheck::prove`**, in the run of `prove_execution` entered at `mx`. `TableCallInputs` says what it is. -/
def TablesAt [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData)
    (W : Witness) (z : List E × E) (ps : ProverAsm.Model.Transcript.ProverState) (sp0 : Sponge) (σ' : RtState) (T' : Nat) (pool' : BitVec 64) (wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (a : BalanceArgs) (s : BusState) (xi : E) (sp : Sponge) (bytes : List UInt8) (ta : TableArgs) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Kraken.label! tableProveLabel ∧ retOf st.data = Host.addrOf (cd + (tableCall + 1)) ∧
    BusStart x W z ps ∧ ProverAsm.Model.Transcript.Holds ps.fs sp0 ∧
    transcriptRun (tableStart a.L a.colsA) sp0 = some ((s, xi), sp, bytes) ∧
    ExecKept rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 8 st.data ∧ TableCall rt (S - 2944) σ' T' pool' wp' tb cell sc' ta st.data ∧
    ta.zeta = s.point ∧ ta.ts.map ProverAsm.Contract.Bus.toInput = busInputs a s xi ∧
    (∀ t < 6, (ta.bufs.getD t default).cols = (a.colBufs.drop (LeanVM.Protocol.Verifier.globalColumnBases.getD t 0)).take (ta.ts.getD t default).cols.length) ∧
    (ta.ps.sponge = sp ∧ ta.ps.proof = ps.proof ++ bytes ∧ ta.ps.openings = [] ∧ reg st.data .r8 = xf mx 960 ∧ ∀ b ∈ ta.ps.heap.blocks, b ∈ own) ∧
    reg st.data .rdi = xf mx 1712 ∧ AfterBus own T' x W z mx a s q stack bufs zb st.data ∧
    reg st.data .r14 = reg st.data .rsi ∧ ∃ rest bus b, InputsOwn own rest st.data.dmem (reg st.data .rsi) ∧ AfterBus rest T' x W z mx a s q stack bufs zb st.data ∧ (∀ c ∈ ta.ps.heap.blocks, c ∈ rest) ∧
      LiveWords rest (takenLater rest ta.ps.heap bufs q zb mx st.data) x W a mx b st.data ∧ BusHeld bus mx a s st.data ∧
      ∀ c ∈ bus, c ∈ rest ∧ c ∉ b.all a.cols.length ∧ (c ∈ takenLater rest ta.ps.heap bufs q zb mx st.data → c ∈ ta.ps.proofBlock)

/-- **C8.08, the table sumcheck's inputs** (`cpu/mod.rs`, `table_inputs`): from the entry of `prove_execution` to its call of `table_sumcheck::prove`, over the whole bus.

There the transcript is the specification's after the bus and the draw of `ξ` (`tableStart`): one draw, and nothing sent. The call has the bus's point and the six tables in the order of the schema (`busInputs`): the form
of a table is the sum of its push, pull and count forms at the weights `1`, `ξ`, `ξ²`. Each table's columns are the addresses that the bus had (`views`): the original ones, not copies.

The ends are those of `BusCallInputs`, with the allocations of the bus. The call is made once, so the run comes to the cut once. -/
def TableCallInputs [Host] : Prop :=
  FromExecution execJobAllocsTable tableCall fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦ ∃ W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb,
    TablesAt cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps sp0 σ' T' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st

/-- **C8.10 at the caller**: from the entry of `prove_execution` to the return of `table_sumcheck::prove` (the directive after the call). The transcript is the specification's after the bus, the draw and the table
sumcheck; the six tables' claims are at 1712; and the commitment, the columns and the bus's five claims are still there for the opening. -/
def TableClaimsInExecution [Host] : Prop :=
  FromExecution execJobAllocsAfter (tableCall + 1) fun cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx st ↦
    st.pc = Host.addrOf (cd + (tableCall + 1)) ∧
      ∃ W z ps sp0 σ' T' pool' wp' sc' own a s xi chi ts sp bytes psv q stack bufs zb, BusStart x W z ps ∧ ProverAsm.Model.Transcript.Holds ps.fs sp0 ∧ ts.map ProverAsm.Contract.Bus.toInput = busInputs a s xi ∧
        transcriptRun ((tableStart a.L a.colsA).bind fun y ↦ (tableSumcheckA y.1.point ts).bind fun c ↦ .ret (y, c)) sp0 = some (((s, xi), chi, ts.flatMap fun t ↦ (tableClaim chi t).2), sp, bytes) ∧
        ExecKept rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own 0 st.data ∧
        TranscriptNow own σ' st.data.dmem (xf mx 960) ⟨sp0, ps.proof, [], psv⟩ sp bytes ∧
        TableClaimsHeld own st.data.dmem (xf mx 1712) chi ts ∧ AfterBus own T' x W z mx a s q stack bufs zb st.data

end ProverX64V3Clmul.Shim.ProveJoin.Rows
