import ProverX64V3Clmul.Runtime.Witness.Joint.ExecuteOnce
import ProverX64V3Clmul.Runtime.Witness.Joint.States.AppendTwo
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
import ProverX64V3Clmul.Runtime.StopAbort
import ProverX64V3Clmul.Shim.PoolEntry.FixedTarget
import ProverX64V3Clmul.Shim.PoolEntry.FrozenAtProver
import ProverAsm.Heavy

/-!
# P.05: the return of `RowSet::append`, at a state with two threads (x86-64)

**`append_return_two`**: all premises of `P05AppendReturnFixed` hold at one state of the model host `ColdLib.host2`, at the entry of `RowSet::append`: a ready pool of two threads, two parts with one `XOR` row each, and an empty
`RowSet` of the caller (`States/AppendTwo.lean`). The code, the library's contracts and the dispatch's contract are those of the host. So the clause gives its conclusion there (`append_returns_two`): the run returns with
`AppendRetOff`, or it ends at a failed allocation.

**What it does not show**: that a run of the prover comes to this state. The library is a model on one thread: the second thread is in the runtime's state and in the pool's memory.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.RawVec
open ProverAsm.Runtime.LibcWitness.Two (tbE)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.CallerCall ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Trace.Append
open Wave0.Runtime
open Frozen.P05 hiding ImageLink

attribute [local instance high] instLabelsOfHost

public section

/-- **The premises of `P05AppendReturnFixed`**, the outer ones first, for the runtime `rt`, the library's stack `S`, a worker's `Sw`, a claim's `Sd`, the call's `Sappend`, and the call's values `C` at the state `st`. -/
structure AppendMet [Host] (rt : Runtime) (S Sw Sd Sappend : Nat) (tb cell : BitVec 64) (off K0 KD KS KT : Nat) (C : CallG) (st : MachineState) : Prop where
  bodies : BodiesPlaced RuntimeBodies
  runtime : RuntimeContracts rt S Sw tb cell off
  places : C.tbk = tb ∧ C.cell = cell ∧ C.off = off
  room : S ≤ Sd ∧ Sd ≤ Sw ∧ Sd + drainFrame ≤ Sappend
  code : NativeRustcX64.Placed RowSetAppend.code K0
  drow : NativeRustcX64.Placed TraceRowsClosure0.code KD
  srow : NativeRustcX64.Placed TraceRowsClosure03.code KS
  krow : NativeRustcX64.Placed TraceRowsClosure02.code KT
  drain : ClaimDrains rt Sd C.cell C.off
  grow : GrowOneStopFor AllocAbort eventGrowOneSym 32 8 rt Sappend
  malloc : MallocSpec rt Sappend
  reserve : ReserveStopFor AllocAbort coreReserveSym 24 8 rt Sappend
  tls : TlsGetAddrSpec rt Sappend C.tbk
  plt : PltJmp "__tls_get_addr"
  free : FreeSpec rt Sappend
  frame : 56 ≤ Sd
  budget : rt.budget ≤ Sd + drainFrame
  site : AppendCallSite rt Sappend Sw Sd C st.data
  entry : st.pc = Kraken.label! rowSetAppendSym

/-- The clause at a state with its premises. -/
theorem AppendMet.goes [Host] {rt : Runtime} {S Sw Sd Sappend off K0 KD KS KT : Nat} {tb cell : BitVec 64} {C : CallG} {st : MachineState} (h : AppendMet rt S Sw Sd Sappend tb cell off K0 KD KS KT C st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), Body.AppendRetOff rt Sappend C st.data σ' l' st') st :=
  p05_appendReturn_fixed h.bodies h.runtime Sappend Sd C h.places.1 h.places.2.1 h.places.2.2 h.room.1 h.room.2.1 h.room.2.2 _ _ _ _ h.code h.drow h.srow h.krow h.drain h.grow h.malloc h.reserve h.tls h.plt h.free h.frame
    h.budget h.site h.entry

/-- **All premises of `P05AppendReturnFixed` hold at one state**, with two threads in `TOPOLOGY` and a pool, and two parts with one `XOR` row each. -/
theorem append_return_two : ∃ (_ : Host) (rt : Runtime) (S Sw Sd Sappend : Nat) (tb cell : BitVec 64) (off K0 KD KS KT : Nat) (C : CallG) (st : MachineState),
    AppendMet rt S Sw Sd Sappend tb cell off K0 KD KS KT C st ∧ TopologyAt 2 st.data.dmem ∧ C.T = 2 ∧ C.P = 2 ∧ ∀ p < 2, C.nc .xor p = 1 ∧ C.cl .xor p 0 = 1 := by
  let _ : Host := host2
  obtain ⟨_⟩ := end_exists
  obtain ⟨kp, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  have hR := E.runtime
  have hp := E.segCode.finish E.extra
  have F : FinishCalls (wrt 1312) (8000 + WalkMem.walkFrame) (7440 + SegRun.workerFrame) _ _ _ := .of_contracts hR hp E.segCode.merge.rustAlloc (by decide) E.worker (by decide) (by decide)
  obtain ⟨-, -, ⟨_, f3⟩, ⟨_, f4⟩, ⟨_, f5⟩, ⟨_, f6⟩, -, -, -, ⟨_, f10⟩, ⟨_, f11⟩, ⟨_, f12⟩⟩ := hp
  rw [tb_eq] at hR F
  have hR : RuntimeContracts (wrt 1312) 1312 (7440 + SegRun.workerFrame) _ _ _ := ⟨hR.1, fun S' h1 h2 ↦ hR.2.1 S' h1 (Nat.le_trans h2 E.worker), hR.2.2⟩
  have hg : GrowOneStopFor AllocAbort eventGrowOneSym 32 8 (wrt 1312) 10456 := (event_abort f10 f12 F.malloc F.realloc (by decide)).stop
  have hv : ReserveStopFor AllocAbort coreReserveSym 24 8 (wrt 1312) 10456 :=
    reserve_core_few f11 f12 F.malloc F.realloc (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨σ, d, h, H, hi, hd⟩ := AppendTwo.state_two hostFacts2
  exact ⟨_, wrt 1312, 1312, 7440 + SegRun.workerFrame, 7440 + SegRun.workerFrame, 10456, _, _, _, _, _, _, _, AppendTwo.callA (PlaceCells.startOf Place.All.cellsAt) σ, ⟨AppendTwo.mA d, Kraken.label! rowSetAppendSym⟩, {
    bodies := fun b hb ↦ code_at_prover P.list b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    runtime := hR
    places := ⟨rfl, congrArg (· + addrOf workerIdDtpoffLabel) tb_eq, rfl⟩
    room := ⟨by decide, Nat.le_refl _, by decide⟩
    code := f3
    drow := f4
    srow := f5
    krow := f6
    drain := by
      rw [show (AppendTwo.callA (PlaceCells.startOf Place.All.cellsAt) σ).cell = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq]
      exact F.drain.claims
    grow := hg
    malloc := F.malloc.up (by decide)
    reserve := hv
    tls := F.tlsGet.up (by decide)
    plt := F.plt
    free := F.free.up (by decide)
    frame := by decide
    budget := by decide
    site := AppendTwo.append_site_at H hostFacts2 hd ColdFill.threads2 ⟨_, hi⟩ (by decide) (by decide) (by decide)
    entry := rfl }, (H.ready hostFacts2 ColdFill.threads2).1.1, rfl, rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **The clause's conclusion at that state.** -/
theorem append_returns_two : ∃ (_ : Host) (rt : Runtime) (Sappend : Nat) (C : CallG) (st : MachineState), st.pc = Kraken.label! rowSetAppendSym ∧ TopologyAt 2 st.data.dmem ∧
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), Body.AppendRetOff rt Sappend C st.data σ' l' st') st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, h2, -⟩ := append_return_two
  exact ⟨_, _, _, _, _, h.entry, h2, h.goes⟩

end

#guard_axioms append_return_two
#guard_axioms append_returns_two

end ProverX64V3Clmul.Runtime.Witness.Joint
