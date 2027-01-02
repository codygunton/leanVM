module

public import ProverEnd.FromCaller
public import ProverEnd.EachFromProgram
public import ProverEnd.WarmFromProgram
public import ProverEnd.PublicationFromCaller
public import ProverEnd.ExecutorFromCaller
public import ProverAsm.Witness.CallerCall
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# The ends for a Rust caller's call of `cpu::prove`: their premises hold together (x86-64)

**`caller_ends_together`**: there are a host, a call of `cpu::prove` and one execution of it (`Trace`) that meet every premise of `prove_from_caller_of_execute`, `each_execution_from_caller`, `warm_execution_from_caller`, `set_execution_from_caller`, `publication_own_caller` and
`_warm`, `executor_at_caller`, `_warm` and `_set`; their conclusions are in the statement. The theorem has no premise, so none of these ends is empty.

**It shows that the premises do not exclude each other, and no more.** The host is a model with a model library, not glibc (`ProverAsm/Witness/CallerCall.lean`). The pool and `TOPOLOGY` are set up at the call, so a first call is not covered. The program is one `XOR` with one function and one source line; it has
no hint and no witness stream, so the clauses on the witness's blocks ask nothing. **Which end the execution comes to is not said**: no case of a conclusion is shown to occur. An input on which the executor fails is not covered.
-/

namespace ProverEnd
open NativeRustcX64 LeanVM.Prover ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Model.End.Repr (callerShape)
open ProverAsm.Witness.CallerCall
open ProverX64V3Clmul.DispKit (Met PoolOwn TopoOwn Trace trace_exists)
attribute [-instance] ProverAsm.Model.End.Repr.shimShape

public section

/-- **All ends for a Rust caller, on one host, one call and one execution of it, with no premise.** -/
theorem caller_ends_together : ∃ (_ : Host) (rt : Runtime) (T Sw k cd : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List ProverAsm.Model.End.HeapBlock)
    (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) (Lw : List ProverAsm.Model.End.HeapBlock) (ex : LeanVM.Semantics.Execution x.prog) (hex : Exec.execute x.prog x.input x.adv = .ok ex) (e : Nat → MachineState),
    CallerPremises rt T Sw k cd σ x program bl tb off H m Lw ∧ Trace e ∧ e 0 = ⟨m, Host.addrOf k⟩ ∧
    -- `prove_from_caller_of_execute`
    Eventually (step1 Host.exe) (@ProgramEnd callerShape _ Unit (progCtx k rt T σ m) tb (tb + @ProverAsm.Runtime.addrOf instLabelsOfHost workerIdDtpoffLabel) off cd (rt.budget + 5896) (fun _ ↦ H) x _ (replayFactsOf hex)) ⟨m, Host.addrOf k⟩ ∧
    -- `each_execution_from_caller`, `warm_execution_from_caller`, `set_execution_from_caller`
    (∃ n, Met e (@ProgramCallEnd callerShape _ Unit (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n) ∧
    (∃ n, Met e (@ProgramWarmEnd callerShape _ Unit (progCtx k rt T σ m) tb off cd H x program bl) n) ∧
    (∃ n, Met e (@ProgramRunEnd callerShape _ true (fun _ ↦ False) (ProverX64V3Clmul.Execute.ExecOnce.PoolStops (progCtx k rt T σ m) tb off) Unit (progCtx k rt T σ m) tb off cd (rt.budget + 5896) H x program bl) n) ∧
    -- `publication_own_caller`, `publication_own_caller_warm`
    @CallPublication callerShape _ e Unit PagesOf (TopoOwn e rt tb) (PoolOwn e rt tb off) (LayoutStop e rt (T - 3968) cd) k cd (progCtx k rt T σ m) tb off x σ program bl m 0 ∧
    @CallPublication callerShape _ e Unit PagesOf (fun _ ↦ False) (fun _ ↦ False) (LayoutStop e rt (T - 3968) cd) k cd (progCtx k rt T σ m) tb off x σ program bl m 0 ∧
    -- `executor_at_caller`, and with the pool set up `executor_at_caller_warm`, `executor_at_caller_set`
    @ExecutorPlaced callerShape _ (TopoOwn e rt tb) (PoolOwn e rt tb off) Unit e (progCtx k rt T σ m) tb off (rt.budget + 5896) k H x ex hex program bl ∧
    @ExecutorPlaced callerShape _ (fun _ ↦ False) (fun _ ↦ False) Unit e (progCtx k rt T σ m) tb off (rt.budget + 5896) k H x ex hex program bl := by
  obtain ⟨_, rt, T, Sw, k, cd, σ, x, program, bl, tb, off, H, m, Lw, P, hT, hL, hb⟩ := programCall_witness
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  obtain ⟨ex, hex⟩ := P.halts
  obtain ⟨e, ht, h0⟩ := trace_exists (fun _ h ↦ absurd h (hL _)) ⟨m, Host.addrOf k⟩
  have hbase : (e 0).data.fsBase = Host.tp := by rw [h0]; exact hb
  have hs : SetupsSet m.dmem := ⟨⟨_, hT⟩, P.warm⟩
  have _ := executor_at_caller_warm (Block := Unit) P.warm P.reads P.list P.more P.prove P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.preOwned P.inputsOwned P.blocksLive P.valid P.rate ht hbase h0 hex
  exact ⟨_, rt, T, Sw, k, cd, σ, x, program, bl, tb, off, H, m, Lw, ex, hex, e, P, ht, h0,
    prove_from_caller_of_execute P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid P.rate hex,
    each_execution_from_caller P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid ht hbase h0,
    warm_execution_from_caller P.warm P.reads P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid P.rate ht hbase h0 hex,
    set_execution_from_caller hs.topo P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid P.rate ht hbase h0 hex,
    publication_own_caller P.reads P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid P.rate ht hbase h0 hex,
    publication_own_caller_warm P.warm P.reads P.list P.more P.prove P.execution P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.valid P.rate ht hbase h0 hex,
    executor_at_caller P.reads P.list P.more P.prove P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.preOwned P.inputsOwned P.blocksLive P.valid P.rate ht hbase h0 hex,
    executor_at_caller_set hs P.reads P.list P.more P.prove P.link E P.runtime P.df P.getenv P.stack P.worker P.call.pre.2.1 P.call P.ofInput P.spelled P.preOwned P.inputsOwned P.blocksLive P.valid P.rate ht hbase h0 hex⟩

end

end ProverEnd

#guard_axioms ProverEnd.caller_ends_together
