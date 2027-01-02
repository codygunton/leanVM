import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
import ProverX64V3Clmul.Runtime.Witness.Joint.SegRunState

/-!
# P.06: states that meet the premises of `execute_once`'s clause and of the walk's clause (x86-64)

On `ColdLib.host2` (`Joint/ExecuteOnce.lean`), with a pool of two threads, for the program of one `XOR`.

- **`once_meets`**: all premises of the clause of `P06SeedFixed` on `execute_once` hold at one state. An execution from `cpu::prove`'s call reaches this state.
- **`walk_meets`**: all premises of the clause of `P06EventsFixed` on the walk hold at one state: the entry of `walk::<Mem>`, for the whole run of the program (the stop `never`). An execution
  from a built state at directive 1216 of `execute_once` reaches it.

The outer premises of the two texts hold with them, so each clause gives its conclusion there (`OnceMeets.goes`, `WalkMeets.goes`).

**What they do not show**: a run of the prover from its C entry that comes to these states. The start of the first execution is built too. The program has no witness and no hint, and the pool is set up,
so the premise on a run with no pool (`SetupConditions`) asks nothing here; `NoPoolOnce.lean` has a state with no pool.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Model.Execute (WalkState planNew)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End.Repr (shimShape callRepr)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld)
open ProverX64V3Clmul.DispKit (Trace)
open Frozen.P06

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

section
variable [Host] {k ks ke km Sw kp cd S0 T : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl Lw : List ProverAsm.Model.End.HeapBlock} {tb : BitVec 64} {off : Nat}
  {H : BitVec 64 → Prop} {m0 : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}

/-- The premises at the call of `execute_once` that the run of `cpu::prove` reaches, for a program with no witness. -/
private theorem onceMeets_of (P : CallPremises shimShape (wrt 1312) S0 Sw kp cd σ x program bl tb off H m0 Lw) (E : ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es)
    (hmc : ∀ S, MemcpySpec (wrt 1312) S) (hsp : (rspOf m0).toNat = 0x40000008) (hi : HeapInv σ m0.dmem Cells1216.bump0) (hT : TopologyAt T m0.dmem) (h3 : program.decoded.witness = [])
    (h4 : program.decoded.mainFrame = 0) :
    ∃ (t : Nat → MachineState) (j : Nat) (c : ExecOnce.Call) (w : RunStart), Trace t ∧ (t 0).pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ¬ PoolUninit w.m0.dmem ∧ TopologyAt T (t j).data.dmem ∧
      ∀ kl, OnceMeets ((wrt 1312).withBudget 1312) 1312 tb (tb + addrOf workerIdDtpoffLabel) off kl x program c true w (t j) := by
  obtain ⟨t, j, ht, h0, h1, h2, -, -, hT'⟩ := ready_of P E hmc hsp hi hT
  have htb : σ.tls 0 = tb := h2.pool.elim fun _ h ↦ h.tls
  refine ⟨t, j, callOf ((wrt 1312).withBudget 1312) (8000 + segRunFrame) σ program (t j).data, ⟨S0, bl, x.rho, σ, H, m0, H, bl⟩, ht, by rw [h0], P.warm, hT', fun kl ↦
    { data := rfl
      runtime := rfl
      thread := htb
      room := by
        show 1312 + 5896 + 5136 ≤ 8000 + 5136
        decide
      code := ⟨k, ke, ks, by rw [h1]; exact E.once.label (j := 0) rfl, E.once, E.walk, E.seg⟩
      program := E.made
      tables := h2.tabled P.call.tables
      frame := ⟨rfl, by
        show program.decoded.mainFrame < _
        rw [h4]
        decide⟩
      names := rfl
      pool := by
        show ∃ pool : PoolSt, pool.At σ (σ.tls 0) _ off _
        rw [htb]
        exact h2.pool
      call := ⟨E.valid, ⟨E.start, E.loaded, h2⟩, fun b hb ↦ by
        rw [h3] at hb
        cases hb⟩
      setups := fun hu ↦ absurd hu P.warm }⟩

/-- The premises at the call of the walk, from the built state in that call of `execute_once`. -/
private theorem walkMeets_built (P : CallPremises shimShape (wrt 1312) S0 Sw kp cd σ x program bl tb off H m0 Lw) (E : ExecPremises 1312 k ks ke km Sw σ x program bl tb off S0 H m0 m1 y es)
    (hmc : ∀ S, MemcpySpec (wrt 1312) S) (hsp : (rspOf m0).toNat = 0x40000008) (hi : HeapInv σ m0.dmem Cells1216.bump0) (hT : TopologyAt T m0.dmem)
    (f1 : program.decoded.prog.length = 1) (f2 : program.decoded.hints = []) (f3 : program.decoded.witness = []) (f4 : program.decoded.mainFrame = 0) :
    ∃ (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx), Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ WalkMeets ((wrt 1312).withBudget 1312) 1312 c c.x0 .never (t j) := by
  obtain ⟨t0, j0, -, -, -, hpre, hheap, hrsp, hT'⟩ := ready_of P E hmc hsp hi hT
  obtain ⟨wb, t, j, r, tab, ht, h0, hb, h⟩ := seg_call_built E.once E.seg E.walk E.noLib E.thread E.start E.loaded E.made E.valid hpre hheap hrsp hT' f1 f2 f3 f4 false
  obtain ⟨-, -, pb, bl1, -, hpc, -, -, hP⟩ := h
  obtain ⟨R, hP⟩ : ∃ R, WalkMem.WalkMemPre (fixedKit R rowsHeld) _ _ _ _ _ _ _ _ _ _ _ := ⟨_, hP⟩
  let c : SegRun.Top.Ctx :=
    { K := fixedKit R rowsHeld, KSreads := fun _ ↦ False, KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := (wrt 1312).withBudget 1312, S := 8000 + 2448, σ0 := r,
      plan := (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1, prog := x.prog, threads := T,
      x0 := seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1,
      es0 := [], bl0 := bl1, tb0 := tab, m0 := (t j).data, k := ks }
  have hr : ∃ r, ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 = .ok r := by
    have h := seed_walk_ok E.serial (s0 := c.x0) rfl
    cases he : ProverAsm.Model.Execute.walk c.plan .never c.x0.2.2 c.x0.1 c.x0.2.1 with
    | ok r => exact ⟨r, rfl⟩
    | error e => exact absurd ⟨e, he⟩ h
  obtain ⟨⟨b, m, r', ks'⟩, hr⟩ := hr
  exact ⟨t, j, c, ht, h0, rfl, by
    show 1312 + 3344 ≤ 8000 + 2448
    decide, ⟨ke, E.walk, hpc⟩, ⟨b, m, r', ks', hr⟩, ⟨nofun, seed_sizes⟩, r, [], bl1, tab, hP⟩

end

/-- **All premises of the clause of `P06SeedFixed` on `execute_once` hold at one state**, `t j`, with the text's outer premises. The execution `t` starts at `cpu::prove`'s call. -/
theorem once_meets : ∃ (_ : Host) (rt : Runtime) (startStack L Sw off : Nat) (tls cell : BitVec 64),
    (RuntimeContracts rt L Sw tls cell off ∧ GetenvDbgProfSpec rt L ∧ SeedLinked pinnedFns ∧ ProverX64V3Clmul.DispKit.LibDf rt L tls off ∧ SeedStacks startStack L Sw) ∧
      ∃ (x : ProverAsm.Statement.Input) (p : ProverAsm.Model.Shim.Program) (t : Nat → MachineState) (j : Nat) (c : ExecOnce.Call) (w : RunStart), Trace t ∧
        (t 0).pc = Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel ∧ ¬ PoolUninit w.m0.dmem ∧ TopologyAt 2 (t j).data.dmem ∧ ∀ kl, OnceMeets rt L tls cell off kl x p c true w (t j) := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, hT⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  have hw : 1312 + 51888 ≤ Sw := P.worker
  exact ⟨_, (wrt 1312).withBudget 1312, 1312 + 10608 + Shim.Start.fsz, 1312, Sw, _, _, _, ⟨E.runtime.withBudget, P.getenv, seedLinked_of P.list P.more (ProverAsm.Witness.CallHost.tables_pos ProverAsm.Witness.ColdLib.windows2),
    .of_contracts ProverAsm.Witness.ColdLib.dfKept2 E.runtime.withBudget, ⟨Nat.le_refl _, by omega⟩⟩, _, _, onceMeets_of P E memcpy2 rfl (heapQ ProverAsm.Witness.ColdLib.hostFacts2).1 hT rfl rfl⟩

/-- **All premises of the clause of `P06EventsFixed` on the walk hold at one state**, `t j`, with the text's outer premises. The execution `t` starts at a built state at directive 1216 of `execute_once`. -/
theorem walk_meets : ∃ (_ : Host) (rt : Runtime) (L Sw off : Nat) (tls cell : BitVec 64),
    (RuntimeContracts rt L Sw tls cell off ∧ EventsLinked pinnedFns off ∧ ProverX64V3Clmul.DispKit.LibDf rt L tls off) ∧
      ∃ (k : Nat) (t : Nat → MachineState) (j : Nat) (c : SegRun.Top.Ctx), NativeRustcX64.Placed ExecuteExecuteOnce.code k ∧ Trace t ∧ (t 0).pc = Host.addrOf (k + 1216) ∧ WalkMeets rt L c c.x0 .never (t j) := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, P, hT⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of P
  obtain ⟨t, j, c, h⟩ := walkMeets_built P E memcpy2 rfl (heapQ ProverAsm.Witness.ColdLib.hostFacts2).1 hT rfl rfl rfl rfl
  exact ⟨_, _, 1312, Sw, _, _, _, ⟨E.runtime.withBudget, eventsLinked_of P.list P.more P.call.loaded, .of_contracts ProverAsm.Witness.ColdLib.dfKept2 E.runtime.withBudget⟩, k, t, j, c, E.once, h⟩

#guard_axioms once_meets
#guard_axioms walk_meets

end ProverX64V3Clmul.Runtime.Witness.Joint
