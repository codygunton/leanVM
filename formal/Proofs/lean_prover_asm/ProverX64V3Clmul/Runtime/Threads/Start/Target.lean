import ProverX64V3Clmul.Runtime.Threads.Start.Theorem

/-!
# C12.09: a worker's start, the row's statement over `StartSafe`

`C1209WorkerStart` is `startSafe_of`'s statement as a `Prop`, and `c1209WorkerStart` proves it by `startSafe_of`. It has
no second version of the content: the conclusion is `StartSafe` (`Start/Statement.lean`).

The examples that meet its premises: (a1) `ProverAsm.P03.Recorded.start_a1_recorded`, (a2)
`ProverAsm.P03.Recorded.start_a2_recorded` (`ProverAsm/P03/StartA2.lean`), both at the recorded host; (b) `two_start`
(`Examples/StartTwo.lean`, a-startslot; NOT on main) for two workers.
-/

namespace Deployment.C12.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

/-- **C12.09, a worker's start** (`StartSafe`). In every run, a thread `i` that stands at the run's first moment at a
place of its start (`StartMid`, RSP `sp`, the box in RDI) with the rest of `StartSafe`'s premises holds, at every moment
`M` before the first stop of any thread and the first end of its start (`StartEnd`):

- it is still in the start's own code (`StartPlace`: the C library's places, the start's functions, the pool loop's head
  before the first generation load), running and able to step (`RunsAt`); or
- its start ended at some `n' ≤ M`, and up to `n'` its steps wrote no byte of `F` (`Quiet`: only its `StartWr`, the
  bytes that `F` excludes) and met the atomicity clauses (`AtomOn`).

The end `StartEnd.ready` is the loop's head at its first generation load: `CURRENT` is the handle plus 16 (`current`),
`WORKER_ID` is the worker's number (`id`), `IN_TASK` is `1` (`inTask`), the handle is in the worker's record (`entry`,
its `Once` word `0`), the handle's count is `c + 2` with `c ≤ x0`. These four are given only in that end: the other ends
(`refused`, `fatal`, `alloc`) publish nothing.

**Not in it (@ owed):** that every start ends (no progress statement: a start that never ends stays at `RunsAt`), and
the other threads' behaviour (they only keep `R`: `KeepOn`).

- **Premises:** the start's places in the code (`Placed` of the twelve functions), `CxaThreadAtexitLinked`, the library's
  contracts at the layout's `errno` offset, and the run's premises of `startSafe_of`'s `hrun` (`DtorsOthers`,
  `KeysHeld`, `StackGotApart`, `BoxOthers`, `StartNoRead`), for some live blocks and keys `B`, `K`. -/
def C1209WorkerStart [Host] : Prop :=
  ∀ {G : Type} (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)
    {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop},
    (∀ g, Lg g → Call.ok g) →
    (∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) →
    (∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc) →
    (∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free) →
    CxaThreadAtexitLinked →
    ∀ {kts kst klz ks kh kr kd kg kl ki ko kc : Nat},
    Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts → Placed tlsStubCode kst →
    Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz →
    Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks →
    Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh →
    Placed ProverX64V3Clmul.Runtime.Register.code kr →
    Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd →
    Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg →
    Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl →
    Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki →
    Placed ProverX64V3Clmul.Isa.OnceCall.code ko →
    Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc →
    ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)) →
    (∃ (B : G → BitVec 64 → Nat → Prop) (K : G → Nat → Prop), LibContracts rt Call lib L.errnoOff B K ∧
      ∀ (r : Run (arch lib Call Spawn)), r.s 0 = S0 → ∀ (i M : Nat) (t0 : Thr MachineState)
        (sp box tp dp p wp np : BitVec 64) (x0 num nl c : Nat), (r.s 0).thr i = some t0 →
        StartStackIn L i rt sp →
        StartMid rt sp t0.tb box tp dp p wp np num nl c (view t0.st ((r.s 0).view (arch lib Call Spawn) i))
          ((r.s 0).view (arch lib Call Spawn) i) →
        (∀ j, j < M → NoStop (EndStop lib) (r.s j)) →
        (∀ j, j < M → ∀ t', (r.s j).thr i = some t' →
          ¬ StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) →
      DtorsOthers r i F K 0 M ∧ KeysHeld r i K 0 M ∧ StackGotApart rt sp ∧ BoxOthers r i F sp box B 0 M ∧
        StartNoRead r i F L box 0 M) →
    StartSafe lib Call Spawn rt L S0 Lg R F

/-- **C12.09 holds**, by `startSafe_of`. -/
theorem c1209WorkerStart [Host] : C1209WorkerStart :=
  fun lib Call Spawn ↦ startSafe_of lib Call Spawn

end Deployment.C12.Target

#guard_axioms Deployment.C12.Target.c1209WorkerStart
