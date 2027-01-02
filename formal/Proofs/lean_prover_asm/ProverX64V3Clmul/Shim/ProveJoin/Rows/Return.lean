import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverX64V3Clmul.Shim.ProveJoin.Rows.StageEnds
import ProverAsm.Runtime.X64.Spawn.ClaimBudget
import ProverAsm.Heavy

/-!
# `prove_execution` returns with the specification's result, from the rows
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Contract.Bus.Balance ProverAsm.Statement.Whir
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Trace TopoOwn PoolOwn)
open ProverX64V3Clmul.Runtime (MemoryAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {off : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {r : Nat → MachineState} {i : Nat}

/-- What the callees' rows ask of the library, the code and the stack. -/
private theorem InExecution.callees (H : InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i) :
    (Trace r ∧ (r 0).data.fsBase = Host.tp) ∧ ListPlaced ∧ (HoleOff rt) ∧ rt.budget + 124480 ≤ S - 2944 ∧ ∃ Sw, BusCalls rt rt.budget Sw tb cell off := by
  obtain ⟨_, _, _, b, _, Sw, _, _, _, _, _, _, _, ⟨e1, e2⟩, -, hl, hm, -, -, B, hw, hh, -, -, hr, hbase, -⟩ := H
  have key : ∀ n s : Nat, n + 128448 ≤ s → n + 124480 ≤ s - 1024 - 2944 := fun n s h ↦ by omega
  rw [e1] at hh
  rw [e1, e2]
  exact ⟨⟨hr, hbase⟩, hl, hh, key b.rt.budget b.S B.build, Sw, hl, hm, B.contracts, B.df, hw⟩

private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program} (ha : ProverAsm.Statement.X64.proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

omit [Host] in
private theorem state_at {st : MachineState} {a : Int64} (h : st.pc = a) : st = ⟨st.data, a⟩ := by rw [← h]

omit [Host] in
/-- The callees' stacks fit. -/
private theorem callee_stacks (S0 : Nat) : busStack S0 ≤ S0 + 124480 ∧ keccakNeed S0 ≤ S0 + 124480 ∧ pcsNeed S0 ≤ S0 + 124480 := by
  refine ⟨by unfold busStack; omega, by unfold keccakNeed; omega, ?_⟩
  obtain ⟨-, -, e, -⟩ := ProverAsm.Commit.X64.Keep.stack_eqs S0
  have h1 : ProverAsm.Contract.Whir.recFrame ≤ 8192 := by decide
  unfold pcsNeed openNeed ProverAsm.Contract.Whir.recStack
  generalize ProverAsm.Commit.X64.Keep.transformStack S0 = t at *
  show ProverAsm.Contract.Whir.pcsOpenFrame + (48 + 4 * 4096 + 1624 + 8 + (ProverAsm.Contract.Whir.recFrame + 8 + t)) ≤ S0 + 124480
  have h2 : ProverAsm.Contract.Whir.pcsOpenFrame ≤ 512 := by decide
  omega

/-! ## The callees at their calls -/

/-- **The bus at its call**, from C8.07. -/
theorem bus_returns (h : ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (H : InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i) {j : Nat} (hj : i ≤ j)
    (A : ∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb, BusCall cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb (r j)) :
    ∃ j', j ≤ j' ∧ (BusReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j' ∨ MemoryAbort (r j')) := by
  obtain ⟨⟨hr, hbase⟩, hl, -, hS, Sw, B⟩ := H.callees
  obtain ⟨k, hk⟩ := placed_at hl 0 (b := 73) rfl rfl
  obtain ⟨W, z, ps, σ', T', pool', wp', sc', own, a, q, stack, bufs, zb, A⟩ := A
  obtain ⟨j', hj', h⟩ := (h rt rt.budget Sw tb cell off B k hk (S - 2944) σ' T' pool' wp' sc' a (r j).data ((callee_stacks _).1.trans hS) rfl A.kept.tbs.2 A.call).along_trace hr hbase (state_at A.pc)
  refine ⟨j', hj', h.imp (fun h ↦ ⟨W, z, ps, σ', T', pool', wp', sc', own, a, q, stack, bufs, zb, j, hj, hj', A, h⟩) fun ⟨_, hc, h⟩ ↦ stageStop_abort (fun s hs ↦ leafJobs_abort hc s hs _) h⟩

/-- **The table sumcheck at its call**, from C8.10. -/
theorem tables_return (h : ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off) (H : InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i) {j : Nat} (hj : i ≤ j)
    (A : TablesCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j) : ∃ j', j ≤ j' ∧ (TablesReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j' ∨ MemoryAbort (r j')) := by
  obtain ⟨⟨hr, hbase⟩, hl, -, hS, Sw, B⟩ := H.callees
  obtain ⟨k, hk⟩ := placed_at hl 0 (b := 86) rfl rfl
  obtain ⟨W, z, ps, sp0, σ', T', pool', wp', sc', own, a, s, xi, sp, bytes, ta, q, stack, bufs, zb, A⟩ := A
  obtain ⟨hpc, -, -, -, -, kept, call, -⟩ := id A
  obtain ⟨j', hj', h⟩ := (h rt rt.budget Sw tb cell off B k hk (S - 2944) σ' T' pool' wp' sc' ta (r j).data ((callee_stacks _).1.trans hS) rfl kept.tbs.2 trivial call).along_trace hr hbase (state_at hpc)
  refine ⟨j', hj', h.imp (fun h ↦ ⟨W, z, ps, sp0, σ', T', pool', wp', sc', own, a, s, xi, sp, bytes, ta, q, stack, bufs, zb, j, hj, hj', A, h⟩) fun ⟨_, hc, h⟩ ↦ stageStop_abort (fun s hs ↦ tableJobs_abort hc s hs _) h⟩

/-- **The Keccak reduction at its call**, from C9.17:wholeKeccak. -/
theorem reduction_returns (h : ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (H : InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i) {j : Nat} (hj : i ≤ j)
    (A : ReductionCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j) : ∃ j', j ≤ j' ∧ (ReductionReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j' ∨ MemoryAbort (r j')) := by
  obtain ⟨⟨hr, hbase⟩, hl, hh, hS, Sw, B⟩ := H.callees
  obtain ⟨k, hk⟩ := placed_at hl 6 (b := 58) rfl rfl
  obtain ⟨v, e, o, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, b, ptrs, c, A⟩ := A
  obtain ⟨hpc, -, -, -, -, call, hm, -⟩ := id A
  obtain ⟨j', hj', h⟩ := (h rt rt.budget Sw tb cell off B hh k hk (S - 2944) (keccakSteps v.W) (keccakColumn v.W) c ((callee_stacks _).2.1.trans hS) rfl call).along_trace hr hbase (hm ▸ state_at hpc)
  refine ⟨j', hj', h.imp (fun h ↦ ⟨v, e, o, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, b, ptrs, c, j, hj, hj', A, h⟩) fun ⟨_, hc, h⟩ ↦ stageStop_abort (fun s hs ↦ keccakJobs_abort hc s hs _) h⟩

/-- **The opening at its call**, from C10.12:pcsOpen and the two facts on values. -/
theorem opening_returns (h : ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (v1 : OpeningAccepted) (v2 : RunIsProof) (hx : ValidInput x) (hρ : x.RateOk) (H : InExecution cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i) {j : Nat}
    (hj : i ≤ j) (A : OpeningCalled cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r j) : ∃ j', j ≤ j' ∧ (OpeningReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r i j' ∨ MemoryAbort (r j')) := by
  obtain ⟨⟨hr, hbase⟩, hl, hh, hS, Sw, B⟩ := H.callees
  obtain ⟨k, hk⟩ := placed_at hl 14 (b := 37) rfl rfl
  obtain ⟨v, e, o, op, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, a, A⟩ := A
  obtain ⟨hpc, -, run, held, entry, ⟨-, t1, t2, t3⟩, ⟨a1, a2, a3, a4, -⟩, ⟨c1, c2⟩, ⟨-, g1, g2, g3⟩, -⟩ := id A
  have lanes : a.layout.stackLanes = a.nLanes := by
    have h := entry.pre
    unfold PcsOpenPre at h
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have V : OpeningValues x v e o op sp bytes a := ⟨run, a4 ▸ held.commitment.1, ⟨a1, a2, g1⟩, lanes, a3, ⟨c1, c2⟩, ⟨g2, g3⟩, t1, t2, t3⟩
  obtain ⟨j', hj', h⟩ := (h rt rt.budget Sw tb cell off B hh k hk (S - 2944) σ' T' pool' wp' sc' a (r j).data ((callee_stacks _).2.2.trans hS) rfl held.kept.tbs.1 held.kept.tbs.2 c2 entry).along_trace hr hbase (state_at hpc)
  refine ⟨j', hj', h.imp (fun h ↦ ⟨v, e, o, op, σ', T', pool', wp', sc', own, q, stack, bufs, zb, sp, bytes, a, j, hj, hj', A, h, v1 x v e o op sp bytes a hx hρ V, v2 x v e o op sp bytes a hx hρ V⟩)
    fun ⟨_, hc, h⟩ ↦ stageStop_abort (fun s hs ↦ openingJobs_abort hc s hs _) h⟩

end

/-- **The stack that the rows ask of a worker is enough for the largest task**, that of the bus's leaves: its frames, as the kernel reads them from the placed code (`buildLeaves_entry`), are 68736 bytes, and 68472 and the library's where it calls the library. The 112 bytes more are for the red zone of its last function, which the frames do not count. Calls through a register are not followed. -/
theorem leaves_fit {B Sw : Nat} (h : B + 68848 ≤ Sw) : ∃ n, ProverAsm.Runtime.X64.Spawn.claimNeed ProverAsm.Runtime.X64.Spawn.buildLeavesClaim B = some n ∧ n ≤ Sw :=
  ProverAsm.Runtime.X64.Spawn.buildLeaves_sufficient (by omega)

/-! ## The whole run -/

/-- **C11.09, from the rows**: on each execution from the entry of `prove_execution` the function returns with the result of the specification; or with an error of the input before the build; or the process ended for want of memory (`MemoryAbort`); or, where the process has no pool yet, the execution is at an end of a
setup of the pool that it calls; or it ended for its threads. -/
theorem execution_return [Host] (h1 : BusCallInputs) (h2 : ∀ rt S0 Sw tb cell off, BytecodeShareReturn rt S0 Sw tb cell off) (h4 : ∀ rt S0 Sw tb cell off, TableReturn rt S0 Sw tb cell off) (h5 : TablesToRebuild)
    (h6 : RebuildToReduction) (h7 : ∀ rt S0 Sw tb cell off, KeccakReturn rt S0 Sw tb cell off) (h8 : ReductionToOpening) (h9 : ∀ rt S0 Sw tb cell off, PcsReturn rt S0 Sw tb cell off) (h10 : OpeningToReturn) (v1 : OpeningAccepted) (v2 : RunIsProof)
    {C : Callees (EntryTypes RunTrace Unit)} {Rel : OnceRel RunTrace Unit} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop} {szs secs sp sq sv} {Sw So cd : Nat}
    (K : RunCode cd) (hl : ListPlaced) (hm : MorePlaced) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv) (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (hw : b.rt.budget + 68848 ≤ Sw) (hh : HoleOff b.rt)
    (M : InputModel C Rel x) {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ : RtState} {e ks} {ebl kbl : List HeapBlock} {mx : MachineData} {cold : Option Nat} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} (A : AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc) (hx : ValidInput x) (hρ : x.RateOk) {r : Nat → MachineState} {i : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hi : r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩) :
    ∃ j, i ≤ j ∧ (ExecutionDone x b.rt (b.S - 1024) σ cold T pool wp tb cell off sc ebl kbl mx (r j) ∨ FrontErr (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx (r j) ∨
      MemoryAbort (r j) ∨ cold.isSome ∧ (TopoOwn r b.rt tb (r j) ∨ PoolOwn r b.rt tb off (r j)) ∨ ManyThreads r j) := by
  have H : InExecution cd x b.rt (b.S - 1024) σ cold T pool wp tb cell off sc ebl kbl mx r i := ⟨Unit, C, Rel, b, Hm, Sw, So, σ0, program, bl, m, e, ks, ⟨rfl, rfl⟩, K, hl, hm, L, ⟨_, _, _, _, _, E⟩, B, hw, hh, M, A, hr, hbase, hi⟩
  obtain ⟨j0, l0, a0 | a0 | (⟨_, hc, a0⟩ | a0) | a0⟩ := h1 C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd K hl hm L E B hw hh M σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc A r i hr hbase hi
  rotate_left
  · exact ⟨j0, l0, .inr (.inl a0)⟩
  · exact ⟨j0, l0, .inr (.inr (.inl (a0.elim (stageStop_abort fun s hs ↦ execJobs0_abort hc s hs _) fun ⟨_, _, _, _, _, _, h⟩ ↦ .inl h)))⟩
  · exact ⟨j0, l0, .inr (.inr (.inr (.inl a0)))⟩
  · exact ⟨j0, l0, .inr (.inr (.inr (.inr a0)))⟩
  obtain ⟨j1, l1, a1 | a1⟩ := bus_returns h2 H l0 a0
  swap
  · exact ⟨j1, l0.trans l1, .inr (.inr (.inl a1))⟩
  have l1 := l0.trans l1
  obtain ⟨j2, l2, a2 | a2⟩ := Deployment.C8.Target.busToTables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j1 l1 a1
  swap
  · exact ⟨j2, l1.trans l2, .inr (.inr (.inl (stage_abort a2)))⟩
  have l2 := l1.trans l2
  obtain ⟨j3, l3, a3 | a3⟩ := tables_return h4 H l2 a2
  swap
  · exact ⟨j3, l2.trans l3, .inr (.inr (.inl a3))⟩
  have l3 := l2.trans l3
  obtain ⟨j4, l4, a4 | a4⟩ := h5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j3 l3 a3
  swap
  · exact ⟨j4, l3.trans l4, .inr (.inr (.inl (stage_abort a4)))⟩
  have l4 := l3.trans l4
  obtain ⟨j5, l5, a5 | ⟨_, hc, a5⟩⟩ := h6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j4 l4 a4
  swap
  · exact ⟨j5, l4.trans l5, .inr (.inr (.inl (stageStop_abort (fun s hs ↦ keccakJobs_abort hc s hs _) a5)))⟩
  have l5 := l4.trans l5
  obtain ⟨j6, l6, a6 | a6⟩ := reduction_returns h7 H l5 a5
  swap
  · exact ⟨j6, l5.trans l6, .inr (.inr (.inl a6))⟩
  have l6 := l5.trans l6
  obtain ⟨j7, l7, a7 | a7⟩ := h8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j6 l6 a6
  swap
  · exact ⟨j7, l6.trans l7, .inr (.inr (.inl (stage_abort a7)))⟩
  have l7 := l6.trans l7
  obtain ⟨j8, l8, a8 | a8⟩ := opening_returns h9 v1 v2 hx hρ H l7 a7
  swap
  · exact ⟨j8, l7.trans l8, .inr (.inr (.inl a8))⟩
  have l8 := l7.trans l8
  obtain ⟨j9, l9, a9 | a9⟩ := h10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H j8 l8 a8
  · exact ⟨j9, l8.trans l9, .inl a9⟩
  · exact ⟨j9, l8.trans l9, .inr (.inr (.inl (stage_abort a9)))⟩

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.execution_return
