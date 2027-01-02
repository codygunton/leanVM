import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverX64V3Clmul.Runtime.Witness.Joint.ExecutionEntry
import ProverX64V3Clmul.Runtime.Witness.Joint.States.InputRun
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverAsm.Witness.UnmappedEntry
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# `prove_execution` from its entry: the rows' premises hold together with two threads (x86-64)

**`fromExecution_two`**: all premises of a row from the entry of `prove_execution` (`FromExecution`) hold together: C8.01 (`BusCallInputs`), C9.11:toKeccak (`ToKeccak`), C9.12:proveEntry (`ToKeccakProve`) and C9.17:pcsEntry
(`ToPcsOpen`), which have the same premises. **`inExecution_two`**: `InExecution`, the first premise of each stretch of the join, with a valid input and rate: all premises of C11.09 (`execution_return`) on the run.

The state is that of `ExecutionEntry.lean`: after an earlier call, the pool is set up with two threads, whose second worker is there, and it is between two dispatches. The library is `holeLib` (`BusCalls.lean`), whose states own the
hole. The execution is some one from this state (`trace_exists`).
The host is the model `ColdLib.host2`, where this one library is code for two threads; nothing here uses where that code stands.

**What it does not show**: that a run of the prover comes to this state, or where the execution goes. The input is a program of one instruction whose run has no step.
-/

namespace ProverAsm.Witness.States

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode runCode)
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Model.End.Repr (CallShape shimShape)
open ProverAsm.Witness.ExecutionEntry
open ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Witness.EntryLoaded (wInput)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.EntryProve (tbP)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **All premises of a row from the entry of `prove_execution`**, `FromExecution`'s in its order, with a valid input at a rate that is allowed. -/
structure EntryPremises [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (tb cell : BitVec 64) (off : Nat)
    (Hm : DataMem → BitVec 64 → Prop) (Sw So cd : Nat) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (σ : RtState) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (mx : MachineData) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (r : Nat → MachineState) (i : Nat) : Prop where
  code : RunCode cd
  list : ListPlaced
  more : MorePlaced
  link : ProveLink
  secs : ∃ szs secs sp sq sv, LayoutSecs szs secs sp sq sv
  library : ProveLibraryDf b.rt b.S Sw So tb cell off
  worker : b.rt.budget + 68848 ≤ Sw
  hole : HoleOff b.rt
  model : InputModel C Rel x
  entry : AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc
  trace : ProverX64V3Clmul.DispKit.Trace r
  base : (r 0).data.fsBase = Host.tp
  start : r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩
  valid : ProverAsm.Statement.ValidInput x
  rate : x.RateOk

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The GOT's slots and the thread-locals' offsets of the host. -/
noncomputable abbrev slotsH : Kraken.Label → Nat := Place.All.slotOf
noncomputable abbrev cellsH : Kraken.Label → Nat := PlaceCells.startOf Place.All.cellsAt

/-- `SCRATCH`'s place in a thread's block. -/
noncomputable abbrev offH : Nat := cellsH scratchDtpoffLabel

/-- **The premises at the state `mX d`**, for each answer `σ`, `d` of the library to the request of the last block (`OneMore`), on an execution from it. -/
theorem entry_at [Two.End] (Block : Type) {σ : RtState} {d : DataMem} (H : OneMore shimWords slotsH cellsH σ d) :
    ∃ (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (cd : Nat) (r : Nat → MachineState),
      EntryPremises C Rel ((bX shimWords slotsH cellsH libBudget).addOwn InHole) wInput tbP (tbP + addrOf workerIdDtpoffLabel) offH (callMem tbP (LaterCall.memL slotsH cellsH) none) workerStack 0 cd (σQ.addOwn InHole) wProgram shimBlocks
        (mQ shimWords slotsH cellsH) (σ.addOwn InHole) (run0 Block) lanes0 [(BitVec.ofNat 64 0x101008D0, 4)] [] (mX d) none 2 Two.pE Two.wE (WarmProve.scW cellsH) r 0 := by
  obtain ⟨k, cd, Sw, P, -⟩ := call_premises shaped_shim
  obtain ⟨C₀, hC, ho⟩ := callees_one (Block := Block) (run0 Block) lanes0
  have A := entry_of_more (B := libBudget) H hC shaped_shim hostFacts2 ColdFill.threads2 (fun l hl ↦ windows2 l hl) list2 (callMem_eq hostFacts2)
  have hole : ∀ {d : DataMem}, HoleUnmapped d → NoneOf InHole d := fun h q hq ↦ Option.isNone_iff_eq_none.mp (h q hq)
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ False.elim h) ⟨mX d, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩
  have L := library_hole offH
  exact ⟨C₀, _, cd, t, {
    code := runCode P.list P.more P.execution
    list := P.list
    more := P.more
    link := { P.link with claim := EntryProve.claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2, high := fun _ ↦ EntryProve.fixed_high hostFacts2 }
    secs := P.secs
    library := ⟨L.1, L.2, (by decide : 1312 + 128448 ≤ FirstCall.stackX), (by decide : 2 * 1312 + 9936 ≤ FirstCall.stackX), (by decide : 0 + 1696 ≤ FirstCall.stackX), (by decide : 1312 + 51888 ≤ 1312 + 68848)⟩
    worker := Nat.le_refl _
    hole := holeOff_lib
    model := input0 hC ho
    entry := A.addOwn (hole A.prove.shared.hole) (hole A.pool.hole)
    trace := ht
    base := by rw [h0]; rfl
    start := h0
    valid := CallInput.valid_input
    rate := CallInput.rate_ok }⟩

/-- **All premises of a row from the entry of `prove_execution` hold together**, for C8.01, C9.11:toKeccak, C9.12:proveEntry and C9.17:pcsEntry, with a ready pool of two threads, whose second worker is there. -/
theorem fromExecution_two (Block : Type) :
    ∃ (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (Sw So cd : Nat) (σ0 : RtState)
      (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (σ : RtState) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (mx : MachineData) (pool wp : BitVec 64)
      (sc : Scratches) (r : Nat → MachineState), b.rt = holeLib ∧ EntryPremises C Rel b wInput tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx none 2 pool wp sc r 0 ∧ PoolReady σ 2 pool wp cell sc mx.dmem ∧
        σ.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, H⟩ := one_more (ws := shimWords) (G := slotsH) (C := cellsH) hostFacts2
  obtain ⟨C, Rel, cd, r, h⟩ := entry_at Block H
  exact ⟨C, Rel, _, _, _, _, _, _, _, cd, _, _, _, _, _, _, _, _, _, _, _, _, _, r, rfl, h, h.entry.pool.poolReady, (show PoolReady _ 2 _ _ _ _ _ from h.entry.pool.poolReady).2.2.2.1 (Nat.le_refl 2) |>.2.1 1 (by decide) (by decide)⟩

/-- **`InExecution` at such an entry**, which `execution_return` (C11.09) makes of its premises and each stretch of the join starts with. -/
theorem EntryPremises.inExecution [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat}
    {Hm : DataMem → BitVec 64 → Prop} {Sw So cd : Nat} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ : RtState} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}
    {ebl kbl : List HeapBlock} {mx : MachineData} {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {r : Nat → MachineState} {i : Nat}
    (h : EntryPremises C Rel b x tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc r i) : InExecution cd x b.rt (b.S - 1024) σ cold T pool wp tb cell off sc ebl kbl mx r i :=
  ⟨Block, C, Rel, b, Hm, Sw, So, σ0, program, bl, m, e, ks, ⟨rfl, rfl⟩, h.code, h.list, h.more, h.link, h.secs, h.library, h.worker, h.hole, h.model, h.entry, h.trace, h.base, h.start⟩

/-- **The premises of C11.09 hold together** (`execution_return`, but for the rows, which it takes as premises too): the run is at the entry of `prove_execution`, with a valid input at a rate that is allowed. -/
theorem inExecution_two : ∃ (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
    (r : Nat → MachineState), InExecution cd x rt S σ none 2 pool wp tb cell off sc ebl kbl mx r 0 ∧ ProverAsm.Statement.ValidInput x ∧ x.RateOk := by
  obtain ⟨C, Rel, b, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, pool, wp, sc, r, -, h, -⟩ := fromExecution_two Unit
  exact ⟨cd, _, _, _, σ, pool, wp, tb, cell, off, sc, ebl, kbl, mx, r, h.inExecution, h.valid, h.rate⟩

#guard_axioms fromExecution_two
#guard_axioms inExecution_two

/-- The structure is `FromExecution`'s list: each row of this form applies at these premises. -/
example [Host] {jobs : List ProverAsm.Runtime.LibSite → Prop} {Cut} (row : FromExecution jobs Cut) {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block}
    {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop} {Sw So cd : Nat} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {m : MachineData} {σ : RtState} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {mx : MachineData} {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {r : Nat → MachineState} {i : Nat}
    (h : EntryPremises C Rel b x tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc r i) :=
  have ⟨szs, secs, sp, sq, sv, E⟩ := h.secs
  row C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h.code h.list h.more h.link E h.library h.worker h.hole h.model σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h.entry r i h.trace h.base h.start

end ProverAsm.Witness.States
