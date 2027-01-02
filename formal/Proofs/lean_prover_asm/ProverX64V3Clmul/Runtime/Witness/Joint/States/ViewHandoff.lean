import ProverX64V3Clmul.Runtime.Witness.Joint.States.ColdExecution
import ProverAsm.Heavy

/-!
# The premises of C7.09 (`ViewHandoff`) hold together with two threads

`ViewHandoff` starts at the entry of `prove_execution` with the premises of `FromExecution`. **`viewHandoff_warm`**: all of them hold together at a state with a ready pool of two threads, whose second worker is there.
**`viewHandoff_cold`**: so they do before the pool's first use, where the detected number of threads is two. The states are those of `Execution.lean` and `ColdExecution.lean`. The first example: the row applies at
each such entry, so these are its premises.

**What it does not show**: that a run of the prover comes to these states. The input's run has no step.
-/

namespace ProverAsm.Witness.States

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Model.End.Repr (CallShape shimShape)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.ColdLib
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **The premises are the row's**: at each entry that meets them, the row says where the execution goes. -/
example [Host] (row : ViewHandoff) {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input}
    {tb cell : BitVec 64} {off : Nat} {Hm : DataMem → BitVec 64 → Prop} {Sw So cd : Nat} {σ0 : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {σ : RtState}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {mx : MachineData} {cold : Option Nat} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {r : Nat → MachineState} {i : Nat}
    (h : EntryPremises C Rel b x tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc r i) :=
  have ⟨szs, secs, sp, sq, sv, E⟩ := h.secs
  row C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h.code h.list h.more h.link E h.library h.worker h.hole h.model σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h.entry r i h.trace h.base h.start

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of C7.09 hold together**, with a ready pool of two threads, whose second worker is there. -/
theorem viewHandoff_warm : ∃ (C : Callees (EntryTypes RunTrace Unit)) (Rel : OnceRel RunTrace Unit) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop)
    (Sw So cd : Nat) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (σ : RtState) (e : Execution (EntryTypes RunTrace Unit)) (ks : Blocks) (ebl kbl : List HeapBlock)
    (mx : MachineData) (pool wp : BitVec 64) (sc : Scratches) (r : Nat → MachineState),
    EntryPremises C Rel b x tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx none 2 pool wp sc r 0 ∧ PoolReady σ 2 pool wp cell sc mx.dmem ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨C, Rel, b, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, pool, wp, sc, r, -, h⟩ := fromExecution_two Unit
  exact ⟨C, Rel, b, _, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, pool, wp, sc, r, h⟩

/-- **All premises of C7.09 hold together before the pool's first use**, where the detected number of threads is two. -/
theorem viewHandoff_cold : ∃ (C : Callees (EntryTypes RunTrace Unit)) (Rel : OnceRel RunTrace Unit) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop)
    (Sw So cd : Nat) (σ0 : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (σ : RtState) (e : Execution (EntryTypes RunTrace Unit)) (ks : Blocks) (ebl kbl : List HeapBlock)
    (mx : MachineData) (sc : Scratches) (r : Nat → MachineState),
    EntryPremises C Rel b x tb cell off Hm Sw So cd σ0 program bl m σ e ks ebl kbl mx (some 2) 1 0 0 sc r 0 := by
  obtain ⟨C, Rel, b, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, sc, r, -, h, -⟩ := fromExecution_cold Unit
  exact ⟨C, Rel, b, _, tb, cell, off, Hm, Sw, So, cd, σ0, program, bl, m, σ, e, ks, ebl, kbl, mx, sc, r, h⟩

#guard_axioms viewHandoff_warm
#guard_axioms viewHandoff_cold

end ProverAsm.Witness.States
