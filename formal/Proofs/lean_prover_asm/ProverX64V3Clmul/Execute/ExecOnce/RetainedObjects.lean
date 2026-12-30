module

public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverAsm.Heavy

/-!
# The memory that Prove's call keeps has no byte of the executor's read-only objects (x86-64)

- `RetainedAt.off_heap`: a byte that the run from `cpu::prove`'s entry may neither write nor give to the heap is not in the memory that the process keeps at 2656 or at 2658, nor in the heap there;
- **`RetainedAt.objects_off`**: so for the objects of `execOnly`. The first part is the premise `hMx` of `prove_published` for this memory, at a later call; the second is what the pieces
  from 2658 to Prove's return need to say the same of the memory there.

The premises are clauses of `PublishedEnd.build`: `loaded`, and in the cut `ReadyFrom`, with `heap`, and `RetainedAt`.

**Open**: the pieces from 2658 to Prove's return.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage

public section

section
variable [Kraken.Labels] {Z X M : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb pool wp : BitVec 64} {off T : Nat} {sc : Scratches}

/-- **The memory that is kept has no byte of `X`, nor has the heap there**, if `X` is off all that the run from `m`, the runtime at `σ`, may write or give to the heap. `hM`, `hs`: at the build's
start `m1` the ready state's memory `M` and the heap come from there. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.RetainedAt.off_heap (h : RetainedAt σ1 M m1 σ' tb off T pool wp sc m') (hX : ∀ q, X q → ¬ HeapByte Z σ m q)
    (hM : ∀ q, M q → HeapByte Z σ m q) (hs : ∀ q, SrcByte σ1 m1 q → HeapByte Z σ m q) :
    (∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem q → ¬ X q) ∧ ∀ q, SrcByte σ' m' q → ¬ X q :=
  ⟨fun q hq hx ↦ hX q hx ((h.src q hq).elim (hM q) (hs q)), fun q hq hx ↦ hX q hx (hs q (h.back q hq))⟩

end

/-- **The executor's read-only objects** are no bytes that the run may write or give to the heap. -/
theorem ExecLoaded.objects_off [Host] {Z : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ m tb off) :
    ∀ q, InRegions execOnly.readOnly q → ¬ HeapByte Z σ m q := fun q ⟨r, hr, hx⟩ ↦ h.off q ⟨r, by
  simp only [execImage, Image.fixed, Image.readOnly, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr ⊢
  tauto, hx⟩

/-- **The memory that is kept has no byte of the executor's read-only objects**, nor has the heap there. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.RetainedAt.objects_off [Host] {Z M : BitVec 64 → Prop} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {tb pool wp : BitVec 64} {off T : Nat}
    {sc : Scratches} (h : RetainedAt σ1 M m1 σ' tb off T pool wp sc m') (hr : ReadyFrom Z σ m σ1 tb off M m1) (hl : ExecLoaded Z σ m tb off) :
    (∀ q, WarmMem σ' T pool wp sc (tb + addrOf workerIdDtpoffLabel) m'.dmem q → ¬ InRegions execOnly.readOnly q) ∧ ∀ q, SrcByte σ' m' q → ¬ InRegions execOnly.readOnly q :=
  h.off_heap hl.objects_off hr.src hr.heap

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.EntryImage.RetainedAt.off_heap
#guard_axioms ProverAsm.Contract.Prove.EntryImage.RetainedAt.objects_off
