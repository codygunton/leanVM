module

public import ProverAsm.Contract.Prove.Assembly
public import ProverAsm.Contract.Bus.LayoutPlacements
public import ProverX64V3Clmul.Shim.ProveExec.RangeExit
import ProverAsm.Heavy

/-!
# The two ends of the `layout_of` fragment in a warm call

- `FrontErr.ret`: for a run without unconstrained reads, the error exit before the build (directive 112) goes on to the
  return of `prove_execution`, with the function's postcondition and the hole left alone. For a run with unconstrained
  reads, `FrontErr` is already at that return.
- `LayoutOfFragOkAt.placements`: at `118`, the placements' buffer is in a live heap block that is new since `69`, off
  the stack and off the frame, and its entries' bytes are data memory.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr range_return)
open ProverAsm.Model.End (HeapBlock)

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
  {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {σ : RtState} {mx : MachineData}

/-- **The error exit before the build ends at the return of `prove_execution`** with its postcondition, for a run
without unconstrained reads (`hu`). `hmodel`: the
layout that the code computes from the run in memory at `69` has the model's stack. -/
theorem FrontErr.ret {H : HoldSet} {k2 k3 k4 Sf : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2)
    (hp3 : Placed ProverX64V3Clmul.DropGlue.Layout.lCode k3) (hp4 : Placed ProverX64V3Clmul.DropGlue.Layout.cCode k4)
    (hdk : NativeRustcX64.DfKept) (hS : Sf + 256 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR)
    (h : ProveExecutionFreedPre PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hmodel : ∀ d, At69 mx d → e.unconstrainedReads = [] →
      (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu =
        (proveLayoutOfLoc.layoutRs d).shape.mu) (hu : e.unconstrainedReads = []) {st : MachineState}
    (hE : FrontErr H C rt S k σ x program e ks ebl kbl ρ mx st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf mx ∧ rspOf st'.data = rspOf mx + 8#64 ∧
      HoleKept mx st'.data ∧ ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ mx st'.data)
      st := by
  rcases hE with ⟨-, h1⟩ | ⟨hpc, d, hA, σ', ⟨bs, hE⟩, -⟩
  · exact .done _ h1
  · exact range_return hp hp2 hp3 hp4 hdk hS hfree C hX h hL hu hA (hmodel d hA hu) ⟨σ', bs, hE⟩ hpc

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- **The layout's placements at `118`**: the entries from `p`, 24 bytes each and data memory, in the live block
`(p, 24 * cap)`, which was not live at `69`; the block is off the stack below the frame and off the frame. -/
theorem LayoutOfFragOkAt.placements (h : LayoutOfFragOkAt rt S σ σ' m m')
    (hP : LayoutOfFragPre rt S σ proveLayoutOfLoc m) :
    ∃ (p : BitVec 64) (cap : Nat), let ps := (proveLayoutOfLoc.layoutRs m).placements
      VecAt m'.dmem (off (proveLayoutOfLoc.layout m) 72) p ps.length ∧ ps.length ≤ cap ∧
      (∀ i (hi : i < ps.length), OptPlacementAt m'.dmem (off p (24 * i)) ps[i]) ∧
      (p, 24 * cap) ∈ σ'.live ∧ (p, 24 * cap) ∉ σ.live ∧ Mapped m'.dmem p (24 * ps.length) ∧
      OffStack m S p (24 * cap) ∧ ∀ q, InRange p (24 * cap) q → ¬ InRange (rspOf m) 2888 q := by
  obtain ⟨bs, -, -, -, -, -, -, -, hf, hl, -⟩ := h
  obtain ⟨p, cap, h1, h2, h3, -, h4, h5, h6, h7, h8⟩ := hl.placements hf hP.2.2.2.1.1 (placements_pos _ _ _)
  refine ⟨p, cap, h1, h2, h3, h4, h5, h6, h7, fun q hq hx ↦ ?_⟩
  have hO := hP.2.2.1
  obtain ⟨i, hi, rfl⟩ := range_offset hx
  rcases (h8 _ hq).1 with ho | hn
  · refine hO.own (8 + i) (show 8 + i < 2888 + 8 by omega) ?_
    rw [Statement.Commit.off, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact ho
  · exact isNone_not_some hn (hO.map i hi)

end

end

#guard_axioms FrontErr.ret
#guard_axioms LayoutOfFragOkAt.placements

end ProverAsm.Contract.Prove.EntryImage
