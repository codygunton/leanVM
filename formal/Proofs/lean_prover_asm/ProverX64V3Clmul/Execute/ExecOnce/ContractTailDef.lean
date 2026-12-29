module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractJt
public import ProverX64V3Clmul.Execute.ExecOnce.LiveFrom

/-!
# Part of `ContractTail` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.ContractTail`:
`mem_appendRoRegions_tls`, `segRunRoRegions_of_segJt`, `mem_appendRoRegions_vt`, `segRunRoRegions_of_append`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
@[expose] public section
theorem mem_appendRoRegions_vt [Kraken.Labels] {v : Label × RowKind} (hv : v ∈ appendVts) :
    ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8) ∈ appendRoRegions := by
  unfold appendRoRegions
  exact List.mem_append_left _
    (List.mem_map_of_mem (f := fun v : Label × RowKind ↦
      ((Kraken.label! v.1).toBitVec + BitVec.ofNat 64 vtableCall, 8)) hv)
theorem mem_appendRoRegions_tls [Kraken.Labels] : (addrOf inTaskTlsld, 16) ∈ appendRoRegions := by
  unfold appendRoRegions
  exact List.mem_append_right _ List.mem_cons_self
theorem segRunRoRegions_of_append [Kraken.Labels] {r : Region} (hr : r ∈ appendRoRegions) :
    r ∈ segRunRoRegions := by
  unfold segRunRoRegions
  exact List.mem_append_right _ (List.mem_append_left _ hr)
/-- `walk::<Segment>`'s jump tables are among `segments::run`'s read-only objects. -/
theorem segRunRoRegions_of_segJt [Kraken.Labels] {r : Region} (hr : r ∈ SegRun.segJtRegions) :
    r ∈ segRunRoRegions := by
  unfold SegRun.segJtRegions at hr
  unfold segRunRoRegions
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    · cases hr
end
end ProverX64V3Clmul.Execute.ExecOnce
