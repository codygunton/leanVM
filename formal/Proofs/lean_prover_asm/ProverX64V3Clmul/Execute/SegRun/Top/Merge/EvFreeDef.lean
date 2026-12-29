module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCellDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaBucket
public import ProverX64V3Clmul.Execute.WalkMem.CallHole

/-!
# Part of `EvFree` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvFree`:
`argsFoot_ro`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Event)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce (segRunRoRegions)
open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel)

public section

section
variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab eb : List Region} {σ σ' : RtState} {tb : Option GPowHdr}
  {l : List Event} {m mo : Mem GPow} {st st' : MachineState}

/-- What `Prediction::args`' environment reads is read-only. -/
theorem argsFoot_ro {q : BitVec 64} (h : ArgsFoot q) : RoByte c q := by
  have im : ∀ {r : Region}, r ∈ segRunRoRegions → InRange r.1 r.2 q → RoByte c q := fun hr hin ↦
    .inl ⟨_, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩
  rcases h with h | ⟨a, ha, h⟩
  · exact im (r := (addrOf emptyTableLabel, 32)) (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
  · rw [argsConsts_len a ha] at h
    exact im (r := (addrOf a.1, 16))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))) h

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
