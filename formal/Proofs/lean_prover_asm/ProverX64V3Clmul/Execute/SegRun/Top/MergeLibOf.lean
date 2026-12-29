module

public import ProverX64V3Clmul.DropGlue.ExecResult.Spec
public import ProverX64V3Clmul.DropGlue.RunVec2
public import ProverX64V3Clmul.Execute.Links.Rehash
public import ProverX64V3Clmul.Execute.SegRun.Args.Seeds.Reserve
public import ProverX64V3Clmul.Execute.SegRun.Args.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrame
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunCalls
import ProverAsm.Heavy

/-!
# The functions that the merge calls, from the contracts that `segments::run` takes and the placed code (x86-64)

`MergeLib.of_calls`: `MergeLib` at the merge's stack (`S0 + 176 + argsFrame` bytes or more). The functions on the
`Mem` stay premises here: `WalkMem/MemOfCalls.lean` and `WalkMem/CallHoleOf.lean` give them, from `LibSpecs` and
`MemFnsPlaced`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Execute.SegRun.Args (argsFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemGrowHoleSpec MemLinkHoleSpec MemConflictHoleSpec MemSpreadHoleSpec)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (MergePlaced)

public section

variable [Host] {rt : Runtime} {S0 S Si Sd off : Nat} {tb : BitVec 64}

/-- **The functions that the merge calls.** -/
theorem MergeLib.of_calls (hR : SegRunCalls rt S0 Si Sd tb off) (hS : S0 + 176 + argsFrame ≤ S)
    (hp : MergePlaced) (hgrow : MemGrowHoleSpec rt S) (hlink : MemLinkHoleSpec rt S)
    (hconf : MemConflictHoleSpec rt S) (hspread : MemSpreadHoleSpec rt S) :
    MergeLib rt S := by
  obtain ⟨_, har⟩ := hp.args
  obtain ⟨_, hsr⟩ := hp.seedsRehash
  obtain ⟨_, hfc⟩ := hp.mem.fallibleCapacity
  obtain ⟨_, hlr⟩ := hp.mem.linksRehash
  obtain ⟨_, hrs⟩ := hp.mem.u32Reserve
  obtain ⟨_, hfg⟩ := hp.mem.finishGrow
  obtain ⟨_, hod⟩ := hp.outDrop
  obtain ⟨_, hsd⟩ := hp.segDrop
  obtain ⟨_, hrd⟩ := hp.rowSetDrop
  obtain ⟨_, hed⟩ := hp.errDrop
  have hc := hR.lib
  have hdk := hR.df
  have hf : argsFrame = 224 := rfl
  have hre : Args.SeedsReserveSpec rt (S - argsFrame) :=
    Args.Seeds.seedsReserve_spec (rt := rt.withBudget S0) hsr hfc hR.alloc (show S0 + 176 ≤ S - argsFrame by omega)
  exact
    { alloc := hR.rustAlloc.up (by omega)
      free := hc.free.up (by omega)
      bcmp := hR.compare.up (by omega)
      memcpy := hc.memcpy.up (by omega)
      df := hdk
      args := Args.args_spec har hre
      grow := hgrow
      link := hlink
      conflict := hconf
      spread := hspread
      outDrop := DropGlue.RunVec2.runVec2DropH_placed hod hrd hsd hdk hc.free (by omega)
      errDrop := DropGlue.ExecResult.execResultDropH_spec hed hdk hc.free (by omega)
      rehash := Links.linksRehash_of_run (rt := rt.withBudget S0) hlr hfc hc.seqOk (show S0 + 184 ≤ S by omega)
      reserve := ProverX64V3Clmul.Runtime.reserve_core_alloc hrs hfg hc.malloc hc.realloc (S := S) (size := 4)
        (align := 4) (by omega) (by decide) (by decide) (by decide) (by decide) }

end

#guard_axioms MergeLib.of_calls

end ProverX64V3Clmul.Execute.SegRun.Top
