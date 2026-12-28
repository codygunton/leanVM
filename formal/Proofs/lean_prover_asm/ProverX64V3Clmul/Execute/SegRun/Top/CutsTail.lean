module

public import Elf.X64.Sym.Basic
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Runtime.Sites.Common
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.ContractTail
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run` by its cuts (x86-64): the interfaces between the lane's parts

`segments::run` (`Execute.SegmentsRun.code`, `segments.rs:192`) is proved part by part. Each part
proves, from the machine at one of the cuts below, that it inevitably reaches one of its exit cuts
or a stop entry (`AtStop`: an allocation failure). The cuts are what the parts share. They are
stated on the machine (pc, RSP, memory), not as a part's symbolic template: each part builds its
own templates and ghosts from them. Directives are the ingested code's (`.LBB485_567` is `3625`).

| cut | directive | from | to |
|---|---|---|---|
| `Head` | 44 (`.LBB485_1`, the `'loops` head) | entry, `Again` | `Ready`, `Again`, `Ret` (a) |
| `Again` | 1589, 4753 (`continue 'loops`) | (a), `Tail` | `Head` (a) |
| `Ready` | 1873 (`.LBB485_256`) | (a) | `Launch` (b) |
| (`Checks k`, internal to (a)) | 1123 (`.LBB485_134`) | (a1), (a2) | (a2) |
| `Launch` | 2006 | (b) | `Ran` (c) |
| `Ran` | 2131 | (c) | `MergeHead 0`, `Fail` (d) |
| `MergeHead c` | 2241 (`.LBB485_319`) | (d), (e) | `MergeHead (c+1)`, `AtCut`, `MergeFail` (e) |
| `MergeFail` | 4345 (`.LBB485_694`) | (e) | `Fail` (`Merge.FailDrop`) |
| `Fail` | 4355 (`.LBB485_696`) | (d), (e) | `Tail` (tails) |
| `AtCut` | 3625 (`.LBB485_567`, `SegRun.AtCut`) | (e) | `Tail` (finish) |
| `Tail` | 4693 (`.LBB485_756`) | finish, `Fail` | `Again`, `Ret` (tails) |
| `Ret` | 4843 (`.LBB485_786`, the epilogue) | (a), tails | the return (assembly) |

Every cut of a call of `segments::run` from the machine `m0` (`Ctx`) holds:

- `RSP = R`, `R = rspOf m0 - 2440`: the six pushed registers at `R + 2392 ...`, the return address
  at `R + 2440` (`Saved`);
- `Sofar`: memory and the runtime went from `m0` and `σ0` as the postcondition allows so far (its
  frame part: the writes, the runtime's memory, the live blocks swapped for `lv`, `TABLE`, the
  hole);
- the model's state, and the continuation from it to the run's `Loops` from `x0`.

The model is `Loops (execDriver plan) (segMachine plan) threads` (`ProverAsm.Model.Segments`) over
`WalkState GPow`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops Walk Prediction Arg SegOut RunSegs mergeAll prep bounds segmentCount reach execDriver segMachine LoopsRows SegsCountRows)
open ProverAsm.Model.Trace (CountRow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun (OutRowsRan)
open ProverX64V3Clmul.Execute.SegRun (SegRan SegRanFix slot OutAt OutHdrs mergedSeg mergeMems MemAt PredAt ArgsAt RunAt outBytes ErrAt ErrIs WalkKit outsBlocks)
open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)
open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel emptyGroupLabel seedsPoolLabel)
open ProverAsm.Statement.RawVec
@[expose] public section
namespace Ctx
variable [Kraken.Labels] (c : Ctx)
end Ctx
end
public section
/-- **`SegRunPost`'s `Disjoint` at the return** (`Ret`): the objects' blocks, the error's and those
of the `TABLE` built since the entry are pairwise apart. `ht` is `SegRunPre.table`'s first half. -/
theorem Ret.disjoint [Host] {c : Ctx} {σ : RtState} {bl eb : List Region} {tb : Option GPowHdr}
    {st : MachineState} (h : Ret c σ bl eb tb st) (ht : DlogTableAt c.σ0 c.m0.dmem c.tb0) :
    ProverAsm.Statement.TranscriptTier.Disjoint (bl ++ eb ++ tableNew c.tb0 tb) := by
  have hT := (h.base.sofar.table _ ht).1
  have hf := h.base.sofar.fresh
  have hnew : ProverAsm.Statement.TranscriptTier.Disjoint (tableNew c.tb0 tb) := by
    rcases h0 : c.tb0 with _ | y <;> rcases tb with _ | x
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
    · have hd := hT.2.2.2.2.2.2.2.2.1
      exact ⟨fun r hr ↦ hd.1 r (List.mem_cons_of_mem _ hr), (List.pairwise_cons.mp hd.2).2⟩
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
    · exact ⟨fun _ hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
  refine ⟨fun r hr ↦ (List.mem_append.1 hr).elim (h.apart.1 r) (hnew.1 r),
    List.pairwise_append.2 ⟨h.apart.2, hnew.2, fun a ha b hb ↦ ?_⟩⟩
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hb
  exact ((hf a ha).2.2.1 a (List.mem_singleton_self _)).2 x hx b hbx
end
end ProverX64V3Clmul.Execute.SegRun.Top
namespace ProverX64V3Clmul.Execute.SegRun.Top
open ProverAsm.Model.Segments (LoopsRows SegsCountRows RunSegs segMachine bounds segmentCount Prediction Arg SegOut)
open ProverAsm.Model.Trace (CountRow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
public section
variable [Kraken.Labels] {c : Ctx}
end
end ProverX64V3Clmul.Execute.SegRun.Top
