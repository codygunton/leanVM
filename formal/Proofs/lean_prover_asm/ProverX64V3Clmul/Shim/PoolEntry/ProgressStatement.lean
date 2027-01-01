module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverX64V3Clmul.Shim.P04.MemoryStatement
public import ProverX64V3Clmul.Trace.Append.Body.Whole
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
public import ProverX64V3Clmul.Pool.SegRun.Dispatch
public import ProverX64V3Clmul.Pool.FinishCall.Finish

/-!
# How the callers of a dispatch go on, the statement

- `P05Dispatch`: the segments' dispatch of `segments::run`, on a process's first call (`P05ColdProgress`), with a pool
and with one thread (`P05SegmentFinishProgress`), and the way of `finish` to `RowSet::append`.
- `P05AppendReturn`: the return of `RowSet::append`.

Where a part is the statement of a checked theorem, it is given as `type_of%` that theorem, with its premises.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- The first dispatch of `segments::run` in a process with no pool: from directive 2006 to the lock at 2028 with the
new pool, or a stop of the setup (`cold_setup`), and from the lock on (`seg_cold`). At the lock no worker has done
anything. -/
def P05ColdProgress [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx, c.rt = rt →
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.cold_setup ‹Host› (c := c) (tb := tb) (off := off) (Si := S))) ∧
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.seg_cold ‹Host› (c := c) (tb := tb) (off := off) (Si := S)))

open ProverX64V3Clmul.Pool.FinishCall in
/-- With one thread, `segments::run` calls the segments' worker itself. From directive 2019: the call's edge, the
worker's arguments and what the frame's memory keeps. This says nothing of the worker's own run. -/
def P05InlineSegmentEntry [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (F : SiteG) k n st, F.tbs 0 = tb → F.cell = cell → F.off = off →
    NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k →
    F.PassCtx rt → F.T < 2 → WordAt F.d (F.R + 72#64) 8 n →
    st.pc = Host.addrOf (k + 2019) → rspOf st.data = F.R → st.data.df = false →
    Kept F.d st.data.dmem → SameOutside F.d st.data.dmem (InRange F.it 1) →
    Eventually (step1 Host.exe) (fun callee =>
      CallEdge k 2023 ProverX64V3Clmul.Pool.SegRun.segTrampoline st callee ∧
      reg callee.data .rdi = F.R + 448#64 ∧ reg callee.data .rsi = 0 ∧
      reg callee.data .rdx = BitVec.ofNat 64 n ∧ reg callee.data .rbx = reg st.data .rbx ∧
      Kept F.d callee.data.dmem ∧
      SameOutside F.d callee.data.dmem (fun q => InRange F.it 1 q ∨ InRange (F.R - 8#64) 8 q)) st

open ProverX64V3Clmul.Pool.FinishCall in
/-- After that call: from the return at directive 2023 the caller clears its `IN_TASK` byte and is at 2131, the worker's
outputs unchanged. `F` is the caller's frame at the memory that the worker left. -/
def P05InlineSegmentExit [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (F : SiteG) k st, F.tbs 0 = tb → F.cell = cell → F.off = off →
    NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k →
    F.PassCtx rt → F.T < 2 → st.pc = Host.addrOf (k + 2023) →
    rspOf st.data = F.R → st.data.df = false → st.data.dmem = F.d →
    WordAt st.data.dmem (F.R + 64#64) 8 F.it.toNat →
    WordAt st.data.dmem F.it 1 1 →
    Eventually (step1 Host.exe) (fun last =>
      last.pc = Host.addrOf (k + 2131) ∧ rspOf last.data = F.R ∧ last.data.df = false ∧
      reg last.data .rbx = reg st.data .rbx ∧ WordAt last.data.dmem F.it 1 0 ∧
      Kept st.data.dmem last.data.dmem ∧ SameOutside st.data.dmem last.data.dmem (InRange F.it 1)) st

open ProverX64V3Clmul.Pool.FinishCall in
/-- The segments' dispatch with a pool, the call and the return with one thread, and `finish` to its call of
`RowSet::append`. The inputs of the jobs are premises in the types of the two theorems. -/
def P05SegmentFinishProgress [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ F : SiteG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@ProverX64V3Clmul.Pool.SegRun.seg_dispatch ‹Host› (F := F) (rt := rt))) ∧
  P05InlineSegmentEntry rt tb cell off ∧ P05InlineSegmentExit rt tb cell off ∧
  (∀ F : FinG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@ProverX64V3Clmul.Pool.FinishCall.finish_to_append ‹Host› (rt := rt) (F := F)))

open ProverX64V3Clmul.Trace.Append in
/-- The return of `RowSet::append` for its six tables, or a stop (`append_whole`). The budgets of the runtime, of the
workers and of `append` are three numbers. -/
def P05AppendReturn [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → RuntimeContracts rt S Sw tb cell off →
  ∀ Sappend Sd (C : CallG), C.tbk = tb → C.cell = cell → C.off = off →
    S ≤ Sd → Sd ≤ Sw → Sd + drainFrame ≤ Sappend →
    type_of% (@Body.append_whole ‹Host› (rt := rt) (S := Sappend) (Sw := Sw) (Sd := Sd) (C := C))

/-- The dispatches of the callers: a process's first, one with a pool, and one with one thread. -/
def P05Dispatch [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies →
  P05ColdProgress rt S tb off ∧ P05SegmentFinishProgress rt tb cell off

end

end Wave0.Runtime
