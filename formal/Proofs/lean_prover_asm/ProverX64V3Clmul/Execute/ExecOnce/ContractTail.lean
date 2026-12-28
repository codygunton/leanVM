module

public import Bridge.ProverAsm.Statement.Tables
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0.Names
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunShim
public import Elf.X64.Sym.Walk
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Segments.LoopsCounts
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Execute.FormatContract
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Execute.SegRun.Contract
public import ProverX64V3Clmul.Execute.SegRun.ErrIs
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegRun.Worker.PoolsAt
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Op
public import ProverX64V3Clmul.Execute.ExecOnce.LiveFrom
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Hints.Contract

/-!
# `segments::run`'s contract (x86-64), as `execute_once` calls it

`cpu::segments::run(plan, m, run, steps)` (`segments.rs:192`) runs the serial run from `run`'s
registers to the end, dispatching each marked loop that qualifies as parallel segments
(`segments::dispatch`). `execute_once` (`execute.rs:860`) calls it in place of `walk::<Mem>` with
`Stop::Never` when it runs with segments, without a profile and without print hints. Its arguments
are `walk::<Mem>`'s but the stop: RDI the result (`Result<bool, ExecError>`, `walkResBytes`: `-1`
then the `bool` for `Ok`), RSI the plan, RDX the `Mem`, RCX the `Run`, R8 the Keccak steps'
`Vec<Lanes>`.

Its model is the segment executor's `Loops` (`ProverAsm.Model.Segments.Model`) over `walk::<Mem>`'s
interpreter (`execDriver`) and the segments' machine (`segMachine`), on `threads` threads
(`parallel::num_threads()`): `ok (some y)` ran to the end in `y` (`Ok(true)`), `ok none` a segment's
check failed (`Ok(false)`, the caller reruns serially), `error e` the serial run's error from a part
it ran serially. The Keccak steps are the model's (`WalkState`'s third part); on `Ok(true)` the rows
the run leaves are `rows`, those of the run with segments after `finish` (`LoopsRows`: each serial
piece's, each merged dispatch's segments' made serial, with their counts), whose emits the objects
append and which `loopsRows_eq` shows are the serial run's. On `Ok(false)` the caller drops them and
reruns serially.

The precondition is `walk::<Mem>`'s (`WalkMemPre`) without the stop, with `segRunFrame` bytes of
stack for the function and its callees, `NoPrint` (no print hint: `execute_once` takes this path
only then), and the pool ready for a dispatch with `threads` threads, the caller not a pool task
(`DispatchEnv.Ok`, which `cpu::prove`'s environment `ProveEnv` instantiates), and every stream a pc
marks long enough for a loop (`may_be_loop`: the code's unchecked `n - 1 - FIRST` and `n - 3`; the
caller has it from `planNew`'s `mark`). The postcondition is `walk::<Mem>`'s (`WalkMemPost`) with
`Loops` in place of the model's `walk`, the pool's memory among the writes, the environment kept
and the hole left alone (`HoleKept`); on an error, `ErrIs` pins the error's `pc` and fault.

The precondition states each read-only object the function reads itself (the rodata closure's
direct reads, `rodata-contracts.json`): its constant pools (`runRoData`), and the segment worker's
job vtable, hashbrown's empty `RawTable`, the constants `Prediction::args`, `Prediction::own` and
the worker read, and the jump tables of the worker's `walk::<Segment>` (`SegRunRoAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan ExecError PlanWF WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes ErrAt ErrIs)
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
/-- A byte of such regions. -/
theorem RoPlaced.byte [Host] {E : DispatchEnv} {S : Nat} {σ : RtState} {bl : List Region}
    {tb : Option GPowHdr} {m : MachineData} {rs : List Region} (h : RoPlaced E S σ bl tb m rs)
    {q : BitVec 64} (hq : InRegions rs q) :
    (m.dmem.get? q).isSome ∧ ¬ scratchRet m (S + segRunFrame) q ∧ ¬ σ.own q ∧ ¬ WalkW m bl q ∧
      ¬ TableMem tb q ∧ ¬ E.writes m q ∧ ¬ E.reads m q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hm, -, -, hx⟩ := h r hr
  have hi : (q - r.1).toNat < r.2 := hin
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]
  exact ⟨hm _ hi, hx _ hi⟩
/-- **`segments::run`'s postcondition**: as `walk::<Mem>`'s (`WalkMemRet`), the pool's writes
besides, the pool's environment kept, the hole left alone (`HoleKept`), and only the runtime's bytes and the
objects' old blocks may be gone from memory (`RtPostRel`); the returned blocks pairwise
apart (producer: `SegRun.Top.Ret.disjoint`); the model `Loops` from `x`
ends in `r`: `Ok(true)` with the objects holding `y`, the rows of the run with segments
(`LoopsRows`) and as many bytecode counts as the program has ops, `Ok(false)` with the objects
holding some state for the caller's drop, an error `e` with `ErrIs` (`SegRun.ErrIs`, beside `ErrAt`).
It does not state the absence of a leak (contract-gaps row 8): a live block that is neither old nor returned may be there,
its bytes the runtime's, unmapped or the old blocks' at the entry (`LiveFrom`, as `SharedStep.keeps` and `live`). -/
def SegRunPost [Kraken.Labels] (K : MemWalkKit) (E : DispatchEnv) (rt : Runtime) (S : Nat)
    (σ : RtState) (plan : Plan) (prog : LeanIsaProgram) (threads : Nat) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (bl : List Region) (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (bl' eb tn : List Region) (tb' : Option GPowHdr),
    RtPostRel rt (S + segRunFrame) σ σ' (fun p ↦ WalkW m bl p ∨ TableMem tb' p ∨ E.writes m p) (InRegions bl)
      m m' ∧
    m'.df = false ∧ HoleKept m m' ∧ E.Ok σ' m' threads ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p) ∧
    LiveFrom σ σ' m bl (bl' ++ eb ++ tn) ∧ Disjoint (bl' ++ eb ++ tn) ∧
    (∀ b ∈ bl' ++ eb ++ tn, b ∈ bl ∨ Handed (S + segRunFrame) σ σ' (InRegions bl) m m' b.1 b.2) ∧
    (∀ tb, DlogTableAt σ m.dmem tb → DlogTableAt σ' m'.dmem tb' ∧ TableStep tb tb' ∧
      tn = tableNew tb tb' ∧ ∀ hb, tb' = some hb →
        ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    ∃ r, ProverAsm.Model.Segments.Loops (ProverAsm.Model.Segments.execDriver plan)
        (ProverAsm.Model.Segments.segMachine plan) threads x r ∧
      match r with
      | .ok (some y) => eb = [] ∧
          (∃ rows, ProverAsm.Model.Segments.LoopsRows plan prog threads x y rows ∧
            ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y (es ++ rows.map (·.emit)) bl') ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 1 ∧
          WordAt m'.dmem (reg m .rcx + 40#64) 8 plan.prog.size
      | .ok none => eb = [] ∧ (∃ y es', ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) y
          (es ++ es') bl') ∧
          WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rdi + 8#64) 1 0
      | .error e => ErrAt m'.dmem (reg m .rdi) eb ∧ ErrIs m'.dmem (reg m .rdi) e ∧
          RunTaken m'.dmem (reg m .rcx) ∧
          ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
            MemFullAt m'.dmem (reg m .rdx) hm y ∧ VecHdrAt m'.dmem (reg m .r8) hk n ∧
            bl' = hm.blocks y ++ hk.block lanesBytes
end
end ProverX64V3Clmul.Execute.ExecOnce
