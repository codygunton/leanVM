module

public import ProverX64V3Clmul.Execute.WalkMem.Spec
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Ok
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Conflict
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.LogMiss
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Heap
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s handlers, assembled (x86-64)

- `OpenHandlers`: the handlers not proved yet, each typed by its `HintOk`/`OpOk` instance: the
  hints `FrameAddress` to `Log2Ceil` (tags `0`–`8`), `DigitDecomposeExp` (`11`), `WindowsExp`
  (`12`), `Inverse` (`14`), `Print` (`15`); the ops `XOR` (`0`), `MUL` (`1`), `JUMP` (`4`),
  `KECCAK` (`5`).
- `handlersOk`: every handler's obligation, from the open ones and the proved instances
  (`BitDecompose` `9`, `BitDecomposeExp` `10`, `FieldLimbs` `13`; `SET` `2`, `DEREF` `3`).
- `WalkMemCallees`: the contracts of every callee the walk and its proved handlers call, in one
  list. `GPow::extend`, `GPow::log_miss`, `heap_base::<Mem>` and `Mem::conflict` enter through
  their bridges (`memExtend_spec`, `memLogMiss_spec`, `memHeapBase_spec_of`, `memConflict_spec`),
  each with the stack its own frame leaves.
- `walk_mem_spec'`: `walk::<Mem>` meets its contract from the callees' list and the open handlers.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverX64V3Clmul.Hints (ExtendSpec LogMissSpec DlogSpec extendFrame logMissFrame dlogFrame)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.HeapBase (budget)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The handlers not proved yet**, each its `HintOk`/`OpOk` instance (`hintTag`, `opTag`). -/
structure OpenHandlers (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop where
  frameAddress : HintOk K rt S 0
  allocFrames : HintOk K rt S 1
  alloc : HintOk K rt S 2
  allocDyn : HintOk K rt S 3
  allocArm : HintOk K rt S 4
  cellAddress : HintOk K rt S 5
  witnessStack : HintOk K rt S 6
  witnessHeap : HintOk K rt S 7
  log2Ceil : HintOk K rt S 8
  digitDecomposeExp : HintOk K rt S 11
  windowsExp : HintOk K rt S 12
  inverse : HintOk K rt S 14
  print : HintOk K rt S 15
  xor : OpOk K rt S 0
  mul : OpOk K rt S 1
  jump : OpOk K rt S 4
  keccak : OpOk K rt S 5

/-- **Every handler's obligation**, from the open handlers and the proved ones: `BitDecompose`
(`9`), `BitDecomposeExp` (`10`), `FieldLimbs` (`13`), `SET` (`2`), `DEREF` (`3`). -/
theorem handlersOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (U : OpenHandlers K rt S)
    (hBD : HintOk K rt S 9) (hBDE : HintOk K rt S 10) (hFL : HintOk K rt S 13)
    (hSet : OpOk K rt S 2) (hDeref : OpOk K rt S 3) : ∀ h, HandlerOk K rt S h
  | .hint ⟨t, ht⟩ =>
    match t, ht with
    | 0, _ => U.frameAddress | 1, _ => U.allocFrames | 2, _ => U.alloc | 3, _ => U.allocDyn
    | 4, _ => U.allocArm | 5, _ => U.cellAddress | 6, _ => U.witnessStack
    | 7, _ => U.witnessHeap | 8, _ => U.log2Ceil | 9, _ => hBD | 10, _ => hBDE
    | 11, _ => U.digitDecomposeExp | 12, _ => U.windowsExp | 13, _ => hFL | 14, _ => U.inverse
    | 15, _ => U.print | _ + 16, h => absurd h (by omega)
  | .op ⟨t, ht⟩ =>
    match t, ht with
    | 0, _ => U.xor | 1, _ => U.mul | 2, _ => hSet | 3, _ => hDeref | 4, _ => U.jump
    | 5, _ => U.keccak | _ + 6, h => absurd h (by omega)

/-- **The callees' contracts** of `walk::<Mem>` and its proved handlers, with `S` bytes of stack
below a call from the loop. A callee entered through its bridge has the stack its frame leaves:
`Mem::conflict` (80), `GPow::extend` (`extendFrame`), `GPow::log_miss` (`logMissFrame`),
`bounded_dlog` (`dlogFrame`), `heap_base::<Mem>` (`budget`); the bridged code placed somewhere.
`HeapModelFacts` is the model's `heap_base` facts, `heap_base::<Mem>`'s open hypothesis. -/
structure WalkMemCallees (rt : Runtime) (S : Nat) : Prop where
  execErrorNew : ExecErrorNewSpec rt S
  memGrow : MemGrowSpec rt S
  memSpread : MemSpreadSpec rt S
  memLink : MemLinkSpec rt S
  memNote : MemNoteSpec rt S
  readsGrowOne : ReadsGrowOneSpec rt S
  drowVecGrowOne : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  rowSetDrop : Glue.RowSetDropSpec rt S
  conflict : ∃ k Sc, Placed ProverX64V3Clmul.Execute.MemConflict.code k ∧ Sc + 80 = S ∧
    ExecErrorNewSpec rt Sc
  extend : ∃ Sx, Sx + extendFrame = S ∧ ExtendSpec rt Sx
  logMiss : ∃ Sl, Sl + logMissFrame = S ∧ LogMissSpec rt Sl
  dlog : ∃ Sd, Sd + dlogFrame = S ∧ DlogSpec rt Sd
  heapBase : ∃ k Sh, Placed ExecuteMem2.code k ∧ budget Sh = S ∧ LogMissSpec rt Sh ∧
    HeapModelFacts

namespace WalkMemCallees

variable {rt : Runtime} {S : Nat} (C : WalkMemCallees rt S)
include C

theorem memConflict : MemConflictSpec rt S := by
  obtain ⟨k, Sc, hp, rfl, he⟩ := C.conflict
  exact Conflict.memConflict_spec hp he

theorem memExtend : MemExtendSpec rt S := by
  obtain ⟨Sx, rfl, hx⟩ := C.extend
  exact E2.Callee.memExtend_spec hx

theorem memLogMiss : MemLogMissSpec rt S := by
  obtain ⟨Sl, rfl, hl⟩ := C.logMiss
  exact E2.Callee.memLogMiss_spec hl

theorem memHeapBase : MemHeapBaseSpec rt S := by
  obtain ⟨k, Sh, hp, rfl, hl, hF⟩ := C.heapBase
  exact E2.Callee.memHeapBase_spec_of hp hl hF

end WalkMemCallees

/-- **Every handler's obligation**, from the callees' contracts and the open handlers. -/
theorem handlersOk_of_callees {K : MemWalkKit} {rt : Runtime} {S : Nat} (C : WalkMemCallees rt S)
    (U : OpenHandlers K rt S) : ∀ h, HandlerOk K rt S h := by
  obtain ⟨Sd, hSd, hD⟩ := C.dlog
  exact handlersOk U
    (E2.BitDecompose.hintOk_bitDecompose C.memGrow C.memConflict C.memSpread C.execErrorNew
      C.memHeapBase)
    (E2.BitDecomposeExp.hintOk_bitDecomposeExp C.memGrow C.memConflict C.memSpread
      C.execErrorNew C.memHeapBase hSd hD)
    (E2.FieldLimbs.hintOk_fieldLimbs C.memGrow C.memConflict C.memSpread C.execErrorNew)
    (E3.Set.opOk_set C.execErrorNew C.memGrow C.memConflict C.memSpread C.malloc C.drowVecGrowOne)
    (E4.Deref.opOk3 C.execErrorNew C.memGrow C.readsGrowOne C.memLogMiss C.memLink C.memSpread
      C.memConflict C.memExtend C.memNote C.malloc C.drowVecGrowOne)

/-- **`walk::<Mem>` meets its contract**, its code at `k`, from its callees' contracts
(`WalkMemCallees`) and the handlers not proved yet (`OpenHandlers`). -/
theorem walk_mem_spec' {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (C : WalkMemCallees rt S) (U : OpenHandlers K rt S) :
    WalkMemSpec K rt S :=
  walk_mem_spec hpl (handlersOk_of_callees C U) C.execErrorNew C.memExtend C.rowSetDrop C.free
    babyBlocksPos

end

#guard_axioms handlersOk
#guard_axioms handlersOk_of_callees
#guard_axioms walk_mem_spec'

end ProverX64V3Clmul.Execute.WalkMem
