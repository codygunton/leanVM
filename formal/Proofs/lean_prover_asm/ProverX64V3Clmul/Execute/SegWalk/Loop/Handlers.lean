module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Lift
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Lift
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Lift
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Lift
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Print
public import ProverX64V3Clmul.Execute.SegWalk.Set.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Lift
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Streams
public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Spec
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s handlers, assembled (x86-64)

As `walk::<Mem>`'s (`WalkMem/Handlers.lean`):

- `SegWalkCallees`: the contracts of every callee the walk and its proved handlers call, in one
  list, with `S` bytes of stack below a call from the loop (`S - (walkFrame + 8)` for the walk's
  stack `S`). `ExecError::new` enters through its proof (`ErrNew.execErrorNew_spec`): its own
  callees' contracts (`malloc`, `memcpy`, `format_inner`) with `144` bytes fewer, its frame.
- `OpenHandlers`: what is not proved yet: `KECCAK`'s (`5`) open pieces (`Keccak.OpenPieces`), from
  which `Keccak.keccak_ok` proves its `OpOk`.
- `handlersOk`: every handler's obligation. The proved ones: the hints `FrameAddress` (`0`,
  `FrameAddress.hintOk`), `AllocFrames` (`1`, `AllocFrames.hintOk`), `Alloc` (`2`,
  `Alloc.hintOk`), `AllocDyn` (`3`, `AllocDyn.hintOk`), `AllocArm` (`4`, `AllocArm.hintOk`),
  `CellAddress` (`5`, `CellAddress.hintOk`), `WitnessStack` (`6`, `WitnessStack.hintOk`),
  `WitnessHeap` (`7`, `WitnessHeap.hintOk`), `Log2Ceil` (`8`, `Log2Ceil.hintOk`), `BitDecompose`
  (`9`, `BitDecompose.hintOk`), `BitDecomposeExp` (`10`, `BitDecomposeExp.hintOk`),
  `DigitDecomposeExp` (`11`, `DigitDecomposeExp.hintOk`), `WindowsExp` (`12`,
  `WindowsExp.hintOk`), `FieldLimbs` (`13`, `FieldLimbs.hintOk`), `Inverse` (`14`,
  `Inverse.hintOk`) and `Print` (`15`, never entered: `Print.hintOk_print`); `XOR` and `MUL` (`0`,
  `1`, `Arith.arith_ok`); `SET` (`2`, `Set.set_ok`); `DEREF` (`3`, `Deref.deref_ok`) and `JUMP`
  (`4`, `Jump.jump_ok`), both with the program's length law `Jump.PlanLenLaw`; `KECCAK` (`5`,
  `Keccak.keccak_ok`) from what is open of it.
- `walk_seg_spec`: `walk::<Segment>` meets `SegWalkSpec` from the callees' list, the kits' laws
  (with `PlanLenLaw`) and what is open. Once `OpenHandlers` is empty it is the end theorem.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor ReserveSpecFor coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Shim.Callees.PushGrow (KrowPushMutSpec)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

variable [Host]

/-- **The callees' contracts** of `walk::<Segment>` and its proved handlers, with `S` bytes of
stack below a call from the loop: `Xor`/`Mul`'s row (`Arith.Row.Callees`: `over`, the pending
counts', fixups' and chunks' `grow_one`, `malloc`), `F64::inv`, `spread`, the events'
`grow_one`; the cache's insert (`FrameAddress`'s, and the inlined `g_log_below` copies',
`GLog.Spec`); `GPow::find` on the stack `T` below its frame (`findFrame`), called from those
copies; `heap_base::<Segment>`'s code placed, and its callees `over`, the events' `grow_one`,
the cache's insert and `GPow::find` on its stack `T` (`T + findFrame + 80 = S`, its frame);
`bounded_dlog` on its stack `Sd` below its frame (`dlogFrame`); `{closure#17}` (`ReadKSpec`,
`Jump`'s reads); `Segment::link` (`LinkSpec`, `Deref`'s `deref_cell`); the loop's
`drop_glue::<RowSet>` and `free`;
`Stream::pop`, its success path (`Pop.pop_spec`) with its frame and return slot, and its failing
call (`PopFailOk`); `ExecError::new`'s code placed, and its callees `malloc`, `memcpy` and
`format_inner` with `144` bytes fewer; `KECCAK`'s own (`Keccak.SegKeccakCallees`' beyond these:
`keccak_input`, `{closure#20}`, `place_value`, `GenericShunt::next`'s code placed with
`ExecError::new` `224` bytes below, `grow_one<Lanes>`, the placed cells' `do_reserve_and_handle`,
`Vec<Vec<Krow>>::push_mut`). -/
structure SegWalkCallees (rt : Runtime) (S : Nat) : Prop extends Arith.Row.Callees rt S where
  inv : NativeRustcX64.Spec (Kraken.Labels.label! Arith.Back.Inv.invLabel) Field.Inv.InvPre
    Field.Inv.InvPost
  invStack : Field.Inv.invStack ≤ S
  spread : SpreadSpec rt S
  event : GrowOneSpecFor eventGrowOneSym 32 8 rt S
  cacheInsert : CacheInsertSpec rt S
  find : ∃ T, T + Hints.findFrame = S ∧ Hints.FindSpec rt T
  heapBase : ∃ k T, Placed SegmentsSegment2.code k ∧ T + Hints.findFrame + 80 = S ∧
    OverSpec rt (T + Hints.findFrame) ∧
    GrowOneSpecFor eventGrowOneSym 32 8 rt (T + Hints.findFrame) ∧ Hints.FindSpec rt T ∧
    CacheInsertSpec rt (T + Hints.findFrame)
  dlog : ∃ Sd, Sd + Hints.dlogFrame = S ∧ Hints.DlogSpec rt Sd
  readK : ReadKSpec rt S
  link : LinkSpec rt S
  rowSetDrop : WalkMem.Glue.RowSetDropSpec rt S
  free : FreeSpec rt S
  pop : NativeRustcX64.Spec (Kraken.Labels.label! Execute.StreamPop.entryLabel) Pop.PopPre
    Pop.PopPost
  popStack : Pop.popFrame + 8 ≤ S
  popFail : PopFailOk rt S
  errNewCode : ∃ kE, Placed ExecErrorNew.code kE
  errNewStack : 144 ≤ S
  errNewMalloc : MallocSpec rt (S - 144)
  errNewMemcpy : MemcpySpec (S - 144)
  errNewFormat : SegWalk.SiteFormatSpec rt (S - 144)
  keccakInput : KeccakInputSpec rt S
  keccakFault : KeccakFaultSpec rt S
  placeValue : PlaceValueSpec rt S
  shuntNextCode : ∃ k, Placed ExecuteWalkNext.code k
  shuntNextStack : 224 ≤ S
  shuntNextErrNew : ExecErrorNewSpec rt (S - 224)
  lanesGrowOne : GrowOneSpecFor lanesGrowOneSym 200 8 rt S
  u32Reserve : ReserveSpecFor coreReserveSym 4 4 true rt S
  krowPushMut : KrowPushMutSpec rt S

namespace SegWalkCallees

variable {rt : Runtime} {S : Nat} (C : SegWalkCallees rt S)
include C

/-- `ExecError::new`'s contract, from its proof and its callees'. -/
theorem execErrorNew : ExecErrorNewSpec rt S := by
  obtain ⟨kE, hpE⟩ := C.errNewCode
  have := ErrNew.execErrorNew_spec hpE C.errNewMalloc C.errNewMemcpy C.errNewFormat
  rwa [Nat.sub_add_cancel C.errNewStack] at this

/-- `heap_base::<Segment>`'s contract, from its proof (`HeapBase.heap_base_spec`) and its
callees'. -/
theorem heapBaseOk : HeapBaseSpec rt S := by
  obtain ⟨k, T, hp, rfl, hO, hG, hF, hI⟩ := C.heapBase
  exact HeapBase.heap_base_spec hp hO hG hF hI

/-- `KECCAK`'s callees: `ExecError::new`, the row's, `spread`, the events' `grow_one`, `free` and
its own. -/
theorem keccak : Keccak.SegKeccakCallees rt S :=
  { errNew := C.execErrorNew
    row := C.toCallees
    spread := C.spread
    event := C.event
    free := C.free
    keccakInput := C.keccakInput
    keccakFault := C.keccakFault
    placeValue := C.placeValue
    shuntNextCode := C.shuntNextCode
    shuntNextStack := C.shuntNextStack
    shuntNextErrNew := C.shuntNextErrNew
    lanesGrowOne := C.lanesGrowOne
    u32Reserve := C.u32Reserve
    krowPushMut := C.krowPushMut }

/-- `Xor`/`Mul`'s callees. -/
theorem arith : Arith.Callees rt S :=
  { C.toCallees with
    errNew := C.execErrorNew
    inv := C.inv
    invStack := C.invStack
    spread := C.spread
    event := C.event }

/-- `Set`'s callees: `Xor`/`Mul`'s row callees (the chunks' `grow_one` is the same symbol), and
`ExecError::new`, `spread`, the events' `grow_one`. -/
theorem set : Set.Callees rt S :=
  { fixup := C.fixup
    chunks := C.chunks
    malloc := C.malloc
    over := C.over
    pend := C.pend
    errNew := C.execErrorNew
    spread := C.spread
    event := C.event }

/-- `Jump`'s callees: `ExecError::new`, `{closure#17}`, the row's (`Xor`/`Mul`'s `Fixup` and
chunks' `grow_one`, `malloc`), `GPow::find` and the cache's insert. -/
theorem jump : Jump.Callees rt S :=
  { errNew := C.execErrorNew
    readK := C.readK
    row := ⟨C.fixup, C.chunks, C.malloc⟩
    find := C.find
    cacheInsert := C.cacheInsert }

/-- `Deref`'s callees: `ExecError::new`, the bumps' and the row's (`over`, the pending counts'
`grow_one`, `Xor`/`Mul`'s `Fixup` and chunks' `grow_one`, `malloc`), `GPow::find` and the
cache's insert, the events' `grow_one`, `spread`, `link`. -/
theorem deref : Deref.Callees rt S :=
  { errNew := C.execErrorNew
    bumps :=
      { fixup := C.fixup
        chunks := C.chunks
        malloc := C.malloc
        over := C.over
        pend := C.pend }
    find := C.find
    cacheInsert := C.cacheInsert
    event := C.event
    spread := C.spread
    link := C.link }

end SegWalkCallees

/-- **What is not proved yet**: `KECCAK`'s open pieces on the callees' stack below the walk's frame
and its return slot (`Keccak.OpenPieces`). -/
structure OpenHandlers (K : WalkKit GPow) (LK : LoopKit) (rt : Runtime) (S : Nat) : Prop where
  keccakPieces : Keccak.OpenPieces rt (S - (walkFrame + 8))

/-- **Every handler's obligation**, from the callees' contracts, the program's length law
(`Jump.PlanLenLaw`) and what is not proved yet. -/
theorem handlersOk {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (C : SegWalkCallees rt (S - (walkFrame + 8))) (PL : Jump.PlanLenLaw K LK)
    (U : OpenHandlers K LK rt S) :
    ∀ h, HandlerOk K LK rt S h := by
  have hXM := Arith.arith_ok (K := K) (LK := LK) C.arith
  have hFA : HintOk K LK rt S 0 := FrameAddress.hintOk C.cacheInsert C.execErrorNew
  have hAl : HintOk K LK rt S 2 :=
    Alloc.hintOk C.execErrorNew C.cacheInsert C.over C.event C.spread
  have hCA : HintOk K LK rt S 5 := CellAddress.hintOk C.execErrorNew C.over C.event C.spread
  have hIv : HintOk K LK rt S 14 :=
    Inverse.hintOk C.execErrorNew C.over C.event C.spread C.inv C.invStack
  obtain ⟨T, hT, hF⟩ := C.find
  have hAD : HintOk K LK rt S 3 :=
    AllocDyn.hintOk C.execErrorNew C.cacheInsert C.over C.event C.spread hF hT
  have hAF : HintOk K LK rt S 1 :=
    AllocFrames.hintOk C.execErrorNew C.cacheInsert C.over C.event C.spread hF hT
  have hAA : HintOk K LK rt S 4 :=
    AllocArm.hintOk C.execErrorNew C.cacheInsert C.over C.event C.spread hF hT
  have hLC : HintOk K LK rt S 8 :=
    Log2Ceil.hintOk C.execErrorNew C.over C.event C.spread C.heapBaseOk
  have hBD : HintOk K LK rt S 9 :=
    BitDecompose.hintOk C.execErrorNew C.over C.event C.spread C.heapBaseOk
  obtain ⟨Sd, hSd, hD⟩ := C.dlog
  have hBE : HintOk K LK rt S 10 :=
    BitDecomposeExp.hintOk C.execErrorNew C.over C.event C.spread C.heapBaseOk hD hSd
  have hDE : HintOk K LK rt S 11 :=
    DigitDecomposeExp.hintOk C.execErrorNew C.over C.event C.spread C.heapBaseOk hD hSd
  have hFL : HintOk K LK rt S 13 := FieldLimbs.hintOk C.execErrorNew C.over C.event C.spread
  have hWS : HintOk K LK rt S 6 := WitnessStack.hintOk C.execErrorNew C.over C.event C.spread
    C.pop C.popStack C.popFail
  have hWH : HintOk K LK rt S 7 := WitnessHeap.hintOk C.execErrorNew C.heapBaseOk C.over C.event
    C.spread C.pop C.popStack C.popFail
  have hWE : HintOk K LK rt S 12 := WindowsExp.hintOk C.execErrorNew C.over C.event C.spread
    C.heapBaseOk
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · show HintOk K LK rt S t
    match t, ht with
    | 0, _ => exact hFA | 1, _ => exact hAF | 2, _ => exact hAl
    | 3, _ => exact hAD | 4, _ => exact hAA | 5, _ => exact hCA
    | 6, _ => exact hWS | 7, _ => exact hWH | 8, _ => exact hLC
    | 9, _ => exact hBD | 10, _ => exact hBE
    | 11, _ => exact hDE | 12, _ => exact hWE
    | 13, _ => exact hFL | 14, _ => exact hIv | 15, _ => exact Print.hintOk_print
    | _ + 16, h => exact absurd h (by omega)
  · show OpOk K LK rt S t
    match t, ht with
    | 0, _ => exact hXM.1 | 1, _ => exact hXM.2 | 2, _ => exact Set.set_ok C.set
    | 3, _ => exact Deref.deref_ok C.deref PL
    | 4, _ => exact Jump.jump_ok C.jump PL
    | 5, _ => exact Keccak.keccak_ok U.keccakPieces C.keccak
    | _ + 6, h => exact absurd h (by omega)

/-- **`walk::<Segment>` meets its contract**, its code at `k`, from its callees' contracts
(`SegWalkCallees`, below the walk's frame and its return slot), the heap's and the shared
objects' laws (`HeapLaws`, `SharedLaws`, the program's length's `Jump.PlanLenLaw`) and what is
not proved yet (`OpenHandlers`). -/
theorem walk_seg_spec {k : Nat} {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (hpl : Placed SegmentsSegment.code k) (C : SegWalkCallees rt (S - (walkFrame + 8)))
    (HL : HeapLaws K LK) (SL : SharedLaws K LK) (PL : Jump.PlanLenLaw K LK)
    (U : OpenHandlers K LK rt S) :
    SegWalkSpec K rt S := by
  obtain ⟨kE, hpE⟩ := C.errNewCode
  have h144 := C.errNewStack
  exact walk_spec hpl hpE (by omega) HL SL C.rowSetDrop C.free C.errNewMalloc C.errNewMemcpy
    C.errNewFormat (handlersOk C PL U)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.SegWalkCallees.execErrorNew
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.SegWalkCallees.heapBaseOk
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.handlersOk
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.walk_seg_spec

end ProverX64V3Clmul.Execute.SegWalk.Loop
