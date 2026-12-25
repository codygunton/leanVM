module

public import ProverX64V3Clmul.Execute.WalkMem.Spec
public import ProverX64V3Clmul.Execute.WalkMem.HolePost
public import ProverX64V3Clmul.Execute.WalkMem.E1.FrameAddress.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E1.CellAddress.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E1.Print
public import ProverX64V3Clmul.Execute.WalkMem.E1.Inverse.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocArm.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocDyn.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.AllocFrames.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.StackHint
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.HeapHint
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.Log2Ceil.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E2.WindowsExp.Hint
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Ok
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Back
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Assemble
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Placed
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Conflict
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Main
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Extend
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.LogMiss
public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Heap
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNext.Spec
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s handlers, assembled (x86-64)

- `WalkMemCallees`: the contracts of every callee the walk and its proved handlers call, in one
  list. `GPow::extend`, `GPow::log_miss`, `heap_base::<Mem>`, `Mem::conflict`, `Mem::spread`,
  `{closure#20}` and `KECCAK`'s iterator's `next` enter through their bridges or proofs
  (`memExtend_spec`, `memLogMiss_spec`, `memHeapBase_spec_of`, `memConflict_spec`,
  `mem_spread_spec`, `keccakFault_spec`, `shuntNext_spec`), each with the stack its own frame
  leaves; `WalkMemCallees.keccak` gathers `KECCAK`'s (`E5.KeccakCallees`).
- `OpenHandlers`: what is not proved yet, the open pieces of proved handlers: the witness hints'
  pop failing (`WitnessStack` `6`, `WitnessHeap` `7`: `E2.PopFailOk`, decision 7). `KECCAK`'s
  placed write from 5750 on is `E5.Place.placedOk`, the unplaced one `E5.writeOk_of_placed`'s, the
  way there, around the inlined `keccak_f`, `E5.aroundOk_of_write`.
- `handlersOk`: every handler's obligation. The proved ones: `FrameAddress` (`0`),
  `AllocFrames` (`1`), `Alloc` (`2`), `AllocDyn` (`3`), `AllocArm` (`4`), `CellAddress` (`5`),
  `WitnessStack` (`6`), `WitnessHeap` (`7`), `Log2Ceil` (`8`), `BitDecompose` (`9`),
  `BitDecomposeExp` (`10`), `DigitDecomposeExp` (`11`), `WindowsExp` (`12`), `FieldLimbs` (`13`),
  `Inverse` (`14`), `Print` (`15`, vacuous: the plan has no print hint);
  `XOR` and `MUL` (`0`, `1`, `opOk_xorMul_of`, with `backOk`), `SET` (`2`), `DEREF` (`3`),
  `JUMP` (`4`, `opOk_jump`, with `takenOk`), `KECCAK` (`5`, `E5.opOk_keccak`).
- `walk_mem_retSpec`: `walk::<Mem>`'s return (`WalkMemRetSpec`) from the callees' list and what is
  open, at one runtime.
- `walk_mem_spec'`: `walk::<Mem>` meets its contract from the same at every `rt.holed H`, `H` bytes
  of the hole (`WalkMemSpec.of_holed`). The proofs of `WalkMemCallees`' fields take any runtime; the
  runtime's contracts they start from hold at `rt.holed H` if they do at `rt`
  (`MallocSpec.holed` and the others of `ProverAsm/Runtime/Holed.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverX64V3Clmul.Hints (ExtendSpec LogMissSpec DlogSpec extendFrame logMissFrame dlogFrame)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec)
open ProverX64V3Clmul.Execute.HeapBase (budget)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The callees' contracts** of `walk::<Mem>` and its proved handlers, with `S` bytes of stack
below a call from the loop. A callee entered through its bridge has the stack its frame leaves:
`Mem::conflict` (80), `Mem::spread` (352, its own callees there, `Mem::conflict` placed as
`conflict`'s), `GPow::extend` (`extendFrame`), `GPow::log_miss` (`logMissFrame`), `bounded_dlog`
(`dlogFrame`), `heap_base::<Mem>` (`budget`); the bridged code placed somewhere.
`GPow::extend` comes with its assertion's stop past `MAX_INDEX` (`ExtendStopSpec`). `F64::inv`
(`XOR`'s and `MUL`'s back-solve) is called with its stack (`invStack`) within `S`, `Stream::pop`
(the witness hints') with its frame (`popStack`). -/
structure WalkMemCallees (rt : Runtime) (S : Nat) : Prop where
  execErrorNew : ExecErrorNewSpec rt S
  memGrow : MemGrowSpec rt S
  memLink : MemLinkSpec rt S
  memNote : MemNoteSpec rt S
  readsGrowOne : ReadsGrowOneSpec rt S
  drowVecGrowOne : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  rowSetDrop : Glue.RowSetDropSpec rt S
  conflict : ∃ k Sc, Placed ProverX64V3Clmul.Execute.MemConflict.code k ∧ Sc + 80 = S ∧
    ExecErrorNewSpec rt Sc
  spread : ∃ k Ss, Placed ProverX64V3Clmul.Execute.MemSpread.code k ∧ Ss + 352 = S ∧
    MallocSpec rt Ss ∧ FreeSpec rt Ss ∧ MemGrowSpec rt Ss ∧
    GrowOneSpecFor u32GrowOneLabel 4 4 rt Ss ∧ ∃ Sc, Sc + 80 = Ss ∧ ExecErrorNewSpec rt Sc
  extend : ∃ Sx, Sx + extendFrame = S ∧ ExtendSpec rt Sx ∧ E2.Callee.ExtendStopSpec rt Sx
  logMiss : ∃ Sl, Sl + logMissFrame = S ∧ LogMissSpec rt Sl
  dlog : ∃ Sd, Sd + dlogFrame = S ∧ DlogSpec rt Sd
  heapBase : ∃ k Sh, Placed ExecuteMem2.code k ∧ budget Sh = S ∧ LogMissSpec rt Sh
  inv : Spec (Kraken.Labels.label! E3.Xor.invLabel) Field.Inv.InvPre Field.Inv.InvPost
  invStack : Field.Inv.invStack ≤ S
  pop : Spec (Kraken.Labels.label! E2.popLabel) Pop.PopPre Pop.PopPost
  popStack : Pop.popFrame ≤ S
  keccakInput : SegWalk.KeccakInputSpec rt S
  placeValue : SegWalk.PlaceValueSpec rt S
  keccakFault : ∃ k Sf, Placed ProverX64V3Clmul.Execute.MemClosure20.code k ∧ Sf + 80 = S ∧
    ExecErrorNewSpec rt Sf
  shuntNext : ∃ k Sn, Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k ∧ Sn + 224 = S ∧
    ExecErrorNewSpec rt Sn
  lanesGrowOne : GrowOneSpecFor E5.Pre.lanesGrowOneSym 200 8 rt S
  u32Reserve : ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym
    4 4 true rt S

namespace WalkMemCallees

variable {rt : Runtime} {S : Nat} (C : WalkMemCallees rt S)
include C

theorem memConflict : MemConflictSpec rt S := by
  obtain ⟨k, Sc, hp, rfl, he⟩ := C.conflict
  exact Conflict.memConflict_spec hp he

theorem memSpread : MemSpreadSpec rt S := by
  obtain ⟨kc, -, hpc, -, -⟩ := C.conflict
  obtain ⟨k, Ss, hp, rfl, hmal, hfree, hg, hgo, Sc, rfl, he⟩ := C.spread
  exact Spread.mem_spread_spec hp hmal hfree hg (Conflict.memConflict_spec hpc he) hgo

theorem memExtend : MemExtendSpec rt S := by
  obtain ⟨Sx, rfl, hx, hs⟩ := C.extend
  exact E2.Callee.memExtend_spec hx hs

theorem memLogMiss : MemLogMissSpec rt S := by
  obtain ⟨Sl, rfl, hl⟩ := C.logMiss
  exact E2.Callee.memLogMiss_spec hl

theorem memHeapBase : MemHeapBaseSpec rt S := by
  obtain ⟨k, Sh, hp, rfl, hl⟩ := C.heapBase
  exact E2.Callee.memHeapBase_spec_of hp hl

/-- `KECCAK`'s callees (`E5.KeccakCallees`), from the list. -/
theorem keccak : E5.KeccakCallees rt S := by
  obtain ⟨kf, Sf, hpf, rfl, hef⟩ := C.keccakFault
  refine ⟨C.execErrorNew, C.memGrow, C.memConflict, C.memSpread, C.malloc, C.free, C.keccakInput,
    Closure20.keccakFault_spec hpf hef, C.placeValue, ?_, C.lanesGrowOne, C.u32Reserve,
    C.drowVecGrowOne, C.readsGrowOne⟩
  obtain ⟨kn, Sn, hpn, hSn, hen⟩ := C.shuntNext
  rw [← hSn]
  exact ShuntNext.shuntNext_spec hpn hen

end WalkMemCallees

/-- **What is not proved yet**: the witness hints' pop failing (`PopFailOk`, at the pop's call
946 and 671). -/
structure OpenHandlers (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop where
  witnessStackFail : E2.PopFailOk K rt S 6 946
  witnessHeapFail : E2.PopFailOk K rt S 7 671

/-- **Every handler's obligation**, from the callees' contracts and what is not proved yet. -/
theorem handlersOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (C : WalkMemCallees rt S)
    (U : OpenHandlers K rt S) : ∀ h, HandlerOk K rt S h := by
  obtain ⟨Sd, hSd, hD⟩ := C.dlog
  have hXM : OpOk K rt S 0 ∧ OpOk K rt S 1 := E3.Xor.opOk_xorMul_of
    (E3.Xor.backOk C.execErrorNew C.memGrow C.memConflict C.memSpread babyBlocksPos C.inv
      C.invStack)
    C.malloc C.drowVecGrowOne C.memGrow C.memConflict C.memSpread C.readsGrowOne C.execErrorNew
    babyBlocksPos
  have hFA : HintOk K rt S 0 :=
    E1.FrameAddress.hintOk_frameAddress C.execErrorNew C.memExtend C.memNote
  have hAl : HintOk K rt S 2 := E2.Alloc.hintOk_alloc C.execErrorNew C.memExtend C.memNote
    C.memGrow C.memConflict C.memSpread
  have hAF : HintOk K rt S 1 := E2.AllocFrames.hintOk_allocFrames C.execErrorNew C.memExtend
    C.memNote C.memGrow C.memConflict C.memSpread C.memLogMiss
  have hAD : HintOk K rt S 3 := E2.AllocDyn.hintOk_allocDyn C.execErrorNew C.memExtend C.memNote
    C.memGrow C.memConflict C.memSpread C.memLogMiss
  have hWS : HintOk K rt S 6 := E2.Witness.hintOk_witnessStack C.memGrow C.memConflict
    C.memSpread C.execErrorNew C.pop C.popStack U.witnessStackFail
  have hWH : HintOk K rt S 7 := E2.Witness.hintOk_witnessHeap C.memGrow C.memConflict
    C.memSpread C.execErrorNew C.memHeapBase C.pop C.popStack U.witnessHeapFail
  have hAA : HintOk K rt S 4 := E2.AllocArm.hintOk_allocArm C.execErrorNew C.memExtend C.memNote
    C.memGrow C.memConflict C.memSpread C.memLogMiss
  have hInv : HintOk K rt S 14 := E1.Inverse.hintOk_inverse C.execErrorNew C.memGrow
    C.memConflict C.memSpread C.inv C.invStack
  have hCA : HintOk K rt S 5 := E1.CellAddress.hintOk_cellAddress C.execErrorNew C.memExtend
    C.memGrow C.memConflict C.memSpread
  have hL2 : HintOk K rt S 8 := E2.Log2Ceil.hintOk_log2Ceil C.memGrow C.memConflict
    C.memSpread C.execErrorNew C.memHeapBase
  have hBD : HintOk K rt S 9 := E2.BitDecompose.hintOk_bitDecompose C.memGrow C.memConflict
    C.memSpread C.execErrorNew C.memHeapBase
  have hBDE : HintOk K rt S 10 := E2.BitDecomposeExp.hintOk_bitDecomposeExp C.memGrow
    C.memConflict C.memSpread C.execErrorNew C.memHeapBase hSd hD
  have hDDE : HintOk K rt S 11 := E2.DigitDecomposeExp.hintOk_digitDecomposeExp C.memGrow
    C.memConflict C.memSpread C.execErrorNew C.memHeapBase hSd hD
  have hWE : HintOk K rt S 12 := E2.WindowsExp.hintOk_windowsExp C.memGrow C.memConflict
    C.memSpread C.execErrorNew C.memHeapBase
  have hFL : HintOk K rt S 13 := E2.FieldLimbs.hintOk_fieldLimbs C.memGrow C.memConflict
    C.memSpread C.execErrorNew
  have hSet : OpOk K rt S 2 := E3.Set.opOk_set C.execErrorNew C.memGrow C.memConflict C.memSpread
    C.malloc C.drowVecGrowOne
  have hDeref : OpOk K rt S 3 := E4.Deref.opOk3 C.execErrorNew C.memGrow C.readsGrowOne
    C.memLogMiss C.memLink C.memSpread C.memConflict C.memExtend C.memNote C.malloc
    C.drowVecGrowOne
  have hJump : OpOk K rt S 4 := E3.Jump.opOk_jump C.memLogMiss C.memGrow C.readsGrowOne
    C.execErrorNew babyBlocksPos C.malloc C.drowVecGrowOne
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · show HintOk K rt S t
    match t, ht with
    | 0, _ => exact hFA | 1, _ => exact hAF | 2, _ => exact hAl
    | 3, _ => exact hAD | 4, _ => exact hAA | 5, _ => exact hCA
    | 6, _ => exact hWS | 7, _ => exact hWH | 8, _ => exact hL2
    | 9, _ => exact hBD | 10, _ => exact hBDE | 11, _ => exact hDDE
    | 12, _ => exact hWE | 13, _ => exact hFL | 14, _ => exact hInv
    | 15, _ => exact E1.Print.hintOk_print | _ + 16, h => exact absurd h (by omega)
  · show OpOk K rt S t
    match t, ht with
    | 0, _ => exact hXM.1 | 1, _ => exact hXM.2 | 2, _ => exact hSet | 3, _ => exact hDeref
    | 4, _ => exact hJump
    | 5, _ =>
      exact E5.opOk_keccak (E5.aroundOk_of_write (E5.writeOk_of_placed E5.Place.placedOk))
        C.keccak
    | _ + 6, h => exact absurd h (by omega)

/-- **`walk::<Mem>`'s return** (`WalkMemRet`), its code at `k`, from its callees' contracts
(`WalkMemCallees`) and what is not proved yet (`OpenHandlers`). -/
theorem walk_mem_retSpec {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k) (C : WalkMemCallees rt S) (U : OpenHandlers K rt S) :
    WalkMemRetSpec K rt S :=
  walk_mem_spec hpl (handlersOk C U) C.execErrorNew C.memExtend C.rowSetDrop C.free
    babyBlocksPos

/-- **`walk::<Mem>` meets its contract**, its code at `k`, from its callees' contracts
(`WalkMemCallees`) and what is not proved yet (`OpenHandlers`), each at the runtimes that also own
some bytes `H` of the hole. -/
theorem walk_mem_spec' {K : MemWalkKit} {rt : Runtime} {S k : Nat}
    (hpl : Placed ExecuteMem.code k)
    (C : ∀ H, (∀ p, H p → InHole p) → WalkMemCallees (rt.holed H) S)
    (U : ∀ H, (∀ p, H p → InHole p) → OpenHandlers K (rt.holed H) S) : WalkMemSpec K rt S :=
  WalkMemSpec.of_holed fun H hH ↦ walk_mem_retSpec hpl (C H hH) (U H hH)

end

#guard_axioms handlersOk
#guard_axioms walk_mem_retSpec
#guard_axioms walk_mem_spec'

end ProverX64V3Clmul.Execute.WalkMem
