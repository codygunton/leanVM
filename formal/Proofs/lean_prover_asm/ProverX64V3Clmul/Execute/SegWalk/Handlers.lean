module

public import ProverX64V3Clmul.Execute.SegWalk.GrowL
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocDyn.Lift
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Lift
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Lift
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Lift
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Print
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Set.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>` under a run (x86-64): every handler meets the loop's obligation

`HandlerCallees`: the contracts of the handlers' callees under the run. `HandlerCallees.handlers`: from them and the program's length law, each of the loop's handlers
meets its obligation (`HandlerOk`). `Print`'s handler (hint `15`) is never entered: a plan has no print hint (`HintPre.noPrint`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Hints ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The contracts of the handlers' callees** under the run `E`, with `S` bytes of stack. -/
structure HandlerCallees [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewE E rt S
  over : OverE E rt S
  spread : SpreadE E rt S
  cacheInsert : CacheInsertE E rt S
  find : FindE E rt S
  readK : ReadKE E rt S
  link : LinkE E rt S
  heapBase : HeapBaseE E rt S
  dlog : BoundedDlogE E rt S
  pop : PopE E
  popFail : PopFailE E rt S
  inv : InvE E
  pend : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 rt S
  event : GrowOneE E eventGrowOneSym 32 8 rt S
  fixup : GrowOneE E fixupGrowOneSym 12 4 rt S
  chunks : GrowOneE E RowKit.drowChunksSym 24 8 rt S
  lanes : GrowOneE E lanesGrowOneSym 200 8 rt S
  keccakInput : Keccak.KeccakInputE E rt S
  keccakFault : Keccak.KeccakFaultE E rt S
  placeValue : Keccak.PlaceValueE E rt S
  shuntNext : Keccak.ShuntNextE E rt S
  krowPushMut : Keccak.KrowPushMutE E rt S
  /-- The stack of `malloc` and `free`, of `Stream::pop` and of `F64::inv`. -/
  budget : rt.budget ≤ S
  popStack : Pop.popFrame + 8 ≤ S
  invStack : Field.Inv.invStack ≤ S

end

public section

/-- **Every handler of `walk::<Segment>`'s loop meets its obligation** under the run `E`. -/
theorem HandlerCallees.handlers [Host] {E : RunCfg} (hR : E.Ok) (hF : E.Full) {K : WalkKit GPow} {LK : LoopKit} {rt : Runtime} {S : Nat}
    (C : HandlerCallees E rt (S - (walkFrame + 8))) (PL : Jump.PlanLenLaw K LK) : ∀ h, HandlerOk E K LK rt S h
  | .hint ⟨0, _⟩ => FrameAddress.hintOk hR hF C.cacheInsert C.errNew
  | .hint ⟨1, _⟩ => AllocFrames.hintOk hR hF C.errNew C.cacheInsert C.over C.event C.spread C.find
  | .hint ⟨2, _⟩ => Alloc.hintOk hR hF C.errNew C.cacheInsert C.over C.event C.spread
  | .hint ⟨3, _⟩ => AllocDyn.hintOk hR hF C.errNew C.cacheInsert C.over C.event C.spread C.find
  | .hint ⟨4, _⟩ => AllocArm.hintOk hR hF C.errNew C.cacheInsert C.over C.event C.spread C.find
  | .hint ⟨5, _⟩ => CellAddress.hintOk hR hF C.errNew C.over C.event C.spread
  | .hint ⟨6, _⟩ => WitnessStack.hintOk hR hF C.errNew C.over C.event C.spread C.pop C.popStack C.popFail
  | .hint ⟨7, _⟩ => WitnessHeap.hintOk hR hF C.errNew C.heapBase C.over C.event C.spread C.pop C.popStack C.popFail
  | .hint ⟨8, _⟩ => Log2Ceil.hintOk hR hF C.errNew C.over C.event C.spread C.heapBase
  | .hint ⟨9, _⟩ => BitDecompose.hintOk hR hF C.errNew C.over C.event C.spread C.heapBase
  | .hint ⟨10, _⟩ => BitDecomposeExp.hintOk hR hF C.errNew C.over C.event C.spread C.heapBase C.dlog
  | .hint ⟨11, _⟩ => DigitDecomposeExp.hintOk hR hF C.errNew C.over C.event C.spread C.heapBase C.dlog
  | .hint ⟨12, _⟩ => WindowsExp.hintOk hR hF C.errNew C.over C.event C.spread C.heapBase
  | .hint ⟨13, _⟩ => FieldLimbs.hintOk hR hF C.errNew C.over C.event C.spread
  | .hint ⟨14, _⟩ => Inverse.hintOk hR hF C.errNew C.over C.event C.spread C.inv C.invStack
  | .hint ⟨15, _⟩ => Print.hintOk_print
  | .hint ⟨_ + 16, h⟩ => absurd h (by omega)
  | .op 0 => (Arith.arith_ok hR hF ⟨⟨C.over, C.pend, C.fixup, C.chunks, C.budget⟩, C.errNew, C.inv, C.invStack, C.spread, C.event⟩).1
  | .op 1 => (Arith.arith_ok hR hF ⟨⟨C.over, C.pend, C.fixup, C.chunks, C.budget⟩, C.errNew, C.inv, C.invStack, C.spread, C.event⟩).2
  | .op 2 => Set.set_ok hR hF ⟨⟨⟨C.fixup, C.chunks, C.budget⟩, C.over, C.pend⟩, C.errNew, C.spread, C.event⟩
  | .op 3 => Deref.deref_ok hR hF ⟨C.errNew, ⟨⟨C.fixup, C.chunks, C.budget⟩, C.over, C.pend⟩, C.find, C.cacheInsert, C.event, C.spread, C.link⟩ PL
  | .op 4 => Jump.jump_ok hR hF ⟨C.errNew, C.readK, ⟨C.fixup, C.chunks, C.budget⟩, C.find, C.cacheInsert⟩ PL
  | .op 5 => Keccak.keccak_ok hR hF ⟨C.errNew, C.over, C.spread, C.pend, C.fixup, C.event, C.lanes, C.budget, C.keccakInput, C.keccakFault, C.placeValue, C.shuntNext,
      C.krowPushMut⟩

end

#guard_axioms HandlerCallees.handlers

end ProverX64V3Clmul.Execute.SegWalk
