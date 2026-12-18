/-
  LeanVM.Compiler.Kernel.Place

  `placeFn` in a form the kernel evaluates faster, and its equality with `placeFn`.
-/

module

public import LeanVM.Compiler.Place
public meta import LeanVM.Compiler.Kernel.Devirt
public meta import LeanVM.Guest.KernelCopy

/-!
# Placement, for the kernel

The kernel evaluates `placeFn` through its monad, `ReaderT Ctx (StateT St (Except String))`: each
`bind` is an instance's projection, then `ReaderT.bind`, `StateT.bind` and `Except.bind` with
their matchers; each `match` goes through its matcher and a sparse `casesOn`; and each
`{ s with … }` rebuilds the state with the fields it keeps as projections of the old one, which a
later read walks back through every state since the field was written.

* `bindK`, `pureK`, `getK`, …: the operations of `P` as the functions of the context and the state
  they unfold to;
* `devirt` copies the placer with these in place of `P`'s instances (`placeFn.dv`, `placeFn.dv_eq`);
* `kernel_copy` copies that with the operations written in place, the matchers as recursors, and
  the state and the scope rebuilt by their recursors (`placeFn.dv.kc`, `placeFn.dv.kc_eq`).

`placeFnK_eq : placeFnK = placeFn`: a check of a placement decides it on `placeFnK` and rewrites.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

namespace PlaceK

/-- `P`'s `bind`: run `x`, then `f` on its value and state. -/
def bindK {α β : Type} (x : P α) (f : α → P β) : P β := fun ctx st =>
  match x ctx st with
  | .ok (a, st') => f a ctx st'
  | .error e => .error e

/-- `P`'s `pure`. -/
def pureK {α : Type} (a : α) : P α := fun _ st => .ok (a, st)

/-- `P`'s `map`. -/
def mapK {α β : Type} (f : α → β) (x : P α) : P β := fun ctx st =>
  match x ctx st with
  | .ok (a, st') => .ok (f a, st')
  | .error e => .error e

/-- `P`'s `get`. -/
def getK : P St := fun _ st => .ok (st, st)

/-- `P`'s `set`. -/
def setK (s : St) : P PUnit := fun _ _ => .ok (PUnit.unit, s)

/-- `P`'s `modify`. -/
def modifyK (f : St → St) : P PUnit := fun _ st => .ok (PUnit.unit, f st)

/-- `P`'s `modifyGet`. -/
def modifyGetK {α : Type} (f : St → α × St) : P α := fun _ st => .ok (f st)

/-- `P`'s `read`. -/
def readK : P Ctx := fun ctx st => .ok (ctx, st)

/-- `P`'s `throw`. -/
def throwK {α : Type} (e : String) : P α := fun _ _ => .error e

end PlaceK

open PlaceK

devirt placeFn within LeanVM.Compiler monad LeanVM.Compiler.P
  replace (Bind.bind bindK) (Pure.pure pureK) (Functor.map mapK)
    (MonadState.get getK) (MonadStateOf.get getK) (getThe getK)
    (MonadState.set setK) (MonadStateOf.set setK)
    (modify modifyK) (modifyThe modifyK)
    (MonadState.modifyGet modifyGetK) (MonadStateOf.modifyGet modifyGetK) (modifyGetThe modifyGetK)
    (MonadReader.read readK) (MonadReaderOf.read readK) (readThe readK)
    (MonadExcept.throw throwK) (MonadExceptOf.throw throwK) (throwThe throwK)

kernel_copy placeFn.dv within
    LeanVM.Compiler.advance LeanVM.Compiler.allocTable LeanVM.Compiler.beginStmt
    LeanVM.Compiler.bindRun LeanVM.Compiler.bindTo LeanVM.Compiler.cellAt LeanVM.Compiler.cellOf
    LeanVM.Compiler.constCell LeanVM.Compiler.destBits LeanVM.Compiler.emitDeref
    LeanVM.Compiler.emitOp LeanVM.Compiler.endStmt LeanVM.Compiler.expect LeanVM.Compiler.factor
    LeanVM.Compiler.failP LeanVM.Compiler.flush LeanVM.Compiler.flushN LeanVM.Compiler.fresh
    LeanVM.Compiler.inBlock LeanVM.Compiler.isLazy LeanVM.Compiler.isSelfFp LeanVM.Compiler.joinedAt
    LeanVM.Compiler.loopCount LeanVM.Compiler.matchCells LeanVM.Compiler.materialize
    LeanVM.Compiler.mulCell LeanVM.Compiler.onAlloc LeanVM.Compiler.oneCell LeanVM.Compiler.peek
    LeanVM.Compiler.placeArms LeanVM.Compiler.placeAtom LeanVM.Compiler.placeBlock
    LeanVM.Compiler.placeBody LeanVM.Compiler.placeCall LeanVM.Compiler.placeFn
    LeanVM.Compiler.placeHint LeanVM.Compiler.placeMatch LeanVM.Compiler.placeStmt
    LeanVM.Compiler.pointer LeanVM.Compiler.pooled LeanVM.Compiler.pooledCell LeanVM.Compiler.push
    LeanVM.Compiler.pushHint LeanVM.Compiler.selfFp LeanVM.Compiler.sharedTable
    LeanVM.Compiler.takeHints LeanVM.Compiler.takeRun LeanVM.Compiler.zeroCell
    LeanVM.Compiler.partnerCell LeanVM.Compiler.matPick LeanVM.Compiler.matStart
    LeanVM.Compiler.sorted LeanVM.Compiler.consecutiveFrom LeanVM.Compiler.nextConsts
    LeanVM.Compiler.isCallee LeanVM.Compiler.smallLog LeanVM.Compiler.eqPartner
    LeanVM.Compiler.gpowLimbs LeanVM.Compiler.constsOf LeanVM.Compiler.isEmit
    LeanVM.Compiler.isEnter LeanVM.Compiler.isLeave
  unfold PlaceK.bindK PlaceK.pureK PlaceK.mapK PlaceK.getK PlaceK.setK PlaceK.modifyK PlaceK.modifyGetK
    PlaceK.readK PlaceK.throwK
  rebuild LeanVM.Compiler.St LeanVM.Compiler.Scope LeanVM.Compiler.Tables
  lift_lambdas 40

/-- **Placement, for the kernel**: `placeFn` with `P`'s operations, matchers and state updates
written for the kernel. -/
noncomputable abbrev placeFnK : Loops → FMap (Nat × Nat) → Tables → TracedFn →
    Except String (Placed × Tables) :=
  placeFn.dv.kc

theorem placeFnK_eq : placeFnK = placeFn := placeFn.dv.kc_eq.trans placeFn.dv_eq

/-- A placement the kernel checked on `placeFnK` (`kernel_rfl` against a literal) is `placeFn`'s. -/
theorem placeFn_of_K {loops : Loops} {sigs : FMap (Nat × Nat)} {tables : Tables} {tf : TracedFn}
    {r : Except String (Placed × Tables)} (h : placeFnK loops sigs tables tf = r) :
    placeFn loops sigs tables tf = r := placeFnK_eq ▸ h

end

/-- info: 'LeanVM.Compiler.placeFnK_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms placeFnK_eq

end LeanVM.Compiler
