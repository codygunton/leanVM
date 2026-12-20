/-
  LeanVM.Compiler.Kernel.Place

  `placeFn` and the cut walks in a form the kernel evaluates faster, and their equalities with the
  originals.
-/

module

public import LeanVM.Compiler.Cut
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

The same holds for the walks a cut piece checks (`Cut.lean`): `placeHead`, `placeBlockN`,
`placeTail`, `matchPre`, `armsRunN` and `matchPost`. Each check decides the `K` form and rewrites
by its equation (`placeHeadK_eq : placeHeadK = placeHead`, …). All are copied by one `devirt` and
one `kernel_copy`, so they share the copies of the functions they call.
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

devirt placeFn placeHead placeBlockN placeTail matchPre armsRunN matchPost
  within LeanVM.Compiler monad LeanVM.Compiler.P
  replace (Bind.bind bindK) (Pure.pure pureK) (Functor.map mapK)
    (MonadState.get getK) (MonadStateOf.get getK) (getThe getK)
    (MonadState.set setK) (MonadStateOf.set setK)
    (modify modifyK) (modifyThe modifyK)
    (MonadState.modifyGet modifyGetK) (MonadStateOf.modifyGet modifyGetK) (modifyGetThe modifyGetK)
    (MonadReader.read readK) (MonadReaderOf.read readK) (readThe readK)
    (MonadExcept.throw throwK) (MonadExceptOf.throw throwK) (throwThe throwK)

kernel_copy placeFn.dv placeHead.dv placeBlockN.dv placeTail.dv matchPre.dv armsRunN.dv matchPost.dv within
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
    LeanVM.Compiler.placeHead LeanVM.Compiler.placeBlockN LeanVM.Compiler.placeTail
    LeanVM.Compiler.placeParams LeanVM.Compiler.matchPre LeanVM.Compiler.matchHeadOf
    LeanVM.Compiler.matchTail LeanVM.Compiler.armStep LeanVM.Compiler.armsRun
    LeanVM.Compiler.armsRunN LeanVM.Compiler.matchPost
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

/-- `placeHead`, for the kernel. -/
noncomputable abbrev placeHeadK : TracedFn → Nat → P Unit := placeHead.dv.kc
theorem placeHeadK_eq : placeHeadK = placeHead := placeHead.dv.kc_eq.trans placeHead.dv_eq

/-- `placeBlockN`, for the kernel. -/
noncomputable abbrev placeBlockNK : List Stmt → Nat → P Unit := placeBlockN.dv.kc
theorem placeBlockNK_eq : placeBlockNK = placeBlockN := placeBlockN.dv.kc_eq.trans placeBlockN.dv_eq

/-- `placeTail`, for the kernel. -/
noncomputable abbrev placeTailK : TracedFn → Nat → P Unit := placeTail.dv.kc
theorem placeTailK_eq : placeTailK = placeTail := placeTail.dv.kc_eq.trans placeTail.dv_eq

/-- `matchPre`, for the kernel. -/
noncomputable abbrev matchPreK : V → Nat → List Stmt → P MatchHead := matchPre.dv.kc
theorem matchPreK_eq : matchPreK = matchPre := matchPre.dv.kc_eq.trans matchPre.dv_eq

/-- `armsRunN`, for the kernel. -/
noncomputable abbrev armsRunNK :
    List (List Stmt) → Nat → Nat → Cell → ArmExit → Nat → P (List (List PStmt) × Cell) :=
  armsRunN.dv.kc
theorem armsRunNK_eq : armsRunNK = armsRunN := armsRunN.dv.kc_eq.trans armsRunN.dv_eq

/-- `matchPost`, for the kernel. -/
noncomputable abbrev matchPostK : MatchHead → List (List PStmt) → Cell → P Unit := matchPost.dv.kc
theorem matchPostK_eq : matchPostK = matchPost := matchPost.dv.kc_eq.trans matchPost.dv_eq

end

/-- info: 'LeanVM.Compiler.placeFnK_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms placeFnK_eq

/-- info: 'LeanVM.Compiler.placeHeadK_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms placeHeadK_eq

end LeanVM.Compiler
