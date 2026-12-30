import ProverAsm.Wave0.Cert.Tabs

/-!
# The pinned table lists as numbers (depends on the pinned lists)

An execution computes the literals from the pinned spec and the layout: `labels0`, the tree of all 24,005 labels; the key,
address and length of each table; the keys of `tableAlign`'s lists. `Tabs*.lean` certify each.
-/

namespace Wave0.Cert

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

def natT : Expr := mkConst ``Nat
def tripT : Expr := mkApp2 (mkConst ``Prod [0, 0]) natT natPairT
def tripE (t : Nat × Nat × Nat) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) natT natPairT (natE t.1) (pairE t.2)
def listT (t : Expr) : Expr := mkApp (mkConst ``List [0]) t

/-- The stub of `_Unwind_Resume`. -/
def plt0 : List (Label × Nat) := [(x64PltLabel "_Unwind_Resume", 45200)]

def spec0 : X64ElfSpec := pinnedSpec

-- the argument of `proverRodata`'s `eraseDups`, and the three lists of `tableAlign`
run_cmd liftTermElabM do
  let some v := (← getConstInfo ``proverRodata).value? | throwError "proverRodata"
  unless v.isAppOf ``List.eraseDups do throwError "proverRodata is no eraseDups"
  declare `roRaw (listT (← whnfR (← inferType v)).getAppArgs[0]!) v.appArg!
  let some v := (← getConstInfo ``tableAlign).value? | throwError "tableAlign"
  let mut e := v.bindingBody!
  for k in [32, 16, 8] do
    unless e.isAppOf ``ite do throwError "tableAlign's form"
    let c := e.getAppArgs[1]!
    unless c.isAppOfArity ``Membership.mem 5 do throwError "tableAlign's test"
    let l := c.getAppArgs[3]!
    if l.hasLooseBVars then throwError "tableAlign's list"
    declare (Name.mkSimple s!"align{k}") (listT (mkConst ``Kraken.Label)) l
    e := e.getAppArgs[4]!

unsafe def evalNamesU (v : Expr) : TermElabM (List Label) := do
  let ro ← evalExpr (List (Label × List UInt8)) (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Kraken.Label)
    (mkApp (mkConst ``List [0]) (mkConst ``UInt8)))) v
  return ro.map (·.1)
@[implemented_by evalNamesU] opaque evalNames (v : Expr) : TermElabM (List Label)

unsafe def evalLabelsU (v : Expr) : TermElabM (List Label) := evalExpr (List Label) (listT (mkConst ``Kraken.Label)) v
@[implemented_by evalLabelsU] opaque evalLabels (v : Expr) : TermElabM (List Label)

def valueOf (n : Name) : TermElabM Expr := do
  let some v := (← getConstInfo (`Wave0.Cert ++ n)).value? | throwError "{n}"
  return v

/-- All sections, in the checker's order: address and length. -/
def rawRun : List (Nat × Nat) :=
  let ks := (spec0.rodataSecs.zip rodata0).map tabKey
  ((spec0.codeFns.zip code0).zip sizes0).map (fun x => (x.1.2, x.2.foldl (· + ·) 0)) ++ foldF ks 0 ks ++
    got0.map (fun x => (x.2, 8)) ++ (spec0.relroSecs.zip relro0).map (fun x => (x.2, sizeOf x.1.2)) ++
    (spec0.dataSecs.zip data0).map (fun x => (x.2, sizeOf x.1.2)) ++ dtpoff0.map (fun x => (x.2, 0))

run_cmd liftTermElabM do
  -- which entries of the lists' concatenation `eraseDups` keeps
  let raw ← evalNames (← valueOf `roRaw)
  let ms := (raw.foldl (fun (r : List Bool × List Label) l => if r.2.contains l then (false :: r.1, r.2) else (true :: r.1, l :: r.2))
    ([], [])).1.reverse
  declare `roMarks (listT (mkConst ``Bool)) (listE (mkConst ``Bool) (ms.map fun b => mkConst (if b then ``true else ``false)))
  logInfo m!"proverRodata: {raw.length} entries, {(ms.filter id).length} kept"
  let trip (l : Label) (a n : Nat) := (labelKey l, a, n)
  let ro := spec0.rodataSecs.zip rodata0
  declare `roLit (listT tripT) (listE tripT (ro.map fun x => tripE (trip x.1.1 x.2 x.1.2.length)))
  declare `relLit (listT tripT) (listE tripT ((spec0.relroSecs.zip relro0).map fun x => tripE (trip x.1.1 x.2 (sizeOf x.1.2))))
  declare `daLit (listT tripT) (listE tripT ((spec0.dataSecs.zip data0).map fun x => tripE (trip x.1.1 x.2 (sizeOf x.1.2))))
  declare `gotLit (listT natPairT) (pairsE (got0.map fun x => (labelKey (gotLabel x.1), x.2)))
  declare `dtLit (listT natPairT) (pairsE (dtpoff0.map byKey))
  declare `pltLit (listT natPairT) (pairsE (plt0.map byKey))
  for k in [32, 16, 8] do
    let ls ← evalLabels (← valueOf (Name.mkSimple s!"align{k}"))
    declare (Name.mkSimple s!"alignK{k}") (listT natT) (listE natT (ls.map fun l => natE (labelKey l)))
  -- the names of `proverRodata`, by their index
  let tb := (proverRodata.map (·.1)).mapIdx fun i l => (labelKey l, i, 0)
  declare `roTree (mkConst ``KTree) (← treeE tb)
  -- every label, by its index in the label table
  let all := (lay0.labelTable spec0 ++ plt0).mapIdx fun i p => (labelKey p.1, i, p.2)
  declare `labels0 (mkConst ``KTree) (← treeE all)
  logInfo m!"{ro.length} read-only tables, {all.length} labels"
  -- the sorted sections
  let ks := ro.map tabKey
  let runs := foldF ks 0 ks
  declare `runLit (listT natPairT) (pairsE runs)
  let code := ((spec0.codeFns.zip code0).zip sizes0).map fun x => (x.1.2, x.2.foldl (· + ·) 0)
  declare `codeLit (listT natPairT) (pairsE code)

end Wave0.Cert
