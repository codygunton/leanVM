module

public import ProverAsm.Runtime.X64.LayoutShards
public meta import ProverAsm.Runtime.X64.LayoutShards
public meta import Lean.Elab.Command

/-!
# The generator of a layout's certificate

A layout comes in as values: functions (their index in a list of functions, address, sizes), tables and further sections.
`emitData` adds the literals: the sections in blocks, the trees, the rows, and each part's statement. `prove` adds a
statement's theorem by the kernel's evaluation. Nothing here has trust: the kernel checks each theorem, and a wrong
literal only makes one fail.
-/

namespace ProverAsm.Runtime.X64.Gen

open Lean Meta Elab NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64

public meta section

instance : Inhabited KTree := ⟨.tip⟩

/-- A balanced search tree of the sorted entries from `lo` to `hi`. -/
partial def build (a : Array (Nat × Nat × Nat)) (lo hi : Nat) : KTree :=
  if lo ≥ hi then .tip else
    let m := (lo + hi) / 2
    let (k, i, v) := a[m]!
    .node k i v (build a lo m) (build a (m + 1) hi)

/-- The tree that stands for the list. -/
def treeOf (es : List (Nat × Nat)) : KTree :=
  let a := (es.mapIdx fun i e ↦ (e.1, i, e.2)).toArray.qsort fun x y ↦ x.1 < y.1
  build a 0 a.size

/-! ## Values as terms -/

def natE (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
partial def treeE : KTree → Expr
  | .tip => mkConst ``KTree.tip
  | .node k i a l r => mkApp5 (mkConst ``KTree.node) (natE k) (natE i) (natE a) (treeE l) (treeE r)
def prodT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b
def prodE (ta tb a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) ta tb a b
def pairE (e : Nat × Nat) : Expr := prodE natT natT (natE e.1) (natE e.2)
def listE (t : Expr) (es : List Expr) : Expr :=
  es.foldr (fun a b ↦ mkApp3 (mkConst ``List.cons [0]) t a b) (mkApp (mkConst ``List.nil [0]) t)
def natsE (l : List Nat) : Expr := listE natT (l.map natE)
def rowE (r : Row) : Expr :=
  mkApp4 (mkConst ``Row.mk) (natE r.va) (natE r.len)
    (match r.head with
      | some k => mkApp2 (mkConst ``Option.some [0]) natT (natE k)
      | none => mkApp (mkConst ``Option.none [0]) natT) (listE (prodT natT natT) (r.labels.map pairE))
def u8T : Expr := mkConst ``UInt8
def bytesT : Expr := mkApp (mkConst ``List [0]) u8T
def bytesE (l : List UInt8) : Expr := listE u8T (l.map fun x ↦ mkApp (mkConst ``UInt8.ofNat) (natE x.toNat))
def strT : Expr := mkConst ``String
def iT : Expr := mkConst ``Instr
def cT : Expr := mkConst ``ConstExpr
def secT : Expr := mkApp2 (mkConst ``FlatSec) iT cT

/-- A data section's directive: a label, a gap, or a word of a slot. -/
def dirE : Directive → MetaM Expr
  | .label l => return mkApp3 (mkConst ``Kraken.Directive.label) iT cT (mkStrLit l)
  | .nops n => return mkApp3 (mkConst ``Kraken.Directive.nops) iT cT (natE n)
  | .word n (.label l) =>
    return mkApp4 (mkConst ``Kraken.Directive.word) iT cT (natE n) (mkApp (mkConst ``ConstExpr.label) (mkStrLit l))
  | _ => throwError "a further section with a directive that is no label, gap or slot"

def secE (s : FlatSec Instr ConstExpr) : MetaM Expr := do
  return mkApp6 (mkConst ``FlatSec.mk) iT cT (natE s.vaddr) (listE (mkApp2 (mkConst ``Kraken.Directive) iT cT) (← s.prog.mapM dirE))
    (natsE s.dirSizes) (natE s.byteLen)

def tabT : Expr := prodT (prodT strT bytesT) natT
def tabE (t : TabAt) : Expr := prodE (prodT strT bytesT) natT (prodE strT bytesT (mkStrLit t.1.1) (bytesE t.1.2)) (natE t.2)

/-! ## Declarations -/

def defn (n : Name) (ty v : Expr) : MetaM Expr := do
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })
  return mkConst n

/-- The theorem `n : st`, where `st` is a constant whose value is `b = true`, by the kernel's evaluation of `b`; and its
time in milliseconds. -/
def prove (n st : Name) : MetaM Nat := do
  let some v := (← getConstInfo st).value? | throwError "{st} has no value"
  let decl := Declaration.thmDecl
    { name := n, levelParams := [], type := v, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true) }
  let t0 ← IO.monoMsNow
  let opts ← getOptions
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok env =>
    setEnv env
    return (← IO.monoMsNow) - t0
  | .error ex => throwError "{n}: {ex.toMessageData opts}"

/-- A statement `b = true` as a constant. -/
def stmt (n : Name) (b : Expr) : MetaM Unit := do
  discard <| defn n (mkSort 0) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true))

/-- The list in blocks of at most `k`. -/
partial def blocks {α : Type} (k : Nat) (l : List α) : List (List α) :=
  if l.isEmpty then [] else l.take k :: blocks k (l.drop k)

/-- The list in blocks of the weight `k` at most, or of one element. The kernel keeps what it has evaluated until a
theorem ends, so its memory grows with the weight. -/
def blocksBy {α : Type} (w : α → Nat) (k : Nat) (l : List α) : List (List α) :=
  let (b, _, bs) := l.foldl (fun (b, n, bs) a ↦
    if b.isEmpty || n + w a ≤ k then (a :: b, n + w a, bs) else ([a], w a, b.reverse :: bs)) (([] : List α), 0, [])
  (if b.isEmpty then bs else b.reverse :: bs).reverse

/-- What `emitData` has made: the number of blocks of functions, tables and further sections. -/
structure Made where
  fs : Nat
  ts : Nat
  xs : Nat

/-- The sum of the numbers, given in reverse, as `Part.append` makes it. -/
def sumE : List Expr → Expr
  | [] => natE 0
  | d :: ds => ds.foldl (fun acc x ↦ mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) natT natT natT
      (mkApp2 (mkConst ``instHAdd [0]) natT (mkConst ``instAddNat)) x acc) d

/-- The lists, given in reverse, one after the other. -/
def appE (t : Expr) : List Expr → Expr
  | [] => listE t []
  | r :: l => l.foldl (fun acc x ↦ mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (lstT t) (lstT t) (lstT t)
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) (lstT t) (mkApp (mkConst ``List.instAppend [0]) t)) x acc) r
where lstT (t : Expr) : Expr := mkApp (mkConst ``List [0]) t

/-- The function with the index `i` of the list `fns`, as the term of its entry. -/
def fnE (fns : Expr) (i va : Nat) (szs : List Nat) : MetaM Expr := do
  let entT := prodT strT (mkConst ``Program)
  let d := prodE strT (mkConst ``Program) (mkStrLit "") (mkApp (mkConst ``List.nil [0]) (mkConst ``Directive))
  let e ← whnf (mkApp4 (mkConst ``List.getD [0]) entT fns (natE i) d)
  unless e.isAppOfArity ``Prod.mk 4 do throwError "the function {i} is no pair"
  let nT := mkApp (mkConst ``List [0]) natT
  return prodE entT (prodT natT nT) e (prodE natT nT (natE va) (natsE szs))

/-- **The literals of a layout**, under the name `ns`:

- `F0`, …, `T0`, …, `X0`, …: the blocks of functions (`kf` instructions each), tables (`kt`) and further sections (`kx`);
- `S`, `A`, `T`, `H`, `O`, `U`, `F`: the trees; `R0`, … the rows of each block of data;
- `part0`, …: the statements of the parts, in order; `last`; `rows0`, …; `trees`, `coverI`, `coverJ`, `groups`, `small`. -/
def emitData (ns : Name) (fnsE : Expr) (fns : List (String × Program)) (fs : List (Nat × Nat × List Nat)) (ts : List TabAt)
    (X : List (FlatSec Instr ConstExpr)) (imgI imgJ : Name) (I : ProverAsm.Contract.Prove.EntryImage.Image)
    (kf kt kx : Nat) : MetaM Made := do
  let fv : List FnAt := fs.filterMap fun f ↦ (fns[f.1]?).map (·, f.2)
  let fnT := prodT (prodT strT (mkConst ``Program)) (prodT natT (mkApp (mkConst ``List [0]) natT))
  let lT := fun t ↦ mkApp (mkConst ``List [0]) t
  let mapE := fun (t : Expr) (f : Name) (l : Expr) ↦ mkApp4 (mkConst ``List.map [0, 0]) t secT (mkConst f) l
  let fb := blocksBy (fun f ↦ f.2.2.length) kf fs
  let tb := blocks kt ts
  let xb := blocks kx X
  let mut secB : List (Expr × List (FlatSec Instr ConstExpr)) := []
  for (b, k) in fb.zipIdx do
    let c ← defn (ns ++ .mkSimple s!"F{k}") (lT fnT) (listE fnT (← b.mapM fun f ↦ fnE fnsE f.1 f.2.1 f.2.2))
    secB := (mapE fnT ``fnSec c, (b.filterMap fun f ↦ (fns[f.1]?).map fun e ↦ fnSec (e, f.2))) :: secB
  let mut rowB : List (Expr × List (FlatSec Instr ConstExpr)) := []
  for (b, k) in tb.zipIdx do
    let c ← defn (ns ++ .mkSimple s!"T{k}") (lT tabT) (listE tabT (b.map tabE))
    rowB := (mapE tabT ``tabSec c, b.map tabSec) :: rowB
  for (b, k) in xb.zipIdx do
    let c ← defn (ns ++ .mkSimple s!"X{k}") (lT secT) (listE secT (← b.mapM secE))
    rowB := (c, b) :: rowB
  let names := fun (c : String) (l : Nat) ↦ ((List.range l).map fun k ↦ mkConst (ns ++ .mkSimple s!"{c}{k}")).reverse
  discard <| defn (ns ++ `fs) (lT fnT) (appE fnT (names "F" fb.length))
  discard <| defn (ns ++ `ts) (lT tabT) (appE tabT (names "T" tb.length))
  discard <| defn (ns ++ `X) (lT secT) (appE secT (names "X" xb.length))
  let parts := secB.reverse ++ rowB.reverse
  let all := fv.map fnSec ++ (ts.map tabSec ++ X)
  let tab := codeTab all
  let kT := mkConst ``KTree
  let sT ← defn (ns ++ `S) kT (treeE (treeOf (secKeys 0 all)))
  let aT ← defn (ns ++ `A) kT (treeE (treeOf tab))
  let mut i := 0
  let mut j := 0
  let mut ds : List Expr := []
  for ((e, v), k) in parts.zipIdx do
    let i' := i + v.length
    let j' := j + (codeTab v).length
    let d := dirCount v
    stmt (ns ++ .mkSimple s!"part{k}") (mkAppN (mkConst ``shardOk) #[sT, aT, e, natE i, natE i', natE j, natE j', natE d])
    i := i'; j := j'; ds := natE d :: ds
  stmt (ns ++ `last) (mkApp5 (mkConst ``lastOk) sT aT (natE i) (natE j) (sumE ds))
  -- the linked addresses
  let rows := (ts.map tabSec ++ X).map rowOf
  let rowT := mkConst ``Row
  let mut rs : List Expr := []
  for ((e, v), k) in rowB.reverse.zipIdx do
    let r ← defn (ns ++ .mkSimple s!"R{k}") (lT rowT) (listE rowT (v.map (rowE ∘ rowOf)))
    stmt (ns ++ .mkSimple s!"rows{k}") (mkApp2 (mkConst ``rowsOk) e r)
    rs := r :: rs
  let rowsE ← defn (ns ++ `rows) (lT rowT) (appE rowT rs)
  let keyT := fun ks ↦ treeOf ((List.eraseDups ks).map (·, 0))
  let O := keyT (rgKeys (otherRg I))
  let tT ← defn (ns ++ `T) kT (treeE (treeOf (labelRows rows)))
  let hT ← defn (ns ++ `H) kT (treeE (treeOf (headRows rows)))
  let oT ← defn (ns ++ `O) kT (treeE O)
  let uT ← defn (ns ++ `U) kT (treeE (keyT (rgKeys (tlsRg I))))
  let fT ← defn (ns ++ `F) kT (treeE (treeOf (freeRows O rows)))
  let iE := mkConst imgI
  let jE := mkConst imgJ
  stmt (ns ++ `trees) (mkAppN (mkConst ``treesOk) #[tT, hT, oT, uT, fT, rowsE, iE])
  let cov ← mkAppM ``coverT #[tT, fT]
  stmt (ns ++ `coverI) (← mkAppM ``List.all #[← mkAppM ``roRg #[iE], cov])
  stmt (ns ++ `coverJ) (← mkAppM ``List.all #[← mkAppM ``roRg #[jE], cov])
  stmt (ns ++ `groups) (← mkAppM ``List.all #[← mkAppM ``ProverAsm.Contract.Prove.EntryImage.Image.groups #[iE],
    ← mkAppM ``groupA #[← mkAppM ``KTree.addr #[tT]]])
  stmt (ns ++ `small) (mkAppN (mkConst ``smallFast) #[tT, hT, uT, rowsE, iE, jE])
  return ⟨fb.length, tb.length, xb.length⟩

/-- Proves the statements `names` of `ns`, each as `name_ok`, and reports the times. -/
def proveAll (ns : Name) (names : List String) : Command.CommandElabM Unit := do
  for s in names do
    let t ← Command.liftTermElabM <| Core.withCurrHeartbeats <| prove (ns ++ .mkSimple (s ++ "_ok")) (ns ++ .mkSimple s)
    logInfo m!"{s}: {t} ms"

/-- The numbers of the blocks under the name `ns`. -/
def madeOf (env : Environment) (ns : Name) : Made :=
  let n := fun c ↦ ((List.range 100000).takeWhile fun k ↦ env.contains (ns ++ .mkSimple s!"{c}{k}")).length
  ⟨n "F", n "T", n "X"⟩

/-- **The join**: `ns.structural`, `structuralOkExt` of the layout, and `ns.linked`, `linkedOk` for the two images. -/
def join (ns : Name) (imgI imgJ : Ident) : Command.CommandElabM Unit := do
  let m := madeOf (← getEnv) ns
  let id := fun (s : String) ↦ mkIdent (ns ++ .mkSimple s)
  let ok := fun (s : String) ↦ id (s ++ "_ok")
  let fs := id "fs"
  let ts := id "ts"
  let X := id "X"
  let ps ← (List.range (m.fs + m.ts + m.xs)).mapM fun k ↦ `(part_of_ok $(ok s!"part{k}"))
  let rs ← (List.range (m.ts + m.xs)).mapM fun k ↦ `(rows_of_ok $(ok s!"rows{k}"))
  let some p ← fold ps fun a b ↦ `(Part.append $a $b) | throwError "no part"
  let some r ← fold rs fun a b ↦ `(rows_append $a $b) | throwError "no rows"
  Command.elabCommand <| ← `(theorem $(id "structural") : (layOf $fs $ts).structuralOkExt (specOf $fs $ts) $X = true := by
    refine structural_of_parts ?_ $(ok "last")
    simpa only [$fs:ident, $ts:ident, $X:ident, List.map_append, List.append_assoc] using $p)
  Command.elabCommand <| ← `(theorem $(id "linked") :
      linkedOk (dataSecs (specOf $fs $ts) (layOf $fs $ts) $X) $imgI $imgJ = true := by
    refine linked_of_parts ?_ $(ok "trees") $(ok "coverI") $(ok "coverJ") $(ok "groups") $(ok "small")
    have h := $r
    simpa only [$ts:ident, $X:ident, $(id "rows"):ident, List.map_append, List.append_assoc] using h)
where
  fold : List Term → (Term → Term → Command.CommandElabM Term) → Command.CommandElabM (Option Term)
    | [], _ => return none
    | [a], _ => return some a
    | a :: l, f => do
      let some b ← fold l f | return none
      return some (← f a b)

end

end ProverAsm.Runtime.X64.Gen
