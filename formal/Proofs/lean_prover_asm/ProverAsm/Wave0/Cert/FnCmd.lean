import ProverAsm.Wave0.Cert.Fn
import ProverAsm.Wave0.Cert.Image

/-!
# The command that writes one function's certificates

`#fn i code va szs refs`: the theorem `FnG.fn_i : FnCert …` for the function `code` at `va`, in pieces of `pieceDirs`
directives. The command computes the offsets, the labels' keys and the search tree of `refs` by execution; the kernel
checks each piece, for all lookups `gL`, `gA`, `gX` outside `refs`. So a certificate depends on the image's bytes, the
function's code and `refs` alone: not on `proverExtern`, not on the table lists, not on another function.
-/

namespace Wave0.Cert

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64

/-- What the function at `va` is checked under. -/
noncomputable abbrev ctxOf (va len : Nat) (refs : KTree) (gL : Label → Option Nat) (gA : Label → Bool)
    (gX : Label → Option Nat) : Ctx :=
  ⟨win imgTree va len, fun off => win imgTree (va + off) 12, va, ovL refs gL, ovA refs gA, ovX refs gX⟩

/-- **A function's certificate**: the four walks pass on the image's bytes at `va`, whatever the lookups say outside
`refs`, and find the labels `ls`. -/
def FnCert (va len : Nat) (prog : Program) (szs : List Nat) (refs : KTree) (ls : List (Nat × Nat)) (dirs : Nat) : Prop :=
  lenOk prog dirs = true ∧ ∀ (gL : Label → Option Nat) (gA : Label → Bool) (gX : Label → Option Nat) (s : ByteArray)
    (q : Nat → Bool), Rd.of s = win imgTree va len → (∀ off, Nat.ble (off + 12) len = true →
      P.x64RelaxedTlsAt (win imgTree (va + off) 12) 0 = true → q (va + off) = true) →
    FnOk (ctxOf va len refs gL gA gX) s q prog szs ls

def natE (n : Nat) : Expr := mkRawNatLit n

def pairE (p : Nat × Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (natE p.1) (natE p.2)

def listE (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x e => mkApp3 (mkConst ``List.cons [0]) ty x e) (mkApp (mkConst ``List.nil [0]) ty)

def natPairT : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)

def pairsE (xs : List (Nat × Nat)) : Expr := listE natPairT (xs.map pairE)

partial def ktree (xs : Array (Nat × Nat × Nat)) (lo hi : Nat) : Expr :=
  if hi ≤ lo then mkConst ``KTree.tip else
    let m := (lo + hi) / 2
    let (k, i, a) := xs[m]!
    mkApp5 (mkConst ``KTree.node) (natE k) (natE i) (natE a) (ktree xs lo m) (ktree xs (m + 1) hi)

/-- The balanced search tree of the entries `(key, i, a)`. -/
def treeE (xs : List (Nat × Nat × Nat)) : MetaM Expr := do
  let ys := xs.toArray.qsort fun a b => a.1 < b.1
  for i in List.range (ys.size - 1) do
    if ys[i]!.1 == ys[i + 1]!.1 then throwError "two entries of one key"
  return ktree ys 0 ys.size

def declare (n : Name) (ty v : Expr) : TermElabM Unit :=
  addDecl (.defnDecl (mkDefinitionValEx (`Wave0.Cert ++ n) [] ty v .abbrev .safe [`Wave0.Cert ++ n]))

def pieceDirs : Nat := 250

unsafe def evalProgU (n : Name) : TermElabM Program := evalConst Program n
@[implemented_by evalProgU] opaque evalProg (n : Name) : TermElabM Program
unsafe def evalNatsU (n : Name) : TermElabM (List Nat) := evalConst (List Nat) n
@[implemented_by evalNatsU] opaque evalNats (n : Name) : TermElabM (List Nat)

syntax refT := "(" str num num ")"

elab "#fn " i:num c:ident va:num szs:ident "[" refs:refT,* "]" : command => do
  let nm := fun (s : String) => Name.mkSimple s!"{s}_{i.getNat}"
  let mk := fun (s : String) => mkIdent (`FnG ++ nm s)
  let cn ← liftTermElabM (realizeGlobalConstNoOverload c)
  let sn ← liftTermElabM (realizeGlobalConstNoOverload szs)
  let prog ← liftTermElabM (evalProg cn)
  let sizes ← liftTermElabM (evalNats sn)
  let a := va.getNat
  let len := sizes.sum
  let rs ← refs.getElems.toList.mapM fun r => match r with
    | `(refT| ($l:str $k:num $v:num)) => pure (labelKey l.getString, k.getNat, v.getNat)
    | _ => throwError "refs"
  let q (k : Nat) : TSyntax `term := quote k
  let t0 ← IO.monoMsNow
  liftTermElabM do declare (`FnG ++ nm "refs") (mkConst ``KTree) (← treeE rs)
  let mut d : Nat := 0
  let mut off : Nat := 0
  let mut done : Nat := 0
  let mut run ← `(Reach.zero)
  let mut all ← `(([] : List (Nat × Nat)))
  let mut szAll ← `(([] : List Nat))
  let mut k : Nat := 0
  let mut ker : Nat := 0
  while d < prog.length do
    let ds := (prog.drop d).take pieceDirs
    let mut o := off
    let mut ls : List (Nat × Nat) := []
    let mut rest := sizes.drop done
    let mut used := 0
    for x in ds do
      match x with
      | .label l => ls := (labelKey l, a + o) :: ls
      | _ =>
        o := o + rest.headD 0
        rest := rest.tail
        used := used + 1
    let ln := `FnG ++ Name.mkSimple s!"l_{i.getNat}_{k}"
    liftTermElabM do declare ln (mkApp (mkConst ``List [0]) natPairT) (pairsE ls.reverse)
    let sz ← `(List.take $(q used) (List.drop $(q done) $szs))
    let pn := `FnG ++ Name.mkSimple s!"p_{i.getNat}_{k}"
    let ty ← `(∀ (gL : Label → Option Nat) (gA : Label → Bool) (gX : Label → Option Nat),
      pieceG (win imgTree $(q a) $(q len)) (fun off => win imgTree ($(q a) + off) 12) $(q a) (ovL $(mk "refs") gL)
        (ovA $(mk "refs") gA) (ovX $(mk "refs") gX) $c $(q d) $(q ds.length) $(q off) $(q o) $sz $(mkIdent ln) = true)
    ker := ker + (← liftTermElabM do
      let e ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      kernelRefl (`Wave0.Cert ++ pn) (← instantiateMVars e))
    run ← `(Reach.step (c := ctxOf $(q a) $(q len) $(mk "refs") gL gA gX) hr hq $run ($(mkIdent pn) gL gA gX) (rfl : $(q d) + $(q ds.length) = $(q (d + ds.length))))
    all ← `($all ++ $(mkIdent ln))
    szAll ← `($szAll ++ $sz)
    d := d + ds.length
    off := o
    done := done + used
    k := k + 1
  liftTermElabM do
    let _ ← kernelRefl (`Wave0.Cert.FnG ++ nm "len") (← mkEq (← elabBool (← `(lenOk $c $(q d)))) (mkConst ``true))
    let _ ← kernelRefl (`Wave0.Cert.FnG ++ nm "szs") (← mkEq (← elabBool (← `(natsEq $szAll $szs))) (mkConst ``true))
  elabCommand (← `(theorem $(mk "fn") : FnCert $(q a) $(q len) $c $szs $(mk "refs") $all $(q d) :=
    ⟨$(mk "len"), fun gL gA gX s q hr hq =>
      Reach.done (c := ctxOf $(q a) $(q len) $(mk "refs") gL gA gX) $run $(mk "len") (congrArg Rd.size hr).symm $(mk "szs")⟩))
  logInfo m!"function {i.getNat}: {d} directives in {k} pieces, kernel {ker} ms, all {(← IO.monoMsNow) - t0} ms"

end Wave0.Cert
