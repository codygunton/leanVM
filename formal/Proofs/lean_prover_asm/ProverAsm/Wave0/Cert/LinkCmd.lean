import ProverAsm.Wave0.Cert.TabsRo
import ProverAsm.Wave0.Cert.Ext1

/-!
# The command that links a group of functions to the whole image (depends on the pinned lists)

`#links g li [i code, …]`: `blk_g : Block … grp_g li lj d`, for the functions `i` whose certificates are imported. Two passes
for each: its `refs` agree with the image's labels and the external names, and its labels are the next entries of the
label table. Both read keys only.
-/

namespace Wave0.Cert

noncomputable section

open Lean Meta Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open Wave0.Host

#kernel_true flat0 : flatK ph0

/-- `Block` for the pinned spec and the image. -/
def Blk (xs : List FnX) (i j d : Nat) : Prop := Block pinnedSpec elf0 imgSize B0 labels0 xt0 xs i j d

theorem blk_nil (i : Nat) : Blk [] i i 0 := Block.nil

theorem blk_cons {x : FnX} {xs : List FnX} {i j k d e : Nat} (h : Blk [x] i j d) (h' : Blk xs j k e) :
    Blk (x :: xs) i k (d + e) := Block.append h h'

theorem blk_one {va len dirs : Nat} (nm : String) {prog : Program} {szs : List Nat} {refs : KTree} {ls : List (Nat × Nat)}
    {i j : Nat} (hc : FnCert va len prog szs refs ls dirs)
    (hl : linkOk labels0 ext0 ph0 imgSize B0 va len szs refs = true) (ht : tableLen labels0 i j ls = true) :
    Blk [(((nm, prog), va), szs)] i j (dirs + 1) :=
  Block.one (fnAll_of img0 flat0 (by decide) ae0_eq xt0_ok hc hl) ht

partial def consLen (e : Expr) : Nat := if e.isAppOfArity ``List.cons 3 then consLen e.appArg! + 1 else 0

syntax fnT := num ident

elab "#links " g:num li:num "[" fs:fnT,* "]" : command => do
  let mut i := li.getNat
  let q (k : Nat) : TSyntax `term := quote k
  let mut items : Array (TSyntax `term) := #[]
  let mut ones : Array (TSyntax `term) := #[]
  for f in fs.getElems do
    let `(fnT| $n:num $c:ident) := f | throwError "function"
    let k := n.getNat
    let nm := fun (s : String) => `FnG ++ Name.mkSimple s!"{s}_{k}"
    let ty ← liftTermElabM do pure (← getConstInfo (`Wave0.Cert ++ nm "fn")).type
    let a := ty.getAppArgs
    let some va := a[0]!.nat? <|> a[0]!.rawNatLit? | throwError "va"
    let some len := a[1]!.nat? <|> a[1]!.rawNatLit? | throwError "len"
    let mut all ← `(([] : List (Nat × Nat)))
    let mut m := 0
    let mut p := 0
    while (← getEnv).contains (`Wave0.Cert.FnG ++ Name.mkSimple s!"l_{k}_{p}") do
      let ln := `FnG ++ Name.mkSimple s!"l_{k}_{p}"
      let some v ← liftTermElabM do pure (← getConstInfo (`Wave0.Cert ++ ln)).value? | throwError "labels"
      m := m + consLen v
      all ← `($all ++ $(mkIdent ln))
      p := p + 1
    let sz := mkIdent (Name.mkSimple s!"sz{k}")
    let refs := mkIdent (nm "refs")
    let l1 := nm "lk"
    let l2 := nm "tl"
    liftTermElabM do
      let t1 ← `(linkOk labels0 ext0 ph0 imgSize B0 $(q va) $(q len) $sz $refs)
      let _ ← kernelRefl (`Wave0.Cert ++ l1) (← mkEq (← elabBool t1) (mkConst ``true))
      let t2 ← `(tableLen labels0 $(q i) $(q (i + m)) $all)
      let _ ← kernelRefl (`Wave0.Cert ++ l2) (← mkEq (← elabBool t2) (mkConst ``true))
    let label := mkIdent (c.getId.getPrefix ++ `entryLabel)
    items := items.push (← `(((($label, $c), $(q va)), $sz)))
    ones := ones.push (← `(blk_one $label $(mkIdent (nm "fn")) $(mkIdent l1) $(mkIdent l2)))
    i := i + m
  let gn := fun (s : String) => mkIdent (Name.mkSimple s!"{s}_{g.getNat}")
  elabCommand (← `(abbrev $(gn "grp") : List FnX := [$items,*]))
  let mut pf ← `(blk_nil $(q i))
  for o in ones.reverse do
    pf ← `(blk_cons $o $pf)
  elabCommand (← `(theorem $(gn "blk") : ∃ d, Nat.ble d 20000 = true ∧ Blk $(gn "grp") $li $(q i) d := ⟨_, by decide, $pf⟩))
  logInfo m!"group {g.getNat}: {fs.getElems.size} functions, labels {li.getNat} to {i}"

end

end Wave0.Cert
