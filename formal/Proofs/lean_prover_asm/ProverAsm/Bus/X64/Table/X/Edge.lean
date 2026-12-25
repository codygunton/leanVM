module

public import ProverAsm.Bus.X64.Table.X.Cuts
public import ProverAsm.Bus.X64.Table.WalkOk

/-!
# `X`'s edges: the check of a walk's leaves

A walk from a cut of `X` ends at a cut of `X`, at `M`'s `.LBB336_341` (directive 2351, `exitC`), at
a call returning to a cut (the trampoline, `drain`, the futex wakes: no result the cuts read), at a
refuted stop (`refuted`, each with its condition in `Refute.refTable`) or at the accepted
allocation failure (`stopSites`, decision 14(c)). `walkX A Bs` is
`Table.walkOk` with `X`'s stops, every call returning to `A`'s `ret`.
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The callees: none returns a value a cut reads. -/
def callee : Nat → Callee := fun _ => {}

/-- A walk's calls return to `A`'s `ret`. -/
def retsOk (A : Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call _ n => n == A.ret
    | .callAt _ n => n == A.ret
    | _ => true
  | none => false

/-- A walk of `X` from `A`: its leaves checked (`walkOk`), its calls returning to `A`'s `ret`. -/
def walkX (A : Cut2) (Bs : List Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee (refuted ++ stopSites) A Bs w && retsOk A w

end

end ProverAsm.Bus.X64.Table.X
