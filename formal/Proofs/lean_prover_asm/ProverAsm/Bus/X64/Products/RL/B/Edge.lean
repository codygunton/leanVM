module

public import ProverAsm.Bus.X64.Products.RL.B.Cuts
public import ProverAsm.Bus.X64.Products.BL.Edge

/-!
# `RL`'s scalar message (part b): the check of a walk's leaves

A walk from a cut of tree `k` (`RL.B.turn k`) ends at a cut of `tgts k`, at a call (back at the
cut's `ret`), or at a panic (`panics`, not checked here). `walkOk A Bs` checks every leaf at a cut
of `Bs` with `BL.edgeE` (`edgeOk2` under `BL.σOf`'s ghosts), and that every other `.at` leaf is at
a panic and every call returns to `A.ret`.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A leaf from `A`: at a cut of `Bs`, its edge; at another stop, a panic; a call, back at `A.ret`. -/
def leafOk (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => BL.edgeE A B l.S
    | none => panics.contains n
  | .call _ i => i == A.ret
  | .callAt _ i => i == A.ret
  | _ => false

/-- A walk from `A` whose every leaf is `leafOk`. -/
def walkOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all (leafOk A Bs)
  | none => false

/-- **A leaf's edge**: a leaf of a `walkOk` walk at a cut `B` of `Bs`. -/
theorem walkOk_edge {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : walkOk A Bs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {n : Nat} (hs : l.stop = .at n) {B : Cut2}
    (hB : Bs.find? (·.i == n) = some B) :
    edgeOk2 (BL.σOf A B l.S) A B (BL.pOf (BL.σOf A B l.S) A B) l.S (BL.limOf l.S) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, hs, hB, BL.edgeE] at h'
  exact h'

end

end ProverAsm.Bus.X64.Products.RL.B
