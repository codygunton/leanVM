module

public import ProverAsm.Bus.X64.Products.RL.B.Cuts
public import ProverAsm.Bus.X64.Products.BL.Edge
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.Products.Step

/-!
# `RL`'s scalar message (part b): the check of a walk's leaves

A walk from a cut of tree `k` (`RL.B.turn k`) ends at a cut of `tgts k`, at a call (back at the
cut's `ret`), or at a panic (`panics`, not checked here). `walkOk A Bs` checks every leaf at a cut
of `Bs` with `BL.edgeE` (`edgeOk2` under `BL.σOf`'s ghosts), every call with `callE` (`callOk2`
into the cut at `A.ret`, the callee's results and ranges `callSpec`), and that every other `.at`
leaf is at a panic.

`callSpec` is what the step lemmas assume of each callee (its contract): the result in RAX when
the cut after it names RAX, `posix_memalign`'s block at 1472, `fold_and_message_scalar`'s closure's
message at 1472 (96 bytes), the `Pool`'s mutexes for `lock_contended` and `drain`. Like
`BL.σOf`, the search is not trusted: a wrong guess fails `callOk2`.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The `Pool` (own region 1). -/
def poolLim : List (Nat × Nat × Nat) := [(own 1, 0, 640)]

/-- A callee's memory results `(r, off, ghost)` and ranges, by its label (`""` an indirect call). -/
def callSpec (l : Label) : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  if l == "posix_memalign" then ([(8, 1472, 1158)], [(8, 1472, 1480)])
  else if (l.splitOn "fold_and_message_scalar0B9_").length > 1 then
    ((List.range 12).map (fun j => (8, 1472 + 8 * j, 1146 + j)), [(8, 1472, 1568)])
  else if (l.splitOn "lock_contended").length > 1 || (l.splitOn "parallel5drain").length > 1 then ([], poolLim)
  else ([], [])

/-- The register result: RAX, when `B` names it as a ghost. -/
def resOf (B : Cut2) : List (Reg64 × Nat) :=
  match B.regs.lookup .rax with
  | some (.var j) => [(.rax, j)]
  | _ => []

/-- The edge of a call leaf `S` of `A` to `B`, the callee `l`. -/
def callE (l : Label) (A B : Cut2) (S : SState) : Bool :=
  let resM := (callSpec l).1
  let res := resOf B
  let ex := exOf res resM
  -- the leaf's RSP, 8 below the local area's base, would move the base ghosts (`keyOk`)
  let σ := (BL.σOf A B S).filter fun q => !ex.contains q.1 && keyOk q.1
  callOk2 σ res resM A B (BL.pOf σ A B) S (BL.limOf S) (callSpec l).2 []

/-- A leaf from `A`: at a cut of `Bs`, its edge; at another stop, a panic; a call, back at `A.ret`
and its edge to the cut there. -/
def leafOk (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => BL.edgeE A B l.S
    | none => panics.contains n
  | .call lb i => i == A.ret && match Bs.find? (·.i == i) with
    | some B => callE lb A B l.S
    | none => false
  | .callAt _ i => i == A.ret && match Bs.find? (·.i == i) with
    | some B => callE "" A B l.S
    | none => false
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
