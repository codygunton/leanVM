module

public import ProverAsm.Bus.X64.Products.RL.B.Cuts
public import ProverAsm.Bus.X64.Products.RL.Step

/-!
# `RL`'s scalar message (part b): the check of a walk's leaves

A walk from a cut of tree `k` (`RL.B.turn k`) ends at a cut of `tgts k`, at a call returning to a
cut of it, or at a panic (`panics`) or an overflow (`ovfs`). `walkOk k A Bs` checks every leaf:
`Products.leafOk` (the edge or the call's edge, the callee `callee k`), `RL.leafLims` (the ghosts
keep the base ones, the ranges `limsE`'s, the heap regions `heap`), and at a panic or an overflow
RSP the local area's base (`stopRsp`).

`callee k n` is what the step lemmas assume of the call returning to `n` (its contract): the result
in RAX when the cut there names RAX; `posix_memalign`'s block at 1472 (6658); the closure's message
at 1472, 96 bytes (6692); the `Pool` for `lock_contended` (7120, 7137) and `drain` (6830).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The register result: RAX, when `B` names it as a ghost. -/
def resOf (B : Cut2) : List (Reg64 × Nat) :=
  match B.regs.lookup .rax with
  | some (.var j) => [(.rax, j)]
  | _ => []

/-- The call returning to `n` in tree `k`: its results and the ranges it writes. -/
def callee (k n : Nat) : Callee :=
  { res := resOf (cutAt k n)
    resM := if n == 6658 then [(8, 1472, 1158)]
      else if n == 6692 then (List.range 12).map fun j => (8, 1472 + 8 * j, 1146 + j)
      else []
    clim := if n == 6658 then [(8, 1472, 1480)]
      else if n == 6692 then [(8, 1472, 1568)]
      else if n == 7120 || n == 7137 || n == 6830 then [(own 1, 0, 640)]
      else [] }

/-- The regions whose bytes the caller shows in the heap part: the cuts' own regions (the new
blocks, the `Pool`, the sleeper's thread). -/
def heap : List Nat := [own 1, own 2, own 3]

/-- At a stop but a cut of `Bs`, RSP the local area's base. -/
def stopRsp (Bs : List Cut2) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => (Bs.find? (·.i == n)).isSome || l.S.reg .rsp == some (.ptr 8 0)
  | _ => true

/-- A leaf of tree `k` from `A`. -/
def leafOk (k : Nat) (A : Cut2) (Bs : List Cut2) (l : Leaf) : Bool :=
  Products.leafOk (callee k) (panics ++ ovfs) A Bs l && leafLims (callee k) A Bs heap l && stopRsp Bs l

/-- A walk of tree `k` from `A` whose every leaf is `leafOk`. -/
def walkOk (k : Nat) (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all (leafOk k A Bs)
  | none => false

variable {k : Nat} {A : Cut2} {Bs : List Cut2} {lv : List Leaf}

/-- The parts of `walkOk`. -/
theorem walkOk_parts (h : walkOk k A Bs (some lv) = true) :
    Products.walkOk (callee k) (panics ++ ovfs) A Bs (some lv) = true ∧
      limsOk (callee k) A Bs heap (some lv) = true := by
  have h' := List.all_eq_true.mp h
  refine ⟨List.all_eq_true.mpr fun l hl => ?_, List.all_eq_true.mpr fun l hl => ?_⟩ <;>
  · have := h' l hl
    simp only [leafOk, Bool.and_eq_true] at this
    first | exact this.1.1 | exact this.1.2

/-- **A leaf at no cut**: of a `walkOk` walk, at a panic or an overflow, RSP the local area's base. -/
theorem walkOk_stop (h : walkOk k A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {n : Nat}
    (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none) :
    (n ∈ panics ∨ n ∈ ovfs) ∧ l.S.reg .rsp = some (.ptr 8 0) := by
  refine ⟨List.mem_append.mp (Products.walkOk_stop (walkOk_parts h).1 hl hs hB), ?_⟩
  have h' := List.all_eq_true.mp h l hl
  simp only [leafOk, stopRsp, hs, hB, Bool.and_eq_true, Option.isSome_none, Bool.false_or,
    beq_iff_eq] at h'
  exact h'.2

end

end ProverAsm.Bus.X64.Products.RL.B
