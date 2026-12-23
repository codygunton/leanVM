module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.Q.Cuts

/-!
# `gkr::prove_products_with`: `Q`'s edges' side conditions, decided

`edgeQ` and `edgeQK`, the checks `Kit`'s `q_next` and `q_leafEdge` read (both cuts standard,
`stdB`; the edge's ghosts neither base ones nor `PQ`'s, `pqgB`, nor the trees' states', `qK`; its
writes the stack's; no new region; `B`'s own aliases a region's base ghost or carried, `aliasOk`).
Apart from `Kit` so that a walk's module can decide them on its own states (rule 14).
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `PQG` by a check. -/
def pqgB (j : Nat) : Bool :=
  j == 26 || j == taskG || j == 28 || j == 38 || j == 39 || (decide (120 ≤ j) && decide (j < 129)) ||
    j == 201 || (decide (420 ≤ j) && decide (j < 427))

/-- A cut as `cut2` builds it, by a check. -/
def stdB (c : Cut2) : Bool :=
  decide (c.rs.take 24 = baseRs ++ constRs) && decide (c.labels = labs ++ constLabs 10) &&
    decide (c.aliases.head? = some (.ptr 8 (-8), 9, 0)) && decide (c.bounds.take 17 = alignB ++ constAl 10) &&
    decide (c.dirty.head? = some (0, 0, 48))

/-- `B`'s own aliases: each a ghost the base of its region, or one of `A`'s carried by `σ` (its value
and its region `A`'s, as `tsub` and `rmap` rewrite them). -/
def baseAlias (B : Cut2) (q : Sym × Nat × Int) : Bool :=
  match q.1 with
  | .var j => q.2.2 == 0 && (B.rs[q.2.1]?.map (·.1)) == some j
  | _ => false

/-- An alias of `A`'s carried by `σ` to `B`'s alias `q`. -/
def carriedAlias (σ : List (Nat × Sym)) (A B : Cut2) (q : Sym × Nat × Int) : Bool :=
  match tsub σ [] A.toCut B.toCut q.1, rmap σ [] A.toCut B.toCut q.2.1 with
  | some x', some r' => A.aliases.lookup x' == some (r', q.2.2)
  | _, _ => false

/-- `B`'s own aliases: each a ghost the base of its region, or one of `A`'s carried by `σ`. -/
def aliasOk (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  B.aliases.tail.all fun q => baseAlias B q || carriedAlias σ A B q

/-- **The side conditions of a leaf at the next cut**, decided. -/
def edgeQ (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  stdB A && stdB B && KeepsBase σ && σ.all (fun q => !pqgB q.1) && lim.all StackLim &&
    decide (B.rs.length ≤ p) && aliasOk σ A B && (B.bounds.drop 17).isEmpty &&
    A.dirty.tail.all (fun q => StackLim q || q == (24, 0, 1)) && B.dirty.contains (24, 0, 1) &&
    decide (A.rs[24]? = some (taskG, 1)) && decide (B.rs[24]? = some (taskG, 1))

/-- The ghosts of the trees' states (`QTrees`): their values' (218 to 226) and coarsened runs' (680
to 688). A cut's own facts read no others. -/
def qK (j : Nat) : Bool := (decide (218 ≤ j) && decide (j < 227)) || (decide (680 ≤ j) && decide (j < 689))

/-- `edgeQ`, the edge's ghosts none of `qK`'s. -/
def edgeQK (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeQ σ A B p lim && σ.all (fun q => !qK q.1)

end

end ProverAsm.Bus.X64.Products.Q
