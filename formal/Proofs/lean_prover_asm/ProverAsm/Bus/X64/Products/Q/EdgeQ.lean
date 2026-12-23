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
open ProverAsm.Runtime (poolBytes)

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

/-- **The pool's phase at directive `i` of `Q`**: `1` from `IN_TASK`'s set to `drain`'s return (a
dispatch's lock, publication, wake loop and `drain`'s call), `2` from the join's first write to the
last cut before `IN_TASK`'s clear, `0` elsewhere (between two dispatches). The directives are those
of the two dispatches' sites, `vertical::message`'s (3528 to 3651, 4840 to 4859, 4900 to 4920,
4946 to 5041) and `round_message_scalar`'s (3843 to 3965, 4869 to 4887, 4928 to 4938, 4960 to
5061). -/
def qPhase (i : Nat) : Nat :=
  if (3528 ≤ i ∧ i ≤ 3578) ∨ (3843 ≤ i ∧ i ≤ 3893) ∨ (4840 ≤ i ∧ i ≤ 4859) ∨ (4869 ≤ i ∧ i ≤ 4887) ∨
      (4900 ≤ i ∧ i ≤ 4938) then 1
  else if (3581 ≤ i ∧ i ≤ 3651) ∨ (3895 ≤ i ∧ i ≤ 3965) ∨ (4946 ≤ i ∧ i ≤ 5061) then 2 else 0

/-- **The `Pool`'s offsets written in phase `p`** (`qPhase`): none between two dispatches, a
publication's (`PubOff`) up to `drain`'s return, and the join's (`JoinOff`) after. -/
def PhOff (p i : Nat) : Prop :=
  match p with
  | 0 => False
  | 1 => ProverX64V3Clmul.Runtime.PubOff i
  | _ + 2 => ProverX64V3Clmul.Runtime.PubOff i ∨ ProverX64V3Clmul.Runtime.JoinOff i

/-- `PhOff` by a check (`phOffB_iff`). -/
def phOffB (p i : Nat) : Bool :=
  let pub := decide (i < 8) || (decide (128 ≤ i) && decide (i < 136)) || (decide (256 ≤ i) && decide (i < 264)) ||
    (decide (384 ≤ i) && decide (i < 392)) || (decide (512 ≤ i) && decide (i < 540))
  let join := (decide (256 ≤ i) && decide (i < 264)) || (decide (536 ≤ i) && decide (i < 540)) ||
    (decide (544 ≤ i) && decide (i < 548)) || (decide (552 ≤ i) && decide (i < 560))
  match p with
  | 0 => false
  | 1 => pub
  | _ + 2 => pub || join

theorem phOffB_iff {p i : Nat} : phOffB p i = true ↔ PhOff p i := by
  rcases p with _ | _ | p <;>
    simp [phOffB, PhOff, ProverX64V3Clmul.Runtime.PubOff, ProverX64V3Clmul.Runtime.JoinOff, or_assoc]

/-- **The cuts of `Q` whose own facts may read the `Pool`'s address** (ghost 229, `dcut`'s region):
a dispatch's, from its slots' setup to `IN_TASK`'s clear, and `SplitEq::new`'s from its start to the
second `eq_table`'s call (`se`, `et1`, `snS2_1`, `pa`, `l8`, `snS2_0`). -/
def qDisp (i : Nat) : Bool :=
  (decide (3473 ≤ i) && decide (i ≤ 3776)) || (decide (3787 ≤ i) && decide (i ≤ 4091)) ||
    (decide (4840 ≤ i) && decide (i ≤ 4887)) || (decide (4900 ≤ i) && decide (i ≤ 5061)) ||
    [2773, 2792, 2806, 2807, 3110, 3154].contains i

/-- **The ghosts the own facts of the cut at directive `i` read**: the trees' states' (`qK`) and,
at a dispatch's cuts (`qDisp`), the `Pool`'s address (229). An edge whose ghosts are none of them
keeps the facts (`StableQ`). -/
def qKc (i j : Nat) : Bool := qK j || (j == 229 && qDisp i)

/-- A range a leaf of `Q` may write in phase `p`: the stack's, `IN_TASK`'s byte, or the `Pool`'s
(region 26, a dispatch's cut's) at the phase's offsets (`PhOff`). -/
def limW (p : Nat) (q : Nat × Nat × Nat) : Bool :=
  StackLim q || q == (24, 0, 1) ||
    (q.1 == 26 && decide (q.2.2 ≤ poolBytes) && (List.range' q.2.1 (q.2.2 - q.2.1)).all fun i => phOffB p i)

/-- **`edgeQ` for a leaf writing the `Pool`** at a dispatch's cut (region 26 the `Pool`, ghost 229):
the writes `limW` of `B`'s phase, after a publication, no earlier than `A`'s, the edge's ghosts none
of those `A`'s own facts read (`qKc`). -/
def edgeW (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  stdB A && stdB B && KeepsBase σ && σ.all (fun q => !pqgB q.1) && σ.all (fun q => !qKc A.i q.1) &&
    lim.all (limW (qPhase B.i)) && decide (B.rs.length ≤ p) && aliasOk σ A B && (B.bounds.drop 17).isEmpty &&
    A.dirty.tail.all (fun q => StackLim q || q == (24, 0, 1)) && B.dirty.contains (24, 0, 1) &&
    decide (A.rs[24]? = some (taskG, 1)) && decide (B.rs[24]? = some (taskG, 1)) &&
    decide (A.rs[26]? = some (229, poolBytes)) && decide (qPhase B.i ≠ 0) && decide (qPhase A.i ≤ qPhase B.i)

end

end ProverAsm.Bus.X64.Products.Q
