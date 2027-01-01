module

public import ProverAsm.Model.Bus.Stages
public import ProverAsm.Bus.X64.Balance.Decompose.Model
public import ProverAsm.Model.Table.Prove
import ProverAsm.Heavy

/-!
# What the phases of the bus give to each other, for the arguments of the machine code

The states of `Model/Bus/Stages.lean` at the arguments of `prove_balance`, `prove_products_with` and `table_sumcheck::prove`:

- `sideForms`, `busProofOf`: the forms and the claims that `prove_balance` returns, from the specification's state (`sidesRun_eq`: the model's loop over the sides gives them);
- `tableStart`: the bus and then the draw of `ξ`; `busInputs`: the six inputs of the table sumcheck;
- `productsAt`, `roundsAt`: the products' prover after `j` steps and `r` rounds, and the table sumcheck's after `r` rounds; `chiOf`: the point after some challenges.
-/

namespace ProverAsm.Bus.X64.Stages

open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Balance.Decompose

@[expose] public section

/-! ## The bus -/

/-- **Side `l`'s forms** at the draws and the point of `s`: the walk of the side's blocks adds each table's block to its table's form (`decomposeStep`, the model of `decompose_prove`). -/
def sideForms (a : BalanceArgs) (s : BusState) (l : Nat) : Array BusForm :=
  ((sideBlks a l).zipIdx.foldl (decomposeStep (sideLay a l) s.point (sideW s.w l)
    (sideBeta s.beta l) (sideOwners a l) []) (forms0, [])).1

/-- **What the bus hands on**: the claims on the framework's five columns, the point, and the three sides' forms. -/
def busProofOf (a : BalanceArgs) (s : BusState) : BusProof :=
  ⟨frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode, s.point, [sideForms a s 0, sideForms a s 1, sideForms a s 2]⟩

/-- **The specification's prover from the bus's start to the table sumcheck's**: the whole bus, then the draw of `ξ`. -/
def tableStart (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) : Script (BusState × E) := (busAt L cols 3).bind fun s ↦ Script.sampleE.bind fun xi ↦ .ret (s, xi)

/-- **The six inputs of the table sumcheck**: each table's height, its columns, and the sum of its three sides' forms at the weights `1`, `ξ`, `ξ²` (the model's `tableInputs`). -/
def busInputs (a : BalanceArgs) (s : BusState) (xi : E) : List ProverAsm.Model.Table.TableInput :=
  ProverAsm.Model.Table.tableInputs a.L.tableLogHeights ((busProofOf a s).forms.map fun fs ↦ fs.toList.map fun f ↦ ⟨f.coeffs.toList, f.prods, f.constant⟩) a.colsA xi

/-! ## The product trees -/

/-- The trees of the call: of each, all its levels, the leaves first. -/
def layersOf (g : ProductsArgs) (t : Fin 3) : List (Array E) := treeLayers g.D (g.P t)

/-- **The specification's prover of the three trees after `j` whole steps and `r` rounds of the next** (`gkrRoundsAt`). -/
def productsAt (g : ProductsArgs) (j r : Nat) : Script RoundState := gkrRoundsAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j r

/-! ## The table sumcheck -/

/-- **The specification's prover after `r` rounds of the sumcheck on the call's tables** (`tableAt`): the challenges in the order received, and the tables folded at them. -/
def roundsAt (a : TableArgs) (r : Nat) : Script (List E × TableState) := tableAt a.zeta (a.ts.map (·.tau)) (a.ts.map busFormTerms).toArray (tableColsA a.ts) r

/-- The point `chi` after the challenges `rs`, of `n` coordinates: the last coordinate is bound first, and those not yet bound are zero. -/
def chiOf (n : Nat) (rs : List E) : List E := List.replicate (n - rs.length) 0 ++ rs.reverse

end

public section

/-- The claims so far change no form. -/
theorem decompose_forms (lay : LeafLayout) (zeta w : List E) (beta : E) (owners : List (Option (Nat × Nat))) (claims : List LeanVM.Protocol.Verifier.ColumnClaim) :
    ∀ (L : List (Block × Nat)) (F : Array BusForm) (jobs jobs' : List (Nat × Nat)),
      (L.foldl (decomposeStep lay zeta w beta owners claims) (F, jobs)).1 = (L.foldl (decomposeStep lay zeta w beta owners []) (F, jobs')).1
  | [], _, _, _ => rfl
  | x :: L, F, jobs, jobs' => by
    simp only [List.foldl_cons]
    unfold decomposeStep
    split <;> exact decompose_forms lay zeta w beta owners claims L _ _ _

/-- **The model of the sides' loop sends the framework's five values and gives `busProofOf`**, so C8.06's state is the one that the model of `prove_balance` has after the loop. -/
theorem sidesRun_eq (a : BalanceArgs) (s : BusState) : (sidesRun a (s.w, s.beta, s.point) 3) =
    (Script.sendList (frameworkValues a.L a.colsA s.point)).bind fun _ ↦ .ret ((busProofOf a s).forms, (busProofOf a s).claims) := by
  have hj0 := jobs_push a.L.logMemory a.L.logBytecode a.L.push (sideLay a 0) s.point s.w s.beta forms0
  have hj1 := jobs_pull a.L.logMemory a.L.logBytecode a.L.pull (sideLay a 1) a.colsA s.point s.w s.beta forms0
  have hj2 := jobs_count a.L.count (sideLay a 2) s.point countWeights 0 (frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode) forms0
  have h0 : sideProve a (s.w, s.beta, s.point) 0 [] = (evalJobs a.colsA s.point [(LeanVM.Protocol.Verifier.memory0, a.L.logMemory), (LeanVM.Protocol.Verifier.memory1, a.L.logMemory),
      (LeanVM.Protocol.Verifier.memory2, a.L.logMemory)] []).bind fun c ↦ .ret (sideForms a s 0, c) := by
    unfold sideProve decomposeProve
    rw [← hj0]; rfl
  have h1 : sideProve a (s.w, s.beta, s.point) 1 (pushClaims a.colsA s.point a.L.logMemory) = (evalJobs a.colsA s.point [(LeanVM.Protocol.Verifier.memoryFinalCounters, a.L.logMemory),
      (LeanVM.Protocol.Verifier.bytecodeFinalCounters, a.L.logBytecode)] (pushClaims a.colsA s.point a.L.logMemory)).bind fun c ↦ .ret (sideForms a s 1, c) := by
    unfold sideProve decomposeProve
    rw [← hj1]
    simp only [sideForms]
    rw [← decompose_forms _ _ _ _ _ (pushClaims a.colsA s.point a.L.logMemory) _ _ [] []]
    rfl
  have h2 : sideProve a (s.w, s.beta, s.point) 2 (frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode) =
      .ret (sideForms a s 2, frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode) := by
    unfold sideProve decomposeProve
    simp only [sideForms]
    rw [← decompose_forms _ _ _ _ _ (frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode) _ _ [] []]
    show (evalJobs a.colsA s.point (((a.L.count.map tableBlock).zipIdx.foldl (decomposeStep (sideLay a 2) s.point countWeights 0 (ownersOf 0 a.L.count)
      (frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode)) (forms0, [])).2) _).bind _ = _
    rw [hj2]; rfl
  simp only [sidesRun, script_ret_bind, h0]
  simp only [evalJobs, script_bind_assoc, Script.sendE, Script.bind, List.nil_append]
  change _ = Script.send _ (Script.send _ (Script.send _ (Script.send _ (Script.send _ _))))
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  change (sideProve a (s.w, s.beta, s.point) 1 (pushClaims a.colsA s.point a.L.logMemory)).bind _ = _
  rw [h1]
  simp only [evalJobs, Script.sendE, Script.bind]
  refine congrArg _ (congrArg _ ?_)
  change (sideProve a (s.w, s.beta, s.point) 2 (frameworkClaims a.colsA s.point a.L.logMemory a.L.logBytecode)).bind _ = _
  rw [h2]
  rfl

/-- The draw of `ξ` sends nothing: the specification's run is the bus and then the table sumcheck's start. -/
theorem tableStart_from (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) {β : Type} (g : BusState → E → Script β) :
    (busAt L cols 3).bind (fun s ↦ Script.sampleE.bind fun xi ↦ g s xi) = (tableStart L cols).bind fun y ↦ g y.1 y.2 := by
  simp only [tableStart, ProverAsm.Model.Gkr.script_bind_assoc, ProverAsm.Model.Gkr.script_ret_bind]

/-- **The specification's run is this state and then the rest**: the rounds left of the step, its children, and the steps after it. -/
theorem products_from (g : ProductsArgs) {j : Nat} (hj : leftAt g.D j ≠ 0) (r : Nat) : gkrA g.D (layersOf g 0) (layersOf g 1) (layersOf g 2) =
    (productsAt g j r).bind fun x ↦ (stepRest (stepHeight (leftAt g.D j)) r x).bind fun s ↦
      (gkrLayersA (layersOf g 0) (layersOf g 1) (layersOf g 2) (leftAt g.D (j + 1)) s).bind fun s ↦ .ret (((layersOf g 2).getD g.D #[]).getD 0 0, s.point, s.values) :=
  gkrA_roundsAt _ _ _ _ hj r

/-- **The specification's rounds are these `r` and then the others.** -/
theorem rounds_from (a : TableArgs) {r : Nat} (hr : r ≤ a.n) : ∃ rest : List E × TableState → Script (List E × TableState),
    tableRounds a.zeta (a.ts.map (·.tau)) (a.ts.map busFormTerms).toArray (tableColsA a.ts) = (roundsAt a r).bind rest := ⟨_, tableRounds_at _ _ _ _ hr⟩

#guard_axioms sidesRun_eq
#guard_axioms products_from

end

end ProverAsm.Bus.X64.Stages
