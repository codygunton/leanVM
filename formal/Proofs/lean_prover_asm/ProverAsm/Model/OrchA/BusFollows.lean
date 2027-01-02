module

public import ProverAsm.Model.OrchA.BusFollows.Decompose
public import ProverAsm.Model.Bus.Balance.Bytecode
public import ProverAsm.Model.Bus.Balance.ScriptLaws
import Mathlib.Tactic.IntervalCases

/-!
# The bus follows the verifier

`busFollowsSpec_of_witness`: the bus model (`specBalance`) makes the moves `verifyBusBalance` reads
until it fails, and where the verifier returns, the model's proof is related to its result by
`busRelA`. The pieces: the GKR's moves (`followsUpTo_gkrA`), the decomposition's moves
(`busDecompose_eq'`) beside the framework reads and the bytecode's share
(`followsUpTo_bytecodeShare`), and the three sides' forms (`rel_v`, from `rel_side`).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Protocol.Compile
open LeanVM.Prover.Script (FollowsUpTo)
open ProverAsm.Model.Orch

@[expose] public section

/-! ## The verifier's forms -/

/-- The verifier's forms after the push side. -/
def vForms1 (L : Layout) (w : List E) (β : E) (pt fp : List E) (tv : E) : List (List Form) :=
  (accumulateSide (tables.map fun _ ↦ [{}, {}, {}]) 0 L.push
    (busLayout [0, L.logMemory, L.logBytecode] L.push) fp w β pt tv).1

/-- The verifier's forms after the pull side. -/
def vForms2 (L : Layout) (w : List E) (β : E) (pt fp₀ fp₁ : List E) (tv₀ tv₁ : E) :
    List (List Form) :=
  (accumulateSide (vForms1 L w β pt fp₀ tv₀) 1 L.pull
    (busLayout [0, L.logMemory, L.logBytecode] L.pull) fp₁ w β pt tv₁).1

/-- The verifier's forms after the count side. -/
def vForms3 (L : Layout) (w : List E) (β : E) (pt fp₀ fp₁ : List E) (tv₀ tv₁ tv₂ : E) :
    List (List Form) :=
  (accumulateSide (vForms2 L w β pt fp₀ fp₁ tv₀ tv₁) 2 L.count (busLayout [] L.count) [] [1] 0 pt
    tv₂).1

theorem getD_row (s : Nat) : ([{}, {}, {}] : List Form).getD s {} = {} := by
  rcases s with _ | _ | _ | s <;> simp [List.getD_eq_getElem?_getD]

theorem getD_forms0 (t : Nat) :
    (tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t [] =
      if t < 6 then [{}, {}, {}] else [] := by
  by_cases ht : t < 6
  · simp only [ht, ↓reduceIte]
    interval_cases t <;> rfl
  · simp only [ht, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [tables_length]; omega)]
    rfl

theorem shape_forms0 : Shape (tables.map fun _ ↦ ([{}, {}, {}] : List Form)) :=
  ⟨by simp [tables_length], fun t ht ↦ by rw [getD_forms0, Bus.Leaves.ite_t ht]; rfl⟩

theorem empty_forms0 (s t : Nat) :
    ((tables.map fun _ ↦ ([{}, {}, {}] : List Form)).getD t []).getD s {} = {} := by
  rw [getD_forms0]
  split
  · exact getD_row s
  · rfl

/-- The Rust's fresh forms. -/
abbrev formsR0 : Array Bus.Balance.BusForm :=
  (Bus.Balance.tableSpans.map fun t ↦ Bus.Balance.BusForm.new t.2).toArray

theorem shape_vForms (L : Layout) (w : List E) (β : E) (pt fp₀ fp₁ : List E) (tv₀ tv₁ tv₂ : E) :
    Shape (vForms1 L w β pt fp₀ tv₀) ∧ Shape (vForms2 L w β pt fp₀ fp₁ tv₀ tv₁) ∧
      Shape (vForms3 L w β pt fp₀ fp₁ tv₀ tv₁ tv₂) := by
  have h1 : Shape (vForms1 L w β pt fp₀ tv₀) := by
    unfold vForms1; rw [accumulateSide_fst]; exact vfold_shape _ _ _ _ _ shape_forms0
  have h2 : Shape (vForms2 L w β pt fp₀ fp₁ tv₀ tv₁) := by
    unfold vForms2; rw [accumulateSide_fst]; exact vfold_shape _ _ _ _ _ h1
  exact ⟨h1, h2, by unfold vForms3; rw [accumulateSide_fst]; exact vfold_shape _ _ _ _ _ h2⟩

/-- **The three sides' forms agree**: the Rust's forms of each side, from the walks, and the
verifier's forms of the table and side. -/
theorem rel_v (L : Layout) (cols : Array (Array K))
    (hB : ∃ hs rs, busBlocks hs rs = (L.push, L.pull, L.count)) (w : List E) (β : E)
    (pt : List E) (hlen : pt.length = (busLayout [0, L.logMemory, L.logBytecode] L.push).depth)
    (countLay : Bus.Balance.LeafLayout)
    (hcoff : countLay.offsets = (stackOffsets (sideLogs [] L.count)).1)
    (hcmu : countLay.mu = pt.length) (fp₀ fp₁ : List E) (tv₀ tv₁ tv₂ : E) :
    Rel 0 (walkForms (Bus.Balance.layout (Bus.Balance.frameworkPush L.logMemory L.logBytecode ++
          L.push.map Bus.Balance.tableBlock)) pt w β (Bus.Balance.ownersOf 3 L.push) []
        (Bus.Balance.frameworkPush L.logMemory L.logBytecode ++ L.push.map Bus.Balance.tableBlock)
        formsR0) (vForms3 L w β pt fp₀ fp₁ tv₀ tv₁ tv₂) ∧
    Rel 1 (walkForms (Bus.Balance.layout (Bus.Balance.frameworkPull L.logMemory L.logBytecode ++
          L.pull.map Bus.Balance.tableBlock)) pt w β (Bus.Balance.ownersOf 3 L.pull)
        (Bus.Balance.pushClaims cols pt L.logMemory)
        (Bus.Balance.frameworkPull L.logMemory L.logBytecode ++ L.pull.map Bus.Balance.tableBlock)
        formsR0) (vForms3 L w β pt fp₀ fp₁ tv₀ tv₁ tv₂) ∧
    Rel 2 (walkForms countLay pt Bus.Balance.countWeights 0 (Bus.Balance.ownersOf 0 L.count)
        (Bus.Balance.frameworkClaims cols pt L.logMemory L.logBytecode)
        (L.count.map Bus.Balance.tableBlock) formsR0) (vForms3 L w β pt fp₀ fp₁ tv₀ tv₁ tv₂) := by
  obtain ⟨hs, rs, hB'⟩ := hB
  have hok : ∀ b ∈ L.push ++ L.pull ++ L.count, BlockOK b := fun b hb ↦
    blockOK_of_mem (by rw [hB']; exact hb)
  have hokP : ∀ b ∈ L.push, BlockOK b := fun b hb ↦ hok b (by simp [hb])
  have hokQ : ∀ b ∈ L.pull, BlockOK b := fun b hb ↦ hok b (by simp [hb])
  have hokC : ∀ b ∈ L.count, BlockOK b := fun b hb ↦ hok b (by simp [hb])
  have kP := (kappas_side L.logMemory L.logBytecode L.push).1
  have kQ := (kappas_side L.logMemory L.logBytecode L.pull).2.1
  have kC := (kappas_side L.logMemory L.logBytecode L.count).2.2
  have hpush : L.push = (busBlocks hs rs).1 := by rw [hB']
  have hpull : L.pull = (busBlocks hs rs).2.1 := by rw [hB']
  have hD := busLayout_depth [0, L.logMemory, L.logBytecode] L.push
  obtain ⟨sh1, sh2, sh3⟩ := shape_vForms L w β pt fp₀ fp₁ tv₀ tv₁ tv₂
  -- the push side
  have hP := rel_side 0 (by omega) 3 (Bus.Balance.frameworkPush L.logMemory L.logBytecode) rfl
    [0, L.logMemory, L.logBytecode] rfl L.push hokP
    (Bus.Balance.layout (Bus.Balance.frameworkPush L.logMemory L.logBytecode ++
      L.push.map Bus.Balance.tableBlock)) pt w w (fun _ ↦ rfl) β []
    (by show (stackOffsets _).1 = _; rw [kP]) (by rw [hlen]; exact Bus.Balance.layout_mu _ _ _)
    formsR0 _ (rel_init 0 _ shape_forms0 (empty_forms0 0)) fp₀ tv₀
  have e1 : ∀ t, ((vForms1 L w β pt fp₀ tv₀).getD t []).getD 1 {} = {} := fun t ↦ by
    unfold vForms1
    rw [accumulateSide_fst, vfold_other 0 1 (by decide)]; exact empty_forms0 1 t
  have hQ := rel_side 1 (by omega) 3 (Bus.Balance.frameworkPull L.logMemory L.logBytecode) rfl
    [0, L.logMemory, L.logBytecode] rfl L.pull hokQ
    (Bus.Balance.layout (Bus.Balance.frameworkPull L.logMemory L.logBytecode ++
      L.pull.map Bus.Balance.tableBlock)) pt w w (fun _ ↦ rfl) β
    (Bus.Balance.pushClaims cols pt L.logMemory)
    (by show (stackOffsets _).1 = _; rw [kQ])
    (by
      show (stackOffsets _).2 = _
      rw [kQ, stackOffsets_snd, hlen, hD, hpull, total_pull, ← hpush])
    formsR0 _ (rel_init 1 _ sh1 e1) fp₁ tv₁
  have e2 : ∀ t, ((vForms2 L w β pt fp₀ fp₁ tv₀ tv₁).getD t []).getD 2 {} = {} := fun t ↦ by
    unfold vForms2
    rw [accumulateSide_fst, vfold_other 1 2 (by decide)]
    unfold vForms1
    rw [accumulateSide_fst, vfold_other 0 2 (by decide)]; exact empty_forms0 2 t
  have hC := rel_side 2 (by omega) 0 [] rfl [] rfl L.count hokC countLay pt
    Bus.Balance.countWeights [1]
    (fun i ↦ by
      rcases i with _ | i
      · rfl
      · simp only [Bus.Balance.countWeights, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_replicate]
        split <;> rfl) 0
    (Bus.Balance.frameworkClaims cols pt L.logMemory L.logBytecode) hcoff hcmu
    formsR0 _ (rel_init 2 _ sh2 e2) [] tv₂
  refine ⟨rel_congr hP sh3 fun t ↦ ?_, rel_congr hQ sh3 fun t ↦ ?_, hC⟩
  · unfold vForms3 vForms2
    rw [accumulateSide_fst, vfold_other 2 0 (by decide), accumulateSide_fst,
      vfold_other 1 0 (by decide)]
    rfl
  · unfold vForms3
    rw [accumulateSide_fst, vfold_other 2 1 (by decide)]
    rfl

end

end ProverAsm.Model.OrchA.BusFollows

namespace ProverAsm.Model.OrchA

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Protocol.Compile
open LeanVM.Prover.Script (FollowsUpTo)
open LeanVM LeanVM.Extraction LeanVM.Semantics
open ProverAsm.Model.KeccakGkr.Stage ProverAsm.Model.OrchA.BusFollows

@[expose] public section

/-- **The bus model follows the verifier's bus phase**, at a layout whose table blocks are
`busBlocks`' and a bytecode of sixteen slots whose first three are zero. -/
theorem busFollowsSpec_layout (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K))
    (hB : ∃ hs rs, busBlocks hs rs = (L.push, L.pull, L.count))
    (hsize : L.bytecode.length = 2 ^ L.logBytecode * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ L.logBytecode, L.bytecode.getD i 0 = 0) :
    FollowsUpTo (fun a p ↦ busRelA a (busProofOf p)) (verifyBusBalance L)
      (specBalance L cols (Bus.Balance.specLeaves L cols)) := by
  unfold specBalance
  rw [Bus.Balance.proveBalance_bind, Bus.Balance.layout_mu]
  unfold verifyBusBalance
  refine (followsUpTo_sampleN' _).bind fun weights w hw ↦ ?_
  obtain ⟨rfl, hwl⟩ := hw
  refine .sample fun beta ↦ ?_
  have hsz := size_specLeaves L hB cols w beta
  refine (followsUpTo_gkrA hsz.1 hsz.2.1 hsz.2.2).bind fun a g hag ↦ ?_
  obtain ⟨cr, pt, tv⟩ := a
  obtain ⟨rfl, hlen⟩ := hag
  refine followsUpTo_require fun _ ↦ ?_
  dsimp only
  rw [busDecompose_eq' L cols _ pt w beta hwl hsize hzero]
  refine followsUpTo_readScalars [mleK (cols.getD memory0 #[]) (pt.take L.logMemory),
    mleK (cols.getD memory1 #[]) (pt.take L.logMemory),
    mleK (cols.getD memory2 #[]) (pt.take L.logMemory)] ?_
  refine .read _ (.read _ ?_)
  refine (followsUpTo_bytecodeShare _ _ _).bind fun a b _ ↦ ?_
  obtain ⟨share, bp, value⟩ := a
  refine .ret ?_
  have kC := (kappas_side L.logMemory L.logBytecode L.count).2.2
  have hcoff : (Bus.Balance.layout (L.count.map Bus.Balance.tableBlock)).offsets =
      (stackOffsets (sideLogs [] L.count)).1 := by
    show (stackOffsets _).1 = _; rw [kC]
  refine busRelA_of _ _ rfl rfl _ _ _ rfl ?_ ?_ ?_
  · exact (rel_v L cols hB w beta pt hlen
      { Bus.Balance.layout (L.count.map Bus.Balance.tableBlock) with
        mu := (busLayout [0, L.logMemory, L.logBytecode] L.push).depth } hcoff hlen.symm
      _ _ _ _ (tv.getD 2 0)).1
  · exact (rel_v L cols hB w beta pt hlen
      { Bus.Balance.layout (L.count.map Bus.Balance.tableBlock) with
        mu := (busLayout [0, L.logMemory, L.logBytecode] L.push).depth } hcoff hlen.symm
      _ _ _ _ (tv.getD 2 0)).2.1
  · exact (rel_v L cols hB w beta pt hlen
      { Bus.Balance.layout (L.count.map Bus.Balance.tableBlock) with
        mu := (busLayout [0, L.logMemory, L.logBytecode] L.push).depth } hcoff hlen.symm
      _ _ _ _ (tv.getD 2 0)).2.2

/-- **The bus model follows the verifier's bus phase**, on the witness `prove_execution` builds. -/
theorem busFollowsSpec_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) : BusFollowsSpec W := by
  obtain ⟨-, -, -, hB, -⟩ := Layout.buildLayout_some (buildLayout_of_witness hW)
  exact busFollowsSpec_layout W.layout W.cols ⟨_, _, hB⟩ (Bus.Balance.witness_bytecode_length hW)
    (Bus.Balance.witness_bytecode_zero hW)

end

end ProverAsm.Model.OrchA
