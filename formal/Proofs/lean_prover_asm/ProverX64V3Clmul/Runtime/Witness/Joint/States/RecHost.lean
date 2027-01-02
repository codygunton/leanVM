import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecTwo
import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverAsm.Commit.X64.Rows.SelectedTarget
import ProverAsm.Contract.Whir.RecStack
import ProverAsm.Contract.Whir.RecCut
import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import Bridge.ProverX64V3Clmul.Code.Whir.PcsOpen
import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen
import ProverAsm.Heavy

/-!
# The premises of the rows of the recursive prover, at one state with two threads

The rows C10.06 to C10.11 (and the six rounds of level 0, of C10.05) all start at the entry of `recursive_prover_with_prepared_basis`, with the same premises: the code, the library and the places of the calls
(`OpeningCuts`), the stacks, and `RecEntry`. They differ in the level of which they speak.

- **`rec_rows_two`**: all these premises hold together on `ColdLib.host2` with the one model library `States.holeLib`, at the state of `RecTwo.lean`, for all values of `In`. With them hold `L0RowsBacking` for the kept codeword and
  `RecShape`, which the proofs take besides.
- `c10_06` to `c10_11`: the same for each row, with the levels that the row names: one that is not the last for C10.06, C10.07, C10.08 and C10.10, a later one that is not the last for C10.09, and the last one for C10.07, C10.09 and C10.11.

**What the host is**: a model for two threads where the one C library is code. The second thread is in the runtime's state and the pool is ready (`T = 2`); the library's own `pthread_create` refuses. The contracts of one thread and the
library of the threads' model are not joined here. Nothing uses where the library's code is.

**What it does not show**: that a run comes to this state, and that the claims are true of the stack.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (pE wE)
open ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.States
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverX64V3Clmul.Whir
open Deployment.C4.Target (ProverCode CodeAndRuntime RowsCalls L0RowsBacking)

/-! ## The rows' premises, in the words of their text -/

/-- The directives of the direct calls of `callee` in `code`, in order. -/
def directCalls (code : List Directive) (callee : Kraken.Label) : List Nat :=
  code.zipIdx.filterMap fun
    | (.instr (.regular _ _ (.call (.rel (.sub (.label name) .after_current_instruction)))), i) => if name = callee then some i else none
    | _ => none

/-- The `n`-th call of `callee` in the code placed at `base`. -/
structure CallCut (base : Nat) (code : List Directive) (callee : Kraken.Label) (n : Nat) where
  index : Nat
  call : (directCalls code callee)[n]? = some index

def grindSym : Kraken.Label := "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState5grind"
def querySym : Kraken.Label := "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir22sample_queries_ordered"
def ligeroOpenSym : Kraken.Label := "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whirNtB2_13LigeroWitness4open"
def queryPowersSym : Kraken.Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6powers"
def addOpeningSym : Kraken.Label := "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState18add_merkle_opening"
def pcsOpenSym : Kraken.Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3pcs4open"
def keccakSym : Kraken.Label := "_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f"
def leafHashSym : Kraken.Label := "_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash"
def batchHashSym : Kraken.Label := "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes27hash_many_from_state_uninit"

abbrev proveCode := ProverX64V3Clmul.Prove.CpuProveExecution.code
abbrev recursiveCode := WhirRecursiveProverWithPreparedBasis.code

/-- **The host placement of the rows C10.01 to C10.12**: the code of the five functions, the places of their calls, each function that they call and the library's contracts (`calls`), and the hole unmapped. -/
structure OpeningCuts [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) where
  proveBase : Nat
  pcsBase : Nat
  openBase : Nat
  recBase : Nat
  ligeroBase : Nat
  provePlaced : NativeRustcX64.Placed proveCode proveBase
  pcsPlaced : NativeRustcX64.Placed PcsOpen.code pcsBase
  openPlaced : NativeRustcX64.Placed StackOpenOpenBatchMixedWhirStacked.code openBase
  recPlaced : NativeRustcX64.Placed recursiveCode recBase
  ligeroPlaced : NativeRustcX64.Placed LigeroWitnessOpen.code ligeroBase
  proveCall : CallCut proveBase proveCode pcsOpenSym 0
  recursiveCall : CallCut openBase StackOpenOpenBatchMixedWhirStacked.code recursiveLabel 0
  nonterminalGrind : CallCut recBase recursiveCode grindSym 0
  terminalGrind : CallCut recBase recursiveCode grindSym 1
  nonterminalQuery : CallCut recBase recursiveCode querySym 0
  terminalQuery : CallCut recBase recursiveCode querySym 1
  queryPowers : CallCut recBase recursiveCode queryPowersSym 0
  terminalAdded : CallCut recBase recursiveCode addOpeningSym 2
  l0Rows : CallCut recBase recursiveCode rowsLabel 0
  nonterminalOpen : CallCut recBase recursiveCode ligeroOpenSym 0
  terminalOpen : CallCut recBase recursiveCode ligeroOpenSym 1
  deeperRows : CallCut ligeroBase LigeroWitnessOpen.code rowsLabel 0
  l0InlineKeccak : CallCut recBase recursiveCode keccakSym 0
  l0LeafHash : CallCut recBase recursiveCode leafHashSym 0
  l0BatchHash : CallCut recBase recursiveCode batchHashSym 0
  deeperLeafHash : CallCut ligeroBase LigeroWitnessOpen.code leafHashSym 0
  deeperBatchHash : CallCut ligeroBase LigeroWitnessOpen.code batchHashSym 0
  calls : RowsCalls rt S0 Sw tb cell offS
  holeOff : ∀ σ d, rt.Inv σ d → HoleUnmapped d

/-- **The premises of a row at the entry of the recursive prover** (`FromEntry`), with the two facts that its proof takes besides. -/
structure RowPremises [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : RecArgs) (W : Array LeanVM.Parameters.E) (m0 : MachineData) : Prop where
  cuts : Nonempty (OpeningCuts rt S0 Sw tb cell sc.off)
  stack : recStack S0 ≤ S
  budget : rt.budget = S0
  thread : sc.tbs 0 = tb
  entry : RecEntry rt S σ T pool wp tb cell sc a W m0
  backing : L0RowsBacking m0.dmem a.data T (a.μ - 6 + a.ρ) a.ρ (rowWordsOf a.nLanes) a.nLanes
  shape : RecShape a

/-! ## The calls -/

theorem calls_prove : (directCalls proveCode pcsOpenSym)[0]?.isSome := by decide +kernel
theorem calls_open : (directCalls StackOpenOpenBatchMixedWhirStacked.code recursiveLabel)[0]?.isSome := by decide +kernel
theorem calls_rec : ∀ c ∈ [(grindSym, 0), (grindSym, 1), (querySym, 0), (querySym, 1), (queryPowersSym, 0), (addOpeningSym, 2), (rowsLabel, 0), (ligeroOpenSym, 0), (ligeroOpenSym, 1), (keccakSym, 0), (leafHashSym, 0),
    (batchHashSym, 0)], (directCalls recursiveCode c.1)[c.2]?.isSome := by decide +kernel
theorem calls_ligero : ∀ c ∈ [(rowsLabel, 0), (leafHashSym, 0), (batchHashSym, 0)], (directCalls LigeroWitnessOpen.code c.1)[c.2]?.isSome := by decide +kernel

/-- A call that is there. -/
def cut {code : List Directive} {callee : Kraken.Label} {n : Nat} (base : Nat) (h : (directCalls code callee)[n]?.isSome) : CallCut base code callee n := ⟨_, (Option.some_get h).symm⟩

/-! ## The host -/

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- The offset of `SCRATCH`. -/
abbrev offR : Nat := startOf cellsAt scratchDtpoffLabel

/-- **`OpeningCuts` on the host.** -/
theorem cuts_two : Nonempty (OpeningCuts holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) offR) := by
  have B := busCalls_two offR
  obtain ⟨k1, h1⟩ := execution2
  obtain ⟨k2, h2⟩ := placed2 (f := Place.Whir1.fPcsOpen) (Place.Lists.in_Whir1 (by simp [Place.Whir1.fns]))
  obtain ⟨k3, h3⟩ := placed2 (f := Place.Whir2.fStackOpenOpenBatchMixedWhirStacked) (Place.Lists.in_Whir2 (by simp [Place.Whir2.fns]))
  obtain ⟨k4, h4⟩ := placed2 (f := Place.Whir4.fWhirRecursiveProverWithPreparedBasis) (Place.Lists.in_Whir4 (by simp [Place.Whir4.fns]))
  obtain ⟨k5, h5⟩ := placed2 (f := Place.Whir1.fLigeroWitnessOpen) (Place.Lists.in_Whir1 (by simp [Place.Whir1.fns]))
  have r := fun (c : Kraken.Label × Nat) hc ↦ cut k4 (calls_rec c hc)
  have l := fun (c : Kraken.Label × Nat) hc ↦ cut k5 (calls_ligero c hc)
  exact ⟨{
    proveBase := k1
    pcsBase := k2
    openBase := k3
    recBase := k4
    ligeroBase := k5
    provePlaced := h1
    pcsPlaced := h2
    openPlaced := h3
    recPlaced := h4
    ligeroPlaced := h5
    proveCall := cut k1 calls_prove
    recursiveCall := cut k3 calls_open
    nonterminalGrind := r (grindSym, 0) (by simp)
    terminalGrind := r (grindSym, 1) (by simp)
    nonterminalQuery := r (querySym, 0) (by simp)
    terminalQuery := r (querySym, 1) (by simp)
    queryPowers := r (queryPowersSym, 0) (by simp)
    terminalAdded := r (addOpeningSym, 2) (by simp)
    l0Rows := r (rowsLabel, 0) (by simp)
    nonterminalOpen := r (ligeroOpenSym, 0) (by simp)
    terminalOpen := r (ligeroOpenSym, 1) (by simp)
    deeperRows := l (rowsLabel, 0) (by simp)
    l0InlineKeccak := r (keccakSym, 0) (by simp)
    l0LeafHash := r (leafHashSym, 0) (by simp)
    l0BatchHash := r (batchHashSym, 0) (by simp)
    deeperLeafHash := l (leafHashSym, 0) (by simp)
    deeperBatchHash := l (batchHashSym, 0) (by simp)
    calls := { code := ⟨B.list, B.more⟩, contracts := B.contracts, cxa := hostFacts2.cxa, bcmp := B.df.bcmp }
    holeOff := holeOff_lib }⟩

/-- **All premises of the rows hold together at one state**, with two threads, for all values of `In`. -/
theorem rec_rows_two (x : In) : ∃ (S : Nat) (σ : RtState) (pool wp : BitVec 64) (sc : Scratches) (m0 : MachineData),
    RowPremises holeLib holeLib.budget workerStack tbP (tbP + addrOf workerIdDtpoffLabel) sc S σ 2 pool wp (ra x) x.weight m0 ∧ (ra x).levels = [⟨6, 1, 223⟩, ⟨4, 4, 56⟩, ⟨4, 7, 30⟩] := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hF := hostFacts2
  have hT := ColdFill.threads2
  obtain ⟨σ, d, h, H, hi, hd⟩ := state_two x hF
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have hE := rec_entry_at (S := 0xF0000) (H.addOwn hU) hd hF hT hinv (Nat.le_refl _)
  refine ⟨0xF0000, σ.addOwn InHole, pE, wE, scW (startOf cellsAt), mR d, ⟨cuts_two, by decide +kernel, rfl, tb_eq.symm, ?_, backing_two hd, shape_of⟩, rfl⟩
  rw [tb_eq]
  rw [show cellW = _ from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at hE
  exact hE

/-! ## The rows -/

/-- One call's values: the stack's words are `1`, and so are the coordinates and the values. -/
def in1 : In where
  stack := List.replicate 1024 1
  z := List.replicate 16 1
  v := 1
  point := List.replicate 10 1
  weights := Array.replicate 192 1
  scale := 1
  target := 1
  proof := List.replicate 56 1
  stack_len := List.length_replicate
  z_len := List.length_replicate
  point_len := List.length_replicate
  proof_len := List.length_replicate

/-- **A row has an example**: its premises hold at one state with at least two threads, for a call whose levels are as the row names them (`p`). -/
def HasExample (p : List Whir.Level → Prop) : Prop :=
  ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (sc : Scratches) (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (a : RecArgs) (W : Array LeanVM.Parameters.E) (m0 : MachineData),
    2 ≤ T ∧ RowPremises rt S0 Sw tb cell sc S σ T pool wp a W m0 ∧ p a.levels

theorem has_example {p : List Whir.Level → Prop} (h : p [⟨6, 1, 223⟩, ⟨4, 4, 56⟩, ⟨4, 7, 30⟩]) : HasExample p := by
  obtain ⟨S, σ, pool, wp, sc, m0, hR, hl⟩ := rec_rows_two in1
  exact ⟨_, _, _, _, _, sc, S, σ, 2, pool, wp, ra in1, in1.weight, m0, Nat.le_refl 2, hR, hl ▸ h⟩

/-- C10.05, level 0's rounds. -/
theorem c10_05_rounds : HasExample fun ls ↦ ∃ level, ls[0]? = some level := has_example ⟨_, rfl⟩

/-- **C10.06**: levels `0` and `1` have a level after them. -/
theorem c10_06 : HasExample fun ls ↦ ∀ l < 2, ∃ level next, ls[l]? = some level ∧ ls[l + 1]? = some next := has_example fun l hl ↦ by
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  all_goals exact ⟨_, _, rfl, rfl⟩

/-- **C10.07**: so, and level `2` is the last. -/
theorem c10_07 : HasExample fun ls ↦ (∀ l < 2, ∃ level next, ls[l]? = some level ∧ ls[l + 1]? = some next) ∧ ∃ level, ls[2]? = some level ∧ ls[3]? = none := has_example ⟨fun l hl ↦ by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    all_goals exact ⟨_, _, rfl, rfl⟩, _, rfl, rfl⟩

/-- **C10.08**: there is a level after level `0`. -/
theorem c10_08 : HasExample fun ls ↦ ∃ next, ls[1]? = some next := has_example ⟨_, rfl⟩

/-- **C10.09**: level `1` is a later level that is not the last, level `2` is the last. -/
theorem c10_09 : HasExample fun ls ↦ (∃ level next, ls[1]? = some level ∧ ls[2]? = some next) ∧ ∃ level, ls[2]? = some level ∧ ls[3]? = none := has_example ⟨⟨_, _, rfl, rfl⟩, _, rfl, rfl⟩

/-- **C10.10**: levels `1` and `2` come after a level. -/
theorem c10_10 : HasExample fun ls ↦ ∀ l < 2, ∃ next, ls[l + 1]? = some next := has_example fun l hl ↦ by
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  all_goals exact ⟨_, rfl⟩

/-- **C10.11**: the whole run, over three levels. -/
theorem c10_11 : HasExample fun ls ↦ ls.length = 3 := has_example rfl

#guard_axioms cuts_two
#guard_axioms rec_rows_two
#guard_axioms c10_05_rounds
#guard_axioms c10_06
#guard_axioms c10_07
#guard_axioms c10_08
#guard_axioms c10_09
#guard_axioms c10_10
#guard_axioms c10_11

end ProverAsm.Witness.RecTwo
