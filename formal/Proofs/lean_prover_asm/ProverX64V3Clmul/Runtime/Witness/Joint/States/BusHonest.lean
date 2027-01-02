module

public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Model.Bus.Leaves.Witness
public import ProverAsm.Model.End.WitnessFits
public import ProverAsm.Bus.X64.Balance.Bounded
public import ProverAsm.Witness.LayoutEmpty
public import ProverAsm.Witness.SmallInput
public import ProverAsm.Model.Witness.Columns.Witness
import all ProverAsm.Witness.SmallInput
import ProverAsm.Heavy

/-!
# The bus's data of a small honest run

The run is the one of `SmallInput.lean`: one step, a program of two instructions, a memory of four cells. Its `witness?` is some witness (`honest_exists`), with 210 columns of at most `2 ^ 15` words each. The table of `XOR` has one
row, and the Keccak table `2 ^ 9` rows of padding. No column is evaluated here: its words stay the specification's terms.

`Honest.sides` gives the three sides' blocks of the witness's layout as lists that the kernel evaluates, and `Honest.bounded`, `Honest.built` are the two clauses on the layout that `prove_balance` takes.
-/

namespace ProverAsm.Witness.BusTwo

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open ProverAsm.Model.Bus.Leaves (isAtom coordTerm_atom)
open ProverAsm.Model.Witness.Columns (rowsOf_sizes)
open ProverAsm.Witness.SmallInput
open ProverAsm.Witness.LayoutHeap (layoutK layoutK_eq)
open ProverAsm.Model.Layout (LayoutRs)

@[expose] public section

/-- The rows of the run. -/
def rows0 : Rows := rowsOf (powIndex 2) (κ := 2) sRun.memory 1 #[sStep]

/-- What is used of the witness `W` of the run. -/
structure Honest (W : Witness) : Prop where
  witness : witness? sInput.prog sInput.input sRun = some W
  layout : buildLayout (bytecodeWords sInput.prog) 2 [1, 0, 0, 0, 0, 0] = some W.layout
  cols : W.cols = colsOf (κ := 2) sRun.memory rows0 W.layout.tableLogHeights

/-- The prover's layout of the run's sizes. Irreducible, so that no unifier evaluates it. -/
@[irreducible] def L1 : LayoutRs := layoutK 1 2 #v[1, 0, 0, 0, 0, 0]

mutual

/-- A coordinate of the layout's model as the balance's model has it: the same `leaf::Coord`. -/
def ofLayout : ProverAsm.Model.Layout.Coord → Coord
  | .const c => .const c
  | .col i => .col i
  | .scaled i c => .scaled i c
  | .prod i j c => .prod i j c
  | .index => .index
  | .pub s => .publicCol s
  | .sum cs => .sum (ofLayoutList cs)

/-- `ofLayout` on a list. -/
def ofLayoutList : List ProverAsm.Model.Layout.Coord → List Coord
  | [] => []
  | c :: cs => ofLayout c :: ofLayoutList cs

end

/-- A block of the layout's model as the balance's model has it. -/
def ofLayoutBlock (b : ProverAsm.Model.Layout.Block) : Block := ⟨b.kappa, b.rows, b.coords.map ofLayout⟩

/-- The sides' blocks, as the kernel evaluates them. -/
def sides0 : List Block × List Block × List Block := (L1.push.map ofLayoutBlock, L1.pull.map ofLayoutBlock, L1.count.map ofLayoutBlock)

/-- A coordinate that is no sum, with its numbers in words. -/
def atomOk : Coord → Bool
  | .const _ => true
  | .col i => decide (i < 2 ^ 64)
  | .scaled i _ => decide (i < 2 ^ 64)
  | .prod i j _ => decide (i < 2 ^ 64) && decide (j < 2 ^ 64)
  | .index => true
  | .publicCol s => decide (s < 2 ^ 64)
  | .sum _ => false

/-- Such a coordinate, or a sum of at most 128 of them. -/
def flatOk : Coord → Bool
  | .sum cs => cs.all atomOk && decide (cs.length ≤ 128)
  | c => atomOk c

/-- A block of at most sixteen such coordinates, with its numbers in bounds. -/
def blockOk (b : Block) : Bool := b.coords.all flatOk && decide (b.coords.length ≤ 16) && decide (b.kappa ≤ 30) && decide (b.rows < 2 ^ 64)

/-- A side of at most 64 such blocks. -/
def sideOk (bs : List Block) : Bool := bs.all blockOk && decide (bs.length ≤ 64)

end

public section

/-! ## The witness -/

theorem counts_small : ProverAsm.Model.End.countsOf #[sStep] = [1, 0, 0, 0, 0, 0] := by decide +kernel

theorem tabs_small : rows0.tabs.toList.map (·.size) = [1, 0, 0, 0, 0, 0] := Eq.trans replay_small.rows counts_small

/-- **The run has a witness.** -/
theorem honest_exists : ∃ W, Honest W := by
  obtain ⟨W, hW⟩ := witness_small
  have hw := hW
  unfold witness? at hW
  rw [ite_eq_left replay_small.boundary] at hW
  dsimp only at hW
  rw [show runSteps (powIndex sRun.logMemorySize) (powIndex sInput.prog.logSize) sInput.prog sRun = some #[sStep] from replay_small.replay] at hW
  dsimp only at hW
  split at hW
  · obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 hW
    have hL : buildLayout (bytecodeWords sInput.prog) 2 (rows0.tabs.toList.map (·.size)) = some L := hL
    rw [tabs_small] at hL
    exact ⟨_, hw, hL, by unfold buildWitness; dsimp only; rfl⟩
  · exact absurd hW (by simp)

variable {W : Witness}

theorem Honest.heights (h : Honest W) : W.layout.tableLogHeights = [0, 0, 0, 0, 0, 9] := by
  obtain ⟨-, -, hH, -⟩ := ProverAsm.Model.Layout.buildLayout_some h.layout
  rw [hH]
  decide +kernel

theorem Honest.cols_size (h : Honest W) : W.cols.size = 210 := by rw [h.cols]; simp [colsOf]

/-- **Each column has at most `2 ^ 15` words.** -/
theorem Honest.col_size (h : Honest W) {i : Nat} (hi : i < W.cols.size) : W.cols[i].size ≤ 2 ^ 15 := by
  have hl : ∀ j, [0, 0, 0, 0, 0, 9].getD j 0 ≤ 9 := fun j ↦ by
    rcases Nat.lt_or_ge j 6 with hj | hj
    · interval_cases j <;> decide
    · rw [List.getD_eq_default _ _ (by simpa using hj)]; decide
  have p : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h ↦ Nat.pow_le_pow_right (by decide) h
  have hc := h.cols
  rw [h.heights] at hc
  have e : W.cols[i] = (colsOf (κ := 2) sRun.memory rows0 [0, 0, 0, 0, 0, 9])[i]'(by rw [← hc]; exact hi) := by simp only [hc]
  rw [e]
  unfold colsOf
  dsimp only
  rw [Array.getElem_ofFn]
  dsimp only
  generalize midStates _ _ = mids
  have hm : rows0.mem.size = 2 ^ 2 := (rowsOf_sizes (powIndex 2) (κ := 2) sRun.memory 1 #[sStep]).1
  have hb : rows0.bc.size = 2 ^ 1 := (rowsOf_sizes (powIndex 2) (κ := 2) sRun.memory 1 #[sStep]).2
  unfold columnAt
  split_ifs
  · rw [Array.size_ofFn]; exact p (by decide)
  · rw [Array.size_ofFn]; exact p (by decide)
  · rw [Array.size_ofFn]; exact p (by decide)
  · rw [hm]; exact p (by decide)
  · rw [hb]; exact p (by decide)
  · unfold qkeccakColumn; dsimp only; rw [Array.size_ofFn]; exact p (by decide)
  · dsimp only
    split_ifs
    · unfold keccakOutColumn; dsimp only; rw [Array.size_ofFn]; exact p (by decide)
    · unfold tableColumn; rw [Array.size_ofFn]; exact p (Nat.le_trans (hl _) (by decide))

/-! ## The sides -/

theorem ofLayoutList_eq : ∀ cs : List ProverAsm.Model.Layout.Coord, ofLayoutList cs = cs.map ofLayout
  | [] => rfl
  | c :: cs => by rw [ofLayoutList, ofLayoutList_eq cs, List.map_cons]

/-- `tables::coord`'s coordinate of a term, in the balance's model. -/
private def termB (t : List Nat × E) : Coord :=
  let c := t.2.c0
  match t.1 with
  | [] => Coord.const c
  | [i] => if c == 1 then .col i else .scaled i c
  | [i, j] => .prod i j c
  | _ => .const 0

private def joinB : List Coord → Coord
  | [t] => t
  | ts => .sum ts

private theorem join_eq (l : List Coord) : (match l with | [t] => t | _ => .sum l) = joinB l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

private theorem coordOfForm_eq (f : Form) : coordOfForm f = joinB ((f.terms.filter fun t ↦ t.2 != 0).map termB) :=
  join_eq ((f.terms.filter fun t : List Nat × E ↦ t.2 != 0).map termB)

private theorem term_eq {t : List Nat × E} (h : t.1.length ≤ 2) : termB t = ofLayout (ProverAsm.Model.Layout.coordTerm t) := by
  obtain ⟨m, c⟩ := t
  match m, h with
  | [], _ => simp only [termB, ProverAsm.Model.Layout.coordTerm, ofLayout]
  | [i], _ =>
    simp only [termB, ProverAsm.Model.Layout.coordTerm, beq_iff_eq]
    split <;> simp only [ofLayout]
  | [i, j], _ => simp only [termB, ProverAsm.Model.Layout.coordTerm, ofLayout]

private theorem offset_eq (base : Nat) {c : ProverAsm.Model.Layout.Coord} (h : isAtom c = true) :
    offsetAtom base (ofLayout c) = ofLayout (ProverAsm.Model.Layout.offsetCoord base c) ∧ offsetCoord base (ofLayout c) = ofLayout (ProverAsm.Model.Layout.offsetCoord base c) := by
  cases c <;> simp [isAtom, ofLayout, offsetAtom, offsetCoord, ProverAsm.Model.Layout.offsetCoord] at h ⊢

/-- The two models of a table's coordinate agree. -/
theorem coord_eq (base : Nat) (f : Form) (hf : ∀ t ∈ f.terms, t.1.length ≤ 2) :
    offsetCoord base (coordOfForm f) = ofLayout (ProverAsm.Model.Layout.offsetCoord base (ProverAsm.Model.Layout.coordOf f)) := by
  have e : (f.terms.filter fun t ↦ t.2 != 0).map termB = ((f.terms.filter fun t ↦ t.2 != 0).map ProverAsm.Model.Layout.coordTerm).map ofLayout := by
    rw [List.map_map]
    exact List.map_congr_left fun t ht ↦ term_eq (hf t (List.mem_filter.mp ht).1)
  have ha : ∀ c ∈ (f.terms.filter fun t ↦ t.2 != 0).map ProverAsm.Model.Layout.coordTerm, isAtom c = true := fun c hc ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact coordTerm_atom t (hf t (List.mem_filter.mp ht).1)
  rw [coordOfForm_eq, e]
  unfold ProverAsm.Model.Layout.coordOf
  generalize (f.terms.filter fun t ↦ t.2 != 0).map ProverAsm.Model.Layout.coordTerm = cs at ha
  have sum : ∀ cs : List ProverAsm.Model.Layout.Coord, (∀ c ∈ cs, isAtom c = true) →
      offsetCoord base (.sum (cs.map ofLayout)) = ofLayout (ProverAsm.Model.Layout.offsetCoord base (.sum cs)) := fun cs ha ↦ by
    simp only [offsetCoord, ProverAsm.Model.Layout.offsetCoord, ofLayout, ofLayoutList_eq, List.map_map]
    exact congrArg Coord.sum (List.map_congr_left fun c hc ↦ (offset_eq base (ha c hc)).1)
  match cs, ha with
  | [], ha => exact sum [] ha
  | [c], ha => exact (offset_eq base (ha c List.mem_cons_self)).2
  | c :: c' :: cs, ha => exact sum (c :: c' :: cs) ha

/-- The two models of a table's block agree. -/
theorem tableBlock_eq {heights rows : List Nat} {b : BusBlock} (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++ (busBlocks heights rows).2.2) :
    tableBlock b = ofLayoutBlock (ProverAsm.Model.Layout.blockOf b) := by
  unfold tableBlock ofLayoutBlock ProverAsm.Model.Layout.blockOf
  simp only [List.map_map, Block.mk.injEq, true_and]
  refine List.map_congr_left fun f hf ↦ coord_eq _ _ fun t ht ↦ ?_
  exact (ProverAsm.Model.Layout.busBlocks_shaped heights rows b hb f hf t
    ((ProverAsm.Model.Layout.Verifier.FormRs.ofForm_perm f).mem_iff.mp ht)).1

private theorem seps : sepState.c0 = sepStateK ∧ sepMem.c0 = sepMemK ∧ sepBytecode.c0 = sepBytecodeK := by decide +kernel

set_option maxRecDepth 100000 in
theorem push_frame : (ProverAsm.Model.Layout.frameworkPush 1 2).map ofLayoutBlock = frameworkPush 2 1 := by
  obtain ⟨h1, h2, h3⟩ := seps
  simp only [ProverAsm.Model.Layout.frameworkPush, ProverAsm.Model.Layout.bytecodeBlock, h1, h2, h3]
  rfl

set_option maxRecDepth 100000 in
theorem pull_frame : (ProverAsm.Model.Layout.frameworkPull 1 2).map ofLayoutBlock = frameworkPull 2 1 := by
  obtain ⟨h1, h2, h3⟩ := seps
  simp only [ProverAsm.Model.Layout.frameworkPull, ProverAsm.Model.Layout.bytecodeBlock, h1, h2, h3]
  rfl

theorem Honest.code (h : Honest W) : W.layout.bytecode = bytecodeWords sInput.prog ∧ W.layout.logBytecode = 1 := witness_layout h.witness

theorem Honest.memory (h : Honest W) : W.layout.logMemory = 2 := (ProverAsm.Model.Layout.buildLayout_some h.layout).2.1

/-- The tables' blocks of the witness's layout are the verifier's. -/
theorem Honest.blocks (h : Honest W) : busBlocks W.layout.tableLogHeights [1, 0, 0, 0, 0, 0] = (W.layout.push, W.layout.pull, W.layout.count) :=
  (ProverAsm.Model.Layout.buildLayout_some h.layout).2.2.2.1

theorem Honest.block_mem (h : Honest W) {b : BusBlock} (hb : b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count) :
    b ∈ (busBlocks W.layout.tableLogHeights [1, 0, 0, 0, 0, 0]).1 ++ (busBlocks W.layout.tableLogHeights [1, 0, 0, 0, 0, 0]).2.1 ++ (busBlocks W.layout.tableLogHeights [1, 0, 0, 0, 0, 0]).2.2 := by
  rw [h.blocks]; exact hb

/-- **The sides' blocks.** -/
theorem Honest.sides (h : Honest W) : sidesOf W.layout = sides0 := by
  have e := ProverAsm.Model.Layout.layoutOf_eq (rows := #v[1, 0, 0, 0, 0, 0]) (show buildLayout (bytecodeWords sInput.prog) 2 (#v[1, 0, 0, 0, 0, 0] : Vector Nat 6).toList = some W.layout from h.layout)
  dsimp only at e
  rw [h.code.2, layoutK_eq, show layoutK 1 2 #v[1, 0, 0, 0, 0, 0] = L1 by unfold L1; rfl] at e
  obtain ⟨-, h1, h2, h3, -⟩ := e
  have t : ∀ {bs : List BusBlock}, (∀ b ∈ bs, b ∈ W.layout.push ++ W.layout.pull ++ W.layout.count) → bs.map tableBlock = (bs.map ProverAsm.Model.Layout.blockOf).map ofLayoutBlock := fun {bs} hs ↦ by
    rw [List.map_map]
    exact List.map_congr_left fun b hb ↦ tableBlock_eq (h.block_mem (hs b hb))
  unfold sidesOf sides0
  rw [h1, h2, h3, h.memory, h.code.2, List.map_append, List.map_append, push_frame, pull_frame, t fun b hb ↦ by simp [hb], t fun b hb ↦ by simp [hb], t fun b hb ↦ by simp [hb]]

theorem sides0_ok : sideOk sides0.1 = true ∧ sideOk sides0.2.1 = true ∧ sideOk sides0.2.2 = true := by decide +kernel

/-! ## The layout's clauses -/

private theorem mu_eq (bs : List Block) : (layout bs).mu = (ProverAsm.Witness.LayoutHeap.stackOffsetsK (bs.map (·.kappa))).2 := by
  rw [← ProverAsm.Witness.LayoutHeap.stackOffsetsK_eq, ProverAsm.Model.Layout.stackOffsetsRs_eq]
  rfl

private theorem mus : (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.2.1.map (·.kappa))).2 = (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.1.map (·.kappa))).2 ∧
    (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.2.2.map (·.kappa))).2 ≤ (ProverAsm.Witness.LayoutHeap.stackOffsetsK (sides0.1.map (·.kappa))).2 := by decide +kernel

theorem sideOk_mem {bs : List Block} (h : sideOk bs = true) : bs.length ≤ 64 ∧ ∀ b ∈ bs, b.coords.length ≤ 16 ∧ b.kappa ≤ 30 ∧ b.rows < 2 ^ 64 ∧ ∀ c ∈ b.coords, flatOk c = true := by
  simp only [sideOk, blockOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, fun b hb ↦ ⟨(h.1 b hb).1.1.2, (h.1 b hb).1.2, (h.1 b hb).2, (h.1 b hb).1.1.1⟩⟩

/-- The sides' lengths. -/
theorem Honest.lengths (h : Honest W) : W.layout.push.length + 3 ≤ 64 ∧ W.layout.pull.length + 3 ≤ 64 ∧ W.layout.count.length ≤ 64 := by
  have e := h.sides
  obtain ⟨h1, h2, h3⟩ := sides0_ok
  rw [← e] at h1 h2 h3
  have h1 := (sideOk_mem h1).1
  have h2 := (sideOk_mem h2).1
  have h3 := (sideOk_mem h3).1
  simp only [sidesOf, List.length_append, List.length_map, frameworkPush, frameworkPull, List.length_cons, List.length_nil] at h1 h2 h3
  omega

/-- **The layout's sizes are in the protocol's bounds.** -/
theorem Honest.bounded (h : Honest W) : LayoutBounded W.layout := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  obtain ⟨s1, s2⟩ := ProverAsm.Bus.X64.Balance.buildLayout_shape h.layout
  have m64 : maxSideBlocks = 64 := rfl
  refine ⟨by rw [h.memory]; decide, by rw [h.code.2]; decide, fun b hb ↦ ?_, by omega, by omega, by omega, ?_, ?_, s1, s2⟩
  · obtain ⟨k1, k2, k3⟩ := sides0_ok
    rw [← h.sides] at k1 k2 k3
    have t : ∀ {bs : List Block}, sideOk bs = true → tableBlock b ∈ bs → b.logRows ≤ 30 := fun hs hm ↦ ((sideOk_mem hs).2 _ hm).2.1
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact t k1 (List.mem_append_right _ (List.mem_map_of_mem hb))
      · exact t k2 (List.mem_append_right _ (List.mem_map_of_mem hb))
    · exact t k3 (List.mem_map_of_mem hb)
  · rw [h.sides, mu_eq, mu_eq]; exact mus.1
  · rw [h.sides, mu_eq, mu_eq]; exact mus.2

/-- **The tables' blocks are the verifier's**, and read columns among the 210. -/
theorem Honest.built (h : Honest W) : LayoutBuilt W.layout 210 :=
  ⟨⟨_, _, h.blocks⟩, fun _ hb ↦ (ProverAsm.Model.Bus.Leaves.busBlocks_cols (h.block_mem hb)).2⟩

/-- The bytecode is 32 words. -/
theorem Honest.code_length (h : Honest W) : W.layout.bytecode.length = 32 := by
  rw [h.code.1, length_bytecodeWords]
  rfl

end

#guard_axioms honest_exists
#guard_axioms Honest.col_size
#guard_axioms Honest.sides
#guard_axioms Honest.bounded
#guard_axioms Honest.built

end ProverAsm.Witness.BusTwo
