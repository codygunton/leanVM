module

public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Model.Bus.Leaves.Witness
public import ProverAsm.Model.Layout.LayoutOf
import ProverAsm.Heavy

/-!
# The sides of the bus in the two models of a layout

The model of `layout_of` and the model of `prove_balance` have a type of coordinates each. `sides_eq`: the sides that `prove_balance` takes are the blocks of `layout_of`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Model.Bus.Balance ProverAsm.Contract.Bus.Balance
open ProverAsm.Model.Bus.Leaves (isAtom coordTerm_atom)

@[expose] public section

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

end

public section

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

set_option maxRecDepth 100000

/-- The framework's blocks of the two models agree. -/
theorem push_frame (lb lm : Nat) : (ProverAsm.Model.Layout.frameworkPush lb lm).map ofLayoutBlock = frameworkPush lm lb := by
  obtain ⟨h1, h2, h3⟩ := seps
  simp only [ProverAsm.Model.Layout.frameworkPush, ProverAsm.Model.Layout.bytecodeBlock, h1, h2, h3]
  rfl

theorem pull_frame (lb lm : Nat) : (ProverAsm.Model.Layout.frameworkPull lb lm).map ofLayoutBlock = frameworkPull lm lb := by
  obtain ⟨h1, h2, h3⟩ := seps
  simp only [ProverAsm.Model.Layout.frameworkPull, ProverAsm.Model.Layout.bytecodeBlock, h1, h2, h3]
  rfl

/-- **The three sides of the bus** are those of the `Layout` that `layout_of` makes for the sizes. -/
theorem sides_eq {bytecode : List K} {logMemory : Nat} {rows : Vector Nat 6} {L : Layout} (h : buildLayout bytecode logMemory rows.toList = some L) :
    let R := ProverAsm.Model.Layout.layoutOf L.logBytecode logMemory rows
    sidesOf L = (R.push.map ofLayoutBlock, R.pull.map ofLayoutBlock, R.count.map ofLayoutBlock) := by
  obtain ⟨-, h1, h2, h3, -⟩ := ProverAsm.Model.Layout.layoutOf_eq h
  obtain ⟨-, hm, -, hb, -⟩ := ProverAsm.Model.Layout.buildLayout_some h
  have t : ∀ {bs : List BusBlock}, (∀ b ∈ bs, b ∈ L.push ++ L.pull ++ L.count) → bs.map tableBlock = (bs.map ProverAsm.Model.Layout.blockOf).map ofLayoutBlock := fun {bs} hs ↦ by
    rw [List.map_map]
    refine List.map_congr_left fun b hx ↦ tableBlock_eq (heights := L.tableLogHeights) (rows := rows.toList) ?_
    rw [hb]
    exact hs b hx
  intro R
  unfold sidesOf
  rw [h1, h2, h3, hm, List.map_append, List.map_append, push_frame, pull_frame, t fun b hb ↦ by simp [hb], t fun b hb ↦ by simp [hb], t fun b hb ↦ by simp [hb]]

end

#guard_axioms sides_eq

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
