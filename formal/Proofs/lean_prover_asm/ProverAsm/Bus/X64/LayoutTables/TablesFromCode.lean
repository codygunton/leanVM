module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Assembly
public import ProverAsm.Bus.X64.LayoutTables.Memory.Spec
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Spec
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Spec
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Spec
public import ProverAsm.Bus.X64.LayoutTables.Hint.Spec
public import ProverAsm.Bus.X64.LayoutTables.Counted.Exit
public import ProverAsm.Bus.X64.LayoutTables.Pair.GrowOne
public import ProverAsm.Bus.X64.LayoutTables.FormatOf
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Heavy

/-!
# `tables()` meets its contract

`tablesI`: `tables()` meets `TablesSpecI`, from its code, the code of its callees (`PlacedT`) and the runtime's
contracts. No callee's contract is a hypothesis. `TablesSpecI`'s precondition contains `LayoutLinked`, the facts of the
linked image that the code needs.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64
open ProverAsm.Runtime

@[expose] public section

/-- **The code of `tables()` and of its callees** is in the program. -/
structure PlacedT [Host] : Prop where
  tables : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTables.code k
  keccakF : ∃ k, Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k
  arith : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFlushesArith.code k
  col : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutCol.code k
  stateDerived : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesStateDerived.code k
  named : ∃ k, Placed ProverX64V3Clmul.Verifier.TablesClosure1.code k
  addScaled : ∃ k, Placed ProverX64V3Clmul.Verifier.FormAddScaled.code k
  formAdd : ∃ k, Placed ProverX64V3Clmul.Verifier.AddAdd.code k
  dyingNext : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code k
  dropForms : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k
  mul : ∃ k, Placed ProverX64V3Clmul.Verifier.MulMul.code k
  clmul : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldClmul.code k
  square : ∃ k, Placed ProverX64V3Clmul.Verifier.ESquare.code k
  prod : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutProd.code k
  pair : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesPair.code k
  clone : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code k
  concat : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormConcat.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code k
  cols9 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure04.code k
  cols5 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure03.code k
  cols4 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure02.code k
  cols3 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutColsClosure0.code k
  slot : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code k
  limb : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code k
  layoutLimb : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code k
  iterDrop : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code k
  valueColumn : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code k
  memory : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemory.code k
  memoryIfAny : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemoryIfAny.code k
  bytecode : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesBytecode.code k
  memoryCols : ∃ k, Placed ProverX64V3Clmul.Verifier.FlushesMemoryCols.code k
  hint : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint.code k
  hintInner : ∃ k, Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code k
  counted : ∃ k, Placed ProverX64V3Clmul.Verifier.CountedClosure0.code k
  reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k
  finish : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  formsGrow : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormGrowOne.code k
  format : ProverAsm.Runtime.X64.Fmt.FmtPlaced

end

public section

variable [Host] {Stp : MachineState → Prop} [TakesAlloc Stp] {rt : Runtime} {S Sr Sc : Nat}

/-- **`tablesI` for each set `Stp` of stops that has the failed allocations.** -/
theorem tablesTo (P : PlacedT) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hmov : MemmoveSpec rt Sr)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 4704 ≤ Sc) : TablesTo Stp rt Sc := by
  obtain ⟨⟨_, p⟩, ⟨_, pk⟩, ⟨_, pa⟩, ⟨_, pc⟩, ⟨_, pd⟩, ⟨_, pn⟩, ⟨_, ps⟩, ⟨_, pfa⟩, ⟨_, pdn⟩, ⟨_, pdf⟩, ⟨_, pe⟩, ⟨_, pcm⟩,
    ⟨_, psq⟩, ⟨_, ppr⟩, ⟨_, ppa⟩, ⟨_, pcl⟩, ⟨_, pcc⟩, ⟨_, px⟩, ⟨_, p9⟩, ⟨_, p5⟩, ⟨_, p4⟩, ⟨_, p3⟩, ⟨_, pq⟩, ⟨_, pl⟩,
    ⟨_, pll⟩, ⟨_, pid⟩, ⟨_, pv⟩, ⟨_, pm⟩, ⟨_, pmi⟩, ⟨_, pbc⟩, ⟨_, pmc⟩, ⟨_, ph⟩, ⟨_, phi⟩, ⟨_, pct⟩, ⟨_, prv⟩, ⟨_, pfg⟩,
    ⟨_, pg⟩, pft⟩ := P
  have hgrow : FormsGrowTo Stp rt (Sr + 128) := Pair.forms_to pg pfg hmal hre le_rfl
  have hfmt : FormatTo Stp rt (Sr + 400) := formatSpecI_to pft hmal hre hcpy le_rfl (by omega)
  have hle : Sr ≤ Sr + 176 := Nat.le_add_right _ _
  have hm := hmal.up hle
  have hf := hfree.up hle
  have hc := hcpy.up hle
  have hv := hmov.up hle
  have hres : VerifierReserveSpec rt (Sr + 176) 24 := fun σ h ↦
    ProverAsm.Runtime.X64.ReserveVerifier.reserve_verifier_spec prv pfg hmal hre (by omega) (by decide) σ h
  have hclm := Clmul.clmul_spec pcm (S := 48) le_rfl
  have hmul : EMulSpec Sr := EMul.emul_spec pe hclm hr
  have hmul' : EMulSpec (Sr + 176) := EMul.emul_spec pe hclm (by omega)
  have hsq : ESquareSpec Sr := ESquare.esquare_spec psq (by omega)
  have hsq' : ESquareSpec (Sr + 176) := ESquare.esquare_spec psq (by omega)
  have hcol : ColTo Stp rt (Sr + 176) := Col.col_to pc hmal hmul (by omega)
  have hprod : ProdTo Stp rt (Sr + 176) := Prod.prod_to ppr hmal hmul hsq (by omega)
  have hpair : PairTo Stp rt (Sr + 176) := Pair.pair_to ppa hgrow (by omega)
  have hdrop : DropFormsSpec rt (Sr + 176) := LayoutOf.DropForms.dropForms_spec pdf hfree (by omega)
  have hext : SpecExtendTo Stp rt (Sr + 176) := Extend.spec_extend_to px (fun _ => hres)
      (Clone.clone_subtree_to pcl hm hc)
  have hcat : ConcatFormsTo Stp rt (Sr + 176) := Concat.concat_to pcc hm hext
  have hcnt : CountedClosureTo Stp rt (Sr + 176) := Counted.counted_closure_to pct hm hext hdrop
  have hadd : FormAddTo Stp rt (Sr + 176) := FormAdd.formAdd_to pfa (AddScaled.add_scaled_to ps hm hc hv hf hmul')
    (LayoutOf.DyingNext.dyingNext_spec pdn hf le_rfl) hf
  have hmem : MemoryTo Stp rt (Sr + 176) := Memory.memory_to pm hm hcol hcnt hpair hdrop
  have hfa : flushesArithStack (Sr + 176) = 2 * Sr + 2640 := by
    simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack, specExtendStack]
    omega
  exact Tables.tables_to p hm hf (hset.up hle) hc hv (fun _ => hres) hgrow (by omega) (by omega) (by omega) pk pa pc
      pd pn ps
    pfa pdn pdf pe pcm psq ppr ppa pcl pcc px p9 p5 p4 p3 pq pl (by unfold verifierKeccakFStack; omega) hfmt
    (by omega) (Hint.columnsHint_spec ph phi) (by unfold columnsHintStack; omega)
    (by unfold keccakLimbStack layoutLimbStack formAddStack; omega) le_rfl pll pid pv (Sc := 152) le_rfl (by omega)
    (by omega) (Bytecode.bytecode_to pbc hm hf hmul' hsq' hcol hcat hcnt hpair hdrop)
    (MemoryCols.memoryCols_to pmc hm hf hmem hdrop) hmem
    (MemoryIfAny.memoryIfAny_to pmi hm hprod hadd hcnt hpair hdrop)

/-- **`tables()` meets `TablesSpecI`**: `Sr` bytes of stack for the runtime's functions. -/
theorem tablesI (P : PlacedT) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hmov : MemmoveSpec rt Sr)
    (hr : 176 ≤ Sr) (h1 : 2 * Sr + 4704 ≤ Sc) : TablesSpecI rt Sc :=
  TablesTo.iff.mp (tablesTo P hmal hre hfree hset hcpy hmov hr h1)

end

#guard_axioms tablesI

end ProverAsm.Bus.X64.LayoutTables
