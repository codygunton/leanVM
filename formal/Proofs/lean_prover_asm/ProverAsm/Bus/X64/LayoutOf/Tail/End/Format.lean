module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
public import ProverAsm.Bus.X64.LayoutTables.Tables.Assembly
public import ProverAsm.Bus.X64.LayoutTables.Memory.Spec
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Spec
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Spec
public import ProverAsm.Bus.X64.LayoutTables.MemoryCols.Spec
public import ProverAsm.Bus.X64.LayoutTables.Hint.Spec
public import ProverAsm.Bus.X64.LayoutTables.Counted.Exit
public import ProverAsm.Contract.Prove.TablesFrom
import ProverAsm.Heavy

/-!
# `layout_of` meets its contract

`tablesI`: `tables()` meets `TablesSpecI`, from its code, the code of its callees and the runtime's contracts.
`layoutOf_spec`: `layout_of` meets `LayoutOfFormatSpec`, from the code of all its functions, the runtime's contracts and
`LayoutLinked`, the facts of the linked image that `tables()` needs. Open: `grow_one` for forms (`GrowOneSpecFor`) and
`format_inner` (`FormatSpecI`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutTables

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

end

public section

variable [Host] {rt : Runtime} {S Sr Sf Sc : Nat}

/-- **`tables()` meets `TablesSpecI`**: `Sr` bytes of stack for the runtime's functions, `Sf` for `format_inner`. -/
theorem tablesI (P : PlacedT) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hset : MemsetSpec Sr) (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr)
    (hgrow : GrowOneSpecFor formsGrowOneLabel 24 8 rt (Sr + 128)) (hfmt : FormatSpecI rt Sf) (hr : 176 ≤ Sr)
    (h1 : 2 * Sr + 4704 ≤ Sc) (h2 : Sf + 2064 ≤ Sc) : TablesSpecI rt Sc := by
  obtain ⟨⟨_, p⟩, ⟨_, pk⟩, ⟨_, pa⟩, ⟨_, pc⟩, ⟨_, pd⟩, ⟨_, pn⟩, ⟨_, ps⟩, ⟨_, pfa⟩, ⟨_, pdn⟩, ⟨_, pdf⟩, ⟨_, pe⟩, ⟨_, pcm⟩,
    ⟨_, psq⟩, ⟨_, ppr⟩, ⟨_, ppa⟩, ⟨_, pcl⟩, ⟨_, pcc⟩, ⟨_, px⟩, ⟨_, p9⟩, ⟨_, p5⟩, ⟨_, p4⟩, ⟨_, p3⟩, ⟨_, pq⟩, ⟨_, pl⟩,
    ⟨_, pll⟩, ⟨_, pid⟩, ⟨_, pv⟩, ⟨_, pm⟩, ⟨_, pmi⟩, ⟨_, pbc⟩, ⟨_, pmc⟩, ⟨_, ph⟩, ⟨_, phi⟩, ⟨_, pct⟩, ⟨_, prv⟩, ⟨_, pfg⟩⟩
    := P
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
  have hcol : ColSpec rt (Sr + 176) := Col.col_spec pc hmal hmul (by omega)
  have hprod : ProdSpec rt (Sr + 176) := Prod.prod_spec ppr hmal hmul hsq (by omega)
  have hpair : PairSpec rt (Sr + 176) := Pair.pair_spec ppa hgrow (by omega)
  have hdrop : DropFormsSpec rt (Sr + 176) := LayoutOf.DropForms.dropForms_spec pdf hfree (by omega)
  have hext := Extend.spec_extend_spec px hres (Clone.clone_subtree_spec pcl hm hc)
  have hcat := Concat.concat_spec pcc hm hext
  have hcnt := Counted.counted_closure_spec pct hm hext hdrop
  have hadd := FormAdd.formAdd_spec pfa (AddScaled.add_scaled_spec ps hm hc hv hf hmul')
    (LayoutOf.DyingNext.dyingNext_spec pdn hf le_rfl) hf
  have hmem := Memory.memory_spec pm hm hcol hcnt hpair hdrop
  have hfa : flushesArithStack (Sr + 176) = 2 * Sr + 2640 := by
    simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack, specExtendStack]
    omega
  exact Tables.tables_spec p hm hf (hset.up hle) hc hv hres hgrow (by omega) (by omega) (by omega) pk pa pc pd pn ps
    pfa pdn pdf pe pcm psq ppr ppa pcl pcc px p9 p5 p4 p3 pq pl (by unfold verifierKeccakFStack; omega) hfmt h2
    (Hint.columnsHint_spec ph phi) (by unfold columnsHintStack; omega)
    (by unfold keccakLimbStack layoutLimbStack formAddStack; omega) le_rfl pll pid pv (Sc := 152) le_rfl (by omega)
    (by omega) (Bytecode.bytecode_spec pbc hm hf hmul' hsq' hcol hcat hcnt hpair hdrop)
    (MemoryCols.memoryCols_spec pmc hm hf hmem hdrop) hmem
    (MemoryIfAny.memoryIfAny_spec pmi hm hprod hadd hcnt hpair hdrop)

/-- **`layout_of` meets `LayoutOfFormatSpec`**: `Sr` bytes of stack for the runtime's functions, `Sf` for
`format_inner`. For `1280 ≤ Sr ≤ 17424` and a small `Sf`, `Sr + 23040` bytes are sufficient. -/
theorem layoutOf_spec {k : Nat} (hp : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) (P : PlacedL)
    (Q : PlacedT) (hL : LayoutLinked) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr)
    (hgrow : GrowOneSpecFor formsGrowOneLabel 24 8 rt (Sr + 128)) (hfmt : FormatSpecI rt Sf) (hr : 176 ≤ Sr)
    (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S) (h4 : Sf + 2976 ≤ S) : LayoutOfFormatSpec rt S :=
  layoutOf_format' (Sc := S - 912) hp P hmal hcal hre hfree hcpy hmov
    (tablesImageSpec_of hL (tablesI Q hmal hre hfree hset hcpy hmov hgrow hfmt hr (by omega) (by omega))) (by omega)
    (by omega) (by omega)

end

#guard_axioms layoutOf_spec

end ProverAsm.Bus.X64.LayoutOf.Tail.End
