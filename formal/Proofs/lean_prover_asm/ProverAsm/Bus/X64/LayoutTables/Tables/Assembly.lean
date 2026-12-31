module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Exit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Phase1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgLoop
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotLoop
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.PhaseB
public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Phase
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Phase
public import ProverAsm.Bus.X64.LayoutTables.VerifierKeccakF
public import ProverAsm.Bus.X64.LayoutTables.Arith.Run
public import ProverAsm.Bus.X64.LayoutTables.Col.Exit
public import ProverAsm.Bus.X64.LayoutTables.SD.Exit
public import ProverAsm.Bus.X64.LayoutTables.Named.Spec
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Spec
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Spec
public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Bus.X64.LayoutTables.ESquare.Exit
public import ProverAsm.Bus.X64.LayoutTables.Prod.Exit
public import ProverAsm.Bus.X64.LayoutTables.Pair.Spec
public import ProverAsm.Bus.X64.LayoutTables.Clone.Spec
public import ProverAsm.Bus.X64.LayoutTables.Concat.Exit
public import ProverAsm.Bus.X64.LayoutTables.Extend.Exit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Spec
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Spec
public import ProverAsm.Bus.X64.LayoutTables.Cols.N3
public import ProverAsm.Bus.X64.LayoutTables.Cols.N4
public import ProverAsm.Bus.X64.LayoutTables.Cols.N5
public import ProverAsm.Bus.X64.LayoutTables.Cols.N9
public import ProverAsm.Bus.X64.LayoutTables.Limb.Rt
public import ProverAsm.Heavy

/-!
# `tables` from its entry to the return

`toBEnd` runs phase A (`phaseA`, from the entry to `bA`) and phase B (`phaseB1`, `bBC_step`, `msgLoop` and `slotLoop`,
from `bA` to the output loop's head `kH 0`, then `PhaseBRest`, from `kH 0` to `bEnd`). `fromBEnd` runs phases C to H in
order: from `bEnd` (KECCAK's columns split, its `Flushes` at the frame's 88) to the return with `TablesPostI`, or a
stop in `Stp`. `tables_spec` is `TablesTo Stp` from the two, with `PhaseBRest` from the output loop
(`outLoop`). It builds the contracts of the callees with a proof from their code placed: `keccak_f`, `flushes_arith`,
`named`, `col`, `state_derived`, `prod`, `pair`, `<E as Mul>::mul`, `clmul`, `E::square`, `add_scaled`, `<Form as
Add>::add`, `dying_next`, `drop_glue::<[Form]>`, `clone_subtree`, `concat`, `spec_extend`, the four `cols`,
`flushes_keccak`'s closure `placed`, `layout_limb` and the drop glue of `array::IntoIter<Option<Form>, 3>`. The other
callees' contracts are hypotheses.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} [TakesAlloc Stp]
  {k : Nat} {rt : Runtime}
  {S Sr Sn Sc Sp Sa Sl Sd Sb Sm Sk Sx Sq Sz Sy Sf Sg So Sv : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **From phase B's exit to the return**: phases C to H, from `bEnd` to the return or a stop in `Stp`. -/
theorem fromBEnd (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec rt Sr)
    (hSr : Sr + 2064 ≤ S) (hdrop : DropFormsSpec rt Sg) (hSg : Sg + 2064 ≤ S) (hkf : VerifierKeccakFSpec)
    (hSk' : verifierKeccakFStack + 2064 ≤ S) (hnamed : NamedTo Stp rt Sn) (hSn : namedStack Sn + 2064 ≤ S)
    (hfa : FlushesArithTo Stp rt Sz) (hSz : flushesArithStack Sz + 2064 ≤ S) (hc9 : ColsSpec 9 Sc)
    (hc5 : ColsSpec 5 Sc) (hc4 : ColsSpec 4 Sc) (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S)
    (hprod : ProdTo Stp rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddTo Stp rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColTo Stp rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedTo Stp rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeTo Stp rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsTo Stp rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hmem : MemoryTo Stp rt Sy) (hSy : memoryStack Sy 0 + 2064 ≤ S)
    (hcl : Clone.CloneSubtreeTo Stp rt Sk) (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S) (hcc : ConcatFormsTo Stp rt Sx)
    (hSx : concatFormsStack Sx 0 + 2064 ≤ S) (hpair : PairTo Stp rt Sq) (hSq : Sq + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) :
    Eventually (step1 Host.exe) (Done Stp rt S σ0 m0) st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseC (Stp := Stp) hp hmal hset hSr hkf hSk' hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (phaseD hp hmal hset hSr hnamed hSn hfa hSz hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (phaseE hp hnamed hSn hc5 hc3 hSc hmal hset hSr hcol hSl hsd hSd hbc hSb hmc hSm hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (phaseF hp hnamed hSn hc4 hc3 hSc hmal hset hSr hprod hSp hadd hSa hcol hSl hsd hSd hbc
    hSb hmc hSm hmem hSy hdrop hSg hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact phaseG hp hnamed hSn hc9 hc5 hSc hmal hfree hset hSr hdrop hSg hprod hSp hadd hSa hcol hSl hsd hSd hbc hSb hmc
    hSm hcl hSk hcc hSx hpair hSq hpre hA

/-- **The rest of phase B**: from the output loop's head `kH 0` (`slotLoop`'s exit, the message and value slot
cells written), in a state with `TablesPreI`, the run reaches phase B's exit `bEnd` (KECCAK's columns split, its
`Flushes` at the frame's 88) or a stop in `Stp`. -/
def PhaseBRest (Stp : MachineState → Prop) (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ0 m0 (g : Nat → BitVec 64) (st : MachineState), TablesPreI rt S σ0 m0 →
    AtT k S σ0 m0 (kH 0) (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g st →
    Eventually (step1 Host.exe)
      (fun st' => Stp st' ∨ ∃ g', AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g' st') st

/-- **Phases A and B**: from `tables`' entry, in a state with `TablesPreI`, the run reaches phase B's exit `bEnd` or a
stop in `Stp`, given the rest of phase B (`PhaseBRest`). -/
theorem toBEnd (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sg) (hSg : Sg + 2064 ≤ S) (hfmt : FormatTo Stp rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S) (hc4 : ColsSpec 4 Sc) (hSc : Sc + 2064 ≤ S)
    (hcol : ColTo Stp rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedTo Stp rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeTo Stp rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hlimb : KeccakLimbTo Stp rt So)
    (hSo : keccakLimbStack So + 2064 ≤ S) (hprod : ProdTo Stp rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemoryTo Stp rt Sy)
    (hSy : memoryStack Sy 1 + 2064 ≤ S) (hvc : ValueColumnSpec Sv) (hSv : Sv + 2064 ≤ S) (hfree : FreeSpec rt Sr)
    (hB : PhaseBRest Stp k rt S) (hpre : TablesPreI rt S σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st => Stp st ∨ ∃ g, AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseA hp hmal hSr hcpy hSr hfmt hSf hhint hSh hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (phaseB1 hp hc4 hSc hcol hSl hmal hSr hsd hSd hbc hSb hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (bBC_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (msgLoop hp hlimb hSo hmal hSr hprod hSp hmem hSy hdrop hSg hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (slotLoop hp hvc hSv hmal hSr hfree hSr hprod hSp hmem hSy hdrop hSg hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact hB σ0 m0 g st hpre hA

omit [Host] in
/-- The stack `flushes_arith` gives its callees `col` and `state_derived`, and `drop_glue::<[Form]>`, within its own. -/
theorem fa_callees (Sr : Nat) :
    Sr + 64 + 688 ≤ flushesArithStack Sr ∧ Sr + 128 + 688 ≤ flushesArithStack Sr ∧
      Sr + 80 + 688 ≤ flushesArithStack Sr := by
  simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack, specExtendStack]
  omega

omit [Host] in
/-- **The callees' stacks**: with `flushes_arith`'s stack for `Sr` bytes of the runtime's within `S - 2064`, so is
every other callee's that `tables_spec` builds from `Sr`. -/
theorem tables_stacks {Sr S : Nat} (h : flushesArithStack Sr + 2064 ≤ S) :
    Sr + 2064 ≤ S ∧ Sr + 64 + 2064 ≤ S ∧ Sr + 80 + 2064 ≤ S ∧ Sr + 128 + 2064 ≤ S ∧ Sr + 144 + 2064 ≤ S ∧
      namedStack Sr + 2064 ≤ S ∧ formAddStack Sr + 2064 ≤ S ∧ bytecodeStack Sr 0 + 2064 ≤ S ∧
      memoryColsStack Sr 0 + 2064 ≤ S ∧ memoryStack Sr 0 + 2064 ≤ S ∧ memoryStack Sr 1 + 2064 ≤ S ∧
      Clone.cloneStack Sr 0 + 2064 ≤ S ∧ concatFormsStack Sr 0 + 2064 ≤ S ∧ memoryIfAnyStack Sr 1 + 2064 ≤ S ∧
      keccakPlacedStack (Sr + 496) + 2064 ≤ S := by
  simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack, specExtendStack,
    namedStack, formAddStack, Clone.cloneStack, concatFormsStack, memoryIfAnyStack, keccakPlacedStack] at h ⊢
  omega

/-- **`tables_spec` for each set `Stp` of stops that has the failed allocations.** -/
theorem tables_to (hp : Placed code k)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr)
    (hmm : MemmoveSpec rt Sr) (hres : Wide Stp → VerifierReserveSpec rt Sr 24)
    (hgrow : FormsGrowTo Stp rt Sg) (hSg : Sg + 48 ≤ Sr)
    (hR : 176 ≤ Sr) (hS : flushesArithStack Sr + 2064 ≤ S)
    {kf ka kc kd kn ks kfa kdn kdf ke kcm ksq kpr kpa kcl kcc kx k9 k5 k4 k3 kq : Nat}
    (hpk : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf)
    (hpa : Placed ProverX64V3Clmul.Verifier.LayoutFlushesArith.code ka)
    (hpc : Placed ProverX64V3Clmul.Verifier.LayoutCol.code kc)
    (hpd : Placed ProverX64V3Clmul.Verifier.FlushesStateDerived.code kd)
    (hpn : Placed ProverX64V3Clmul.Verifier.TablesClosure1.code kn)
    (hps : Placed ProverX64V3Clmul.Verifier.FormAddScaled.code ks)
    (hpfa : Placed ProverX64V3Clmul.Verifier.AddAdd.code kfa)
    (hpdn : Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code kdn)
    (hpdf : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code kdf)
    (hpe : Placed ProverX64V3Clmul.Verifier.MulMul.code ke)
    (hpcm : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kcm)
    (hpsq : Placed ProverX64V3Clmul.Verifier.ESquare.code ksq)
    (hppr : Placed ProverX64V3Clmul.Verifier.LayoutProd.code kpr)
    (hppa : Placed ProverX64V3Clmul.Verifier.FlushesPair.code kpa)
    (hpcl : Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code kcl)
    (hpcc : Placed ProverX64V3Clmul.Verifier.LayoutFormConcat.code kcc)
    (hpx : Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code kx)
    (hp9 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure04.code k9)
    (hp5 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure03.code k5)
    (hp4 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure02.code k4)
    (hp3 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure0.code k3)
    (hpq : Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code kq)
    {kl : Nat} (hpl : Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code kl)
    (hSk' : verifierKeccakFStack + 2064 ≤ S) (hfmt : FormatTo Stp rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S)
    (hSo : keccakLimbStack So + 2064 ≤ S) (hSro : formAddStack Sr ≤ So)
    {kll kid : Nat} (hpll : Placed ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code kll)
    (hpid : Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code kid)
    {kv : Nat} (hpv : Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code kv)
    (hSc9 : 152 ≤ Sc) (hSc : Sc + 2064 ≤ S)
    (hScA : Sc + 688 ≤ flushesArithStack Sr) (hbc : BytecodeTo Stp rt Sr) (hmc : MemoryColsTo Stp rt Sr)
    (hmem : MemoryTo Stp rt Sr) (hmia : MemoryIfAnyTo Stp rt Sr) :
    TablesTo Stp rt S := by
  obtain ⟨hS0, hS64, hS80, hS128, hS144, hSn, hSa, hSb, hSm, hSy0, hSy1, hSk, hSx, hSi, hSq⟩ := tables_stacks hS
  obtain ⟨hlA, hdA, hxA⟩ := fa_callees Sr
  have hc9 : ColsSpec 9 Sc := Cols.N9.cols9_spec hp9 hSc9
  have hc5 : ColsSpec 5 Sc := Cols.N5.cols5_spec hp5 (by omega)
  have hc4 : ColsSpec 4 Sc := Cols.N4.cols4_spec hp4 (by omega)
  have hc3 : ColsSpec 3 Sc := Cols.N3.cols3_spec hp3 (by omega)
  have hmul : EMulSpec Sr :=
    EMul.emul_spec hpe (Clmul.clmul_spec hpcm (show 48 ≤ Sr - 128 by omega)) (show Sr - 128 + 128 ≤ Sr by omega)
  have hpair : PairTo Stp rt Sr := Pair.pair_to hppa hgrow hSg
  have hcol : ColTo Stp rt (Sr + 64) := Col.col_to hpc hmal hmul le_rfl
  have hsd : StateDerivedTo Stp rt (Sr + 128) := SD.state_derived_to hpd hmal hpair le_rfl
  have hprod : ProdTo Stp rt (Sr + 144) :=
    Prod.prod_to hppr hmal hmul (ESquare.esquare_spec hpsq (by omega)) le_rfl
  have hcl : Clone.CloneSubtreeTo Stp rt Sr := Clone.clone_subtree_to hpcl hmal hcpy
  have hcc : ConcatFormsTo Stp rt Sr := Concat.concat_to hpcc hmal (Extend.spec_extend_to hpx hres hcl)
  have hads : AddScaledTo Stp rt Sr := AddScaled.add_scaled_to hps hmal hcpy hmm hfree hmul
  have hdn : LayoutOf.DyingNext.DyingNextSpec rt (Sr + 64) := LayoutOf.DyingNext.dyingNext_spec hpdn hfree le_rfl
  have hadd : FormAddTo Stp rt Sr := FormAdd.formAdd_to hpfa hads hdn hfree
  have hdrop : DropFormsSpec rt (Sr + 80) := LayoutOf.DropForms.dropForms_spec hpdf hfree le_rfl
  have hnamed : NamedTo Stp rt Sr := Named.named_to hpn (hpn.label (j := 0) rfl) hmal hcpy
  have hfa : FlushesArithTo Stp rt Sr :=
    Arith.flushesArith_to hpa hc9 hc3 hScA hcol hlA hmal hsd hdA hbc hmc hadd hads hfree hmem hdrop hxA
  have hSl : layoutLimbStack So + 2064 ≤ S := by unfold keccakLimbStack at hSo; omega
  have hSro' : Sr + 496 ≤ So := hSro
  have hll : LayoutLimbTo Stp rt So :=
    LL.layoutLimb_to hpll hmal (by omega) hdn (by omega) hadd hSro
      (IterDrop.intoIterDropEmpty_spec (S := 72) hpid) (by omega) le_rfl
  have hlimb : KeccakLimbTo Stp rt So :=
    Limb.keccakLimb_to_rt hpl hps hpfa hpdn hpe hpcm hpv hpll hpid hmal hfree hcpy hmm hR hSro
  have hB : PhaseBRest Stp k rt S := fun _ _ _ _ hpre hA =>
    outLoop hp hll hSl hprod hS144 hpq hps hpfa hpdn hpe hpcm hmal hfree hcpy hmm hR hSq hmem hSy1 hmia hSi hdrop
      hS80 hpre hA
  intro σ0 m0 hpre
  rw [show Kraken.label! tablesLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl, Nat.add_zero]
  refine Eventually.bind (toBEnd hp hmal hcpy hS0 hdrop hS80 hfmt hSf hhint hSh hc4 hSc hcol hS64 hsd hS128 hbc hSb
    hlimb hSo hprod hS144 hmem hSy1 (VC.valueColumn_spec hpv) hS0 hfree hB hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact fromBEnd hp hmal hfree hset hS0 hdrop hS80 (verifierKeccakF_spec hpk) hSk' hnamed hSn hfa hS hc9 hc5 hc4 hc3
    hSc hprod hS144 hadd hSa hcol hS64 hsd hS128 hbc hSb hmc hSm hmem hSy0 hcl hSk hcc hSx hpair hS0 hpre hA

/-- **`tables` meets `TablesSpecI`**, given the code of `tables` and of its callees placed, and the contracts not
proved here: the runtime's (`malloc`, `free`, `memset`, `memcpy`, `memmove`, `reserve` and `grow_one`),
`format_inner`'s, and the `bytecode`, `memory_cols`, `memory` and `memory_if_any` methods'.
`limb` and `layout_limb` run within `So` (`add`'s stack for `Sr` within `So`). Every callee with a contract proved
here runs within `Sr` bytes of stack plus its own frames (`placed` within `Sr + 496`); `flushes_arith`'s stack for
`Sr` is within `S - 2064`; the four `cols` run within `Sc ≥ 152` (`cols9_spec`'s frame, the largest). -/
theorem tables_spec (hp : Placed code k)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr)
    (hmm : MemmoveSpec rt Sr) (hres : VerifierReserveSpec rt Sr 24)
    (hgrow : ProverAsm.Statement.RawVec.GrowOneSpecFor formsGrowOneLabel 24 8 rt Sg) (hSg : Sg + 48 ≤ Sr)
    (hR : 176 ≤ Sr) (hS : flushesArithStack Sr + 2064 ≤ S)
    {kf ka kc kd kn ks kfa kdn kdf ke kcm ksq kpr kpa kcl kcc kx k9 k5 k4 k3 kq : Nat}
    (hpk : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf)
    (hpa : Placed ProverX64V3Clmul.Verifier.LayoutFlushesArith.code ka)
    (hpc : Placed ProverX64V3Clmul.Verifier.LayoutCol.code kc)
    (hpd : Placed ProverX64V3Clmul.Verifier.FlushesStateDerived.code kd)
    (hpn : Placed ProverX64V3Clmul.Verifier.TablesClosure1.code kn)
    (hps : Placed ProverX64V3Clmul.Verifier.FormAddScaled.code ks)
    (hpfa : Placed ProverX64V3Clmul.Verifier.AddAdd.code kfa)
    (hpdn : Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code kdn)
    (hpdf : Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code kdf)
    (hpe : Placed ProverX64V3Clmul.Verifier.MulMul.code ke)
    (hpcm : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kcm)
    (hpsq : Placed ProverX64V3Clmul.Verifier.ESquare.code ksq)
    (hppr : Placed ProverX64V3Clmul.Verifier.LayoutProd.code kpr)
    (hppa : Placed ProverX64V3Clmul.Verifier.FlushesPair.code kpa)
    (hpcl : Placed ProverX64V3Clmul.Verifier.FieldEGlobal.code kcl)
    (hpcc : Placed ProverX64V3Clmul.Verifier.LayoutFormConcat.code kcc)
    (hpx : Placed ProverX64V3Clmul.Verifier.LayoutFormSpecExtend.code kx)
    (hp9 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure04.code k9)
    (hp5 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure03.code k5)
    (hp4 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure02.code k4)
    (hp3 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure0.code k3)
    (hpq : Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure8.code kq)
    {kl : Nat} (hpl : Placed ProverX64V3Clmul.Verifier.FlushesKeccakClosure6.code kl)
    (hSk' : verifierKeccakFStack + 2064 ≤ S) (hfmt : FormatSpecI rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S)
    (hSo : keccakLimbStack So + 2064 ≤ S) (hSro : formAddStack Sr ≤ So)
    {kll kid : Nat} (hpll : Placed ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code kll)
    (hpid : Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code kid)
    {kv : Nat} (hpv : Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code kv)
    (hSc9 : 152 ≤ Sc) (hSc : Sc + 2064 ≤ S)
    (hScA : Sc + 688 ≤ flushesArithStack Sr) (hbc : BytecodeSpec rt Sr) (hmc : MemoryColsSpec rt Sr)
    (hmem : MemorySpec rt Sr) (hmia : MemoryIfAnySpec rt Sr) :
    TablesSpecI rt S :=
  TablesTo.iff.mp (tables_to hp hmal hfree hset hcpy hmm (fun _ ↦ hres) (FormsGrowTo.iff.mpr hgrow) hSg hR hS hpk hpa
    hpc hpd hpn hps hpfa hpdn hpdf hpe hpcm hpsq hppr hppa hpcl hpcc hpx hp9 hp5 hp4 hp3 hpq hpl hSk'
    (FormatTo.iff.mpr hfmt) hSf hhint hSh hSo hSro hpll hpid hpv hSc9 hSc hScA (BytecodeTo.iff.mpr hbc)
    (MemoryColsTo.iff.mpr hmc) (MemoryTo.iff.mpr hmem) (MemoryIfAnyTo.iff.mpr hmia))

end

end

#guard_axioms tables_spec

end ProverAsm.Bus.X64.LayoutTables.Tables
