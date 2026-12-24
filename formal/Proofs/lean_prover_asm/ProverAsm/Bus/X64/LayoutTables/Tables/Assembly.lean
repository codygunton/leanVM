module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Phase
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Phase
public import ProverAsm.Bus.X64.LayoutTables.VerifierKeccakF
public import ProverAsm.Bus.X64.LayoutTables.Arith.Run
public import ProverAsm.Bus.X64.LayoutTables.Col.Exit
public import ProverAsm.Bus.X64.LayoutTables.SD.Exit
public import ProverAsm.Bus.X64.LayoutTables.Cols.N3
public import ProverAsm.Bus.X64.LayoutTables.Cols.N4
public import ProverAsm.Bus.X64.LayoutTables.Cols.N5
public import ProverAsm.Bus.X64.LayoutTables.Cols.N9
public import ProverAsm.Heavy

/-!
# `tables` from phase B's exit to the return

`fromBEnd` runs phases C to H in order: from `bEnd` (KECCAK's columns split, its `Flushes` at the frame's 88) to
the return with `TablesPost`, or a stop entry. `tables_spec` is `TablesSpec` from phases A and B as a hypothesis
(`ToBEnd`: from the entry to `bEnd`, or a stop entry) and the callees' contracts; `keccak_f`'s is
`verifierKeccakF_spec`, `flushes_arith`'s `flushesArith_spec` (its `col` and `state_derived` by `col_spec` and
`state_derived_spec`) and the four `cols`' `cols3_spec` to `cols9_spec`, given their code placed.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k kf : Nat} {rt : Runtime}
  {S Sr Sn Sc Sp Sa Sl Sd Sb Sm Sk Sx Sq Sz Sy Sf : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **From phase B's exit to the return**: phases C to H, from `bEnd` to the return or a stop entry. -/
theorem fromBEnd (hp : Placed code k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr)
    (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hkf : VerifierKeccakFSpec)
    (hSk' : verifierKeccakFStack + 2064 ≤ S) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S)
    (hfa : FlushesArithSpec rt Sz) (hSz : flushesArithStack Sz + 2064 ≤ S) (hc9 : ColsSpec 9 Sc)
    (hc5 : ColsSpec 5 Sc) (hc4 : ColsSpec 4 Sc) (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hmem : MemorySpec rt Sy) (hSy : memoryStack Sy 0 + 2064 ≤ S)
    (hcl : Clone.CloneSubtreeSpec rt Sk) (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S) (hcc : ConcatFormsSpec rt Sx)
    (hSx : concatFormsStack Sx 0 + 2064 ≤ S) (hpair : PairSpec rt Sq) (hSq : Sq + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseC hp hmal hset hSr hkf hSk' hpre hA) fun st h => ?_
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
    hSb hmc hSm hmem hSy hdrop hSr hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact phaseG hp hnamed hSn hc9 hc5 hSc hmal hfree hset hdrop hSr hprod hSp hadd hSa hcol hSl hsd hSd hbc hSb hmc
    hSm hcl hSk hcc hSx hpair hSq hpre hA

/-- **Phases A and B**: from `tables`' entry, in a state with `TablesPre`, the run reaches phase B's exit `bEnd`
(KECCAK's columns split, its `Flushes` at the frame's 88) or a stop entry. -/
def ToBEnd (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ0 m0, TablesPre rt S σ0 m0 → Eventually (step1 Host.exe)
    (fun st => AtStop st ∨ ∃ g, AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st)
    ⟨m0, Kraken.label! tablesLabel⟩

omit [Host] in
/-- The stack `flushes_arith` gives its callees `col` and `state_derived`, and `drop_glue::<[Form]>`, within its own. -/
theorem fa_callees (Sr : Nat) :
    Sr + 64 + 688 ≤ flushesArithStack Sr ∧ Sr + 128 + 688 ≤ flushesArithStack Sr ∧ Sr + 688 ≤ flushesArithStack Sr := by
  simp only [flushesArithStack, memoryColsStack, memoryStack, bytecodeStack, countedClosureStack, specExtendStack]
  omega

/-- **`tables` meets `TablesSpec`**, given phases A and B (`ToBEnd`), the code of `keccak_f`, `flushes_arith`, `col`,
`state_derived` and the four `cols` placed, and the other callees' contracts; `flushes_arith`'s for `Sr` bytes of
stack, the `cols`' for `Sc ≥ 152` (`cols9_spec`'s frame, the largest). -/
theorem tables_spec (hp : Placed code k) (hAB : ToBEnd k rt S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpk : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf) (hSk' : verifierKeccakFStack + 2064 ≤ S)
    (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S)
    {ka kc kd : Nat} (hpa : Placed ProverX64V3Clmul.Verifier.LayoutFlushesArith.code ka)
    (hpc : Placed ProverX64V3Clmul.Verifier.LayoutCol.code kc)
    (hpd : Placed ProverX64V3Clmul.Verifier.FlushesStateDerived.code kd) (hmul : EMulSpec Sr)
    (hpairR : PairSpec rt Sr) (hbcR : BytecodeSpec rt Sr) (hmcR : MemoryColsSpec rt Sr) (haddR : FormAddSpec rt Sr)
    (hads : AddScaledSpec rt Sr) (hmemR : MemorySpec rt Sr) (hSz : flushesArithStack Sr + 2064 ≤ S)
    (hScA : Sc + 688 ≤ flushesArithStack Sr) {k9 k5 k4 k3 : Nat}
    (hp9 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure04.code k9)
    (hp5 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure03.code k5)
    (hp4 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure02.code k4)
    (hp3 : Placed ProverX64V3Clmul.Verifier.LayoutColsClosure0.code k3) (hSc9 : 152 ≤ Sc) (hSc : Sc + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hmem : MemorySpec rt Sy) (hSy : memoryStack Sy 0 + 2064 ≤ S)
    (hcl : Clone.CloneSubtreeSpec rt Sk) (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S) (hcc : ConcatFormsSpec rt Sx)
    (hSx : concatFormsStack Sx 0 + 2064 ≤ S) (hpair : PairSpec rt Sq) (hSq : Sq + 2064 ≤ S) :
    TablesSpec rt S := by
  obtain ⟨hlA, hdA, hxA⟩ := fa_callees Sr
  have hc9 : ColsSpec 9 Sc := Cols.N9.cols9_spec hp9 hSc9
  have hc5 : ColsSpec 5 Sc := Cols.N5.cols5_spec hp5 (by omega)
  have hc4 : ColsSpec 4 Sc := Cols.N4.cols4_spec hp4 (by omega)
  have hc3 : ColsSpec 3 Sc := Cols.N3.cols3_spec hp3 (by omega)
  have hfa : FlushesArithSpec rt Sr :=
    Arith.flushesArith_spec hpa hc9 hc3 hScA (Col.col_spec hpc hmal hmul le_rfl) hlA hmal
      (SD.state_derived_spec hpd hmal hpairR le_rfl) hdA hbcR hmcR haddR hads hfree hmemR hdrop hxA
  intro σ0 m0 hpre
  refine Eventually.bind (hAB σ0 m0 hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact fromBEnd hp hmal hfree hset hdrop hSr (verifierKeccakF_spec hpk) hSk' hnamed hSn hfa hSz hc9 hc5 hc4 hc3
    hSc hprod hSp hadd hSa hcol hSl hsd hSd hbc hSb hmc hSm hmem hSy hcl hSk hcc hSx hpair hSq hpre hA

end

end

#guard_axioms tables_spec

end ProverAsm.Bus.X64.LayoutTables.Tables
