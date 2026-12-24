module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Exit
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Phase1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgLoop
public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Table
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Phase
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Phase
public import ProverAsm.Bus.X64.LayoutTables.VerifierKeccakF
public import ProverAsm.Bus.X64.LayoutTables.Arith.Run
public import ProverAsm.Bus.X64.LayoutTables.Col.Exit
public import ProverAsm.Bus.X64.LayoutTables.SD.Exit
public import ProverAsm.Heavy

/-!
# `tables` from its entry to the return

`toBEnd` runs phase A (`phaseA`, from the entry to `bA`) and phase B (`phaseB1`, `bBC_step` and `msgLoop`, from `bA`
to the value slots' loop head `slotH 0`, then `PhaseBRest`, from `slotH 0` to `bEnd`). `fromBEnd` runs phases C to H
in order: from `bEnd` (KECCAK's columns split, its `Flushes` at the frame's 88) to the return with `TablesPost`, or a
stop entry. `tables_spec` is `TablesSpec` from the two, with `PhaseBRest` and the callees' contracts as hypotheses;
`keccak_f`'s contract is `verifierKeccakF_spec`, given its code placed.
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
  {S Sr Sn Sc Sp Sa Sl Sd Sb Sm Sk Sx Sq Sz Sy Sf Sw So : Nat} {σ0 : RtState} {m0 : MachineData}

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

/-- **The rest of phase B**: from the value slots' loop head `slotH 0` (`msgLoop`'s exit, the thirteen message cells
written), in a state with `TablesPre`, the run reaches phase B's exit `bEnd` (KECCAK's columns split, its `Flushes`
at the frame's 88) or a stop entry. -/
def PhaseBRest (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ0 m0 (g : Nat → BitVec 64) (st : MachineState), TablesPre rt S σ0 m0 →
    AtT k S σ0 m0 (slotH 0) (GFacts rt σ0 m0 12 (rBM 13) []) g st →
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g' st') st

/-- **Phases A and B**: from `tables`' entry, in a state with `TablesPre`, the run reaches phase B's exit `bEnd` or a
stop entry, given the rest of phase B (`PhaseBRest`). -/
theorem toBEnd (hp : Placed code k) (hmal : MallocSpec rt Sr) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hcpy : MemcpySpec Sw) (hSw : Sw + 2064 ≤ S) (hfmt : FormatSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S) (hc4 : ColsSpec 4 Sc) (hSc : Sc + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hlimb : KeccakLimbSpec rt So)
    (hSo : keccakLimbStack So + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sy)
    (hSy : memoryStack Sy 1 + 2064 ≤ S) (hB : PhaseBRest k rt S) (hpre : TablesPre rt S σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st => AtStop st ∨ ∃ g, AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseA hp hmal hSr hcpy hSw hfmt hSf hhint hSh hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (phaseB1 hp hc4 hSc hcol hSl hmal hSr hsd hSd hbc hSb hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (bBC_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (msgLoop hp hlimb hSo hmal hSr hprod hSp hmem hSy hdrop hSr hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact hB σ0 m0 g st hpre hA

omit [Host] in
/-- `memory`'s stack for a sum of height `0` is within its stack for height `1`. -/
theorem memoryStack_zero_le (n : Nat) : memoryStack n 0 ≤ memoryStack n 1 := by
  simp only [memoryStack, countedClosureStack, specExtendStack]
  omega

/-- **`tables` meets `TablesSpec`**, given the rest of phase B (`PhaseBRest`), `keccak_f`'s code placed, and its other
callees' contracts. -/
theorem tables_spec (hp : Placed code k) (hB : PhaseBRest k rt S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hset : MemsetSpec Sr) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpk : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf) (hSk' : verifierKeccakFStack + 2064 ≤ S)
    (hcpy : MemcpySpec Sw) (hSw : Sw + 2064 ≤ S) (hfmt : FormatSpec rt Sf) (hSf : Sf + 2064 ≤ S)
    (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S) (hlimb : KeccakLimbSpec rt So)
    (hSo : keccakLimbStack So + 2064 ≤ S)
    (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hfa : FlushesArithSpec rt Sz)
    (hSz : flushesArithStack Sz + 2064 ≤ S) (hc9 : ColsSpec 9 Sc) (hc5 : ColsSpec 5 Sc) (hc4 : ColsSpec 4 Sc)
    (hc3 : ColsSpec 3 Sc) (hSc : Sc + 2064 ≤ S)
    (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 2064 ≤ S)
    (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hmc : MemoryColsSpec rt Sm)
    (hSm : memoryColsStack Sm 0 + 2064 ≤ S) (hmem : MemorySpec rt Sy) (hSy : memoryStack Sy 1 + 2064 ≤ S)
    (hcl : Clone.CloneSubtreeSpec rt Sk) (hSk : Clone.cloneStack Sk 0 + 2064 ≤ S) (hcc : ConcatFormsSpec rt Sx)
    (hSx : concatFormsStack Sx 0 + 2064 ≤ S) (hpair : PairSpec rt Sq) (hSq : Sq + 2064 ≤ S) :
    TablesSpec rt S := by
  have hSy0 : memoryStack Sy 0 + 2064 ≤ S := (Nat.add_le_add_right (memoryStack_zero_le Sy) _).trans hSy
  intro σ0 m0 hpre
  rw [show Kraken.label! tablesLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl, Nat.add_zero]
  refine Eventually.bind (toBEnd hp hmal hdrop hSr hcpy hSw hfmt hSf hhint hSh hc4 hSc hcol hSl hsd hSd hbc hSb hlimb
    hSo hprod hSp hmem hSy hB hpre) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact fromBEnd hp hmal hfree hset hdrop hSr (verifierKeccakF_spec hpk) hSk' hnamed hSn hfa hSz hc9 hc5 hc4 hc3
    hSc hprod hSp hadd hSa hcol hSl hsd hSd hbc hSb hmc hSm hmem hSy0 hcl hSk hcc hSx hpair hSq hpre hA

end

end

#guard_axioms tables_spec

end ProverAsm.Bus.X64.LayoutTables.Tables
