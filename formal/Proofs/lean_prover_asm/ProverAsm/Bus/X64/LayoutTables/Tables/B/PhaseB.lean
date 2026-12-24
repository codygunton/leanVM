module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out4
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out5
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out6
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out7
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out8
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out9
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out10
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out11
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.BEnd
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Phase1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgLoop
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SlotLoop

/-!
# `tables`' phase B: the output loop, and phase B whole

`outLoop`: the thirteen output cells, from the loop's head `kH 0` to `bEnd` (`out0_step` to `out12_step`, then
`bEnd_step`); KECCAK's `Flushes` `flushesKeccakRs` at the frame's 88. It is `Assembly`'s `PhaseBRest` for each
`σ0`, `m0`. `phaseB` chains `phaseB1`, `bBC_step`, `msgLoop`, `slotLoop` and `outLoop`, from `bA` to `bEnd`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The output loop**, from `kH 0` to `bEnd`: KECCAK's `Flushes` `flushesKeccakRs` at the frame's 88. -/
theorem outLoop (hp : Placed code k) {Sl Sp Sq Sr Sm Sn Sd : Nat} (hll : LayoutLimbSpec rt Sl)
    (hSl : layoutLimbStack Sl + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S)
    (hpl : KeccakPlacedSpec rt Sq) (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hmem : MemorySpec rt Sm) (hSm : memoryStack Sm 1 + 2064 ≤ S)
    (hmia : MemoryIfAnySpec rt Sn) (hSn : memoryIfAnyStack Sn 1 + 2064 ≤ S) (hdrop : DropFormsSpec rt Sd)
    (hSd : Sd + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kH 0) (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g' st') st := by
  refine Eventually.bind (out0_step hp hll hSl hprod hSp hpl hSq hmal hSr hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out1_step hp hll hSl hprod hSp hpl hSq hmal hSr hmem hSm hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out2_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out3_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out4_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out5_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out6_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out7_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out8_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out9_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out10_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out11_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (out12_step hp hll hSl hprod hSp hpl hSq hmal hSr hmia hSn hdrop hSd hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact bEnd_step hp hfree hSr hpre hA

/-- **Phase B**, from `bA` (phase A done) to `bEnd` or a stop entry: `phaseB1`, `bBC_step`, `msgLoop`, `slotLoop`
and `outLoop`. -/
theorem phaseB (hp : Placed code k) {Sc Sl Sr Sd Sb Sk Sp Sm Sn Sg Sv So Sq : Nat} (hc4 : ColsSpec 4 Sc)
    (hSc : Sc + 2064 ≤ S) (hcol : ColSpec rt Sl) (hSl : Sl + 2064 ≤ S) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hsd : StateDerivedSpec rt Sd) (hSd : Sd + 2064 ≤ S)
    (hbc : BytecodeSpec rt Sb) (hSb : bytecodeStack Sb 0 + 2064 ≤ S) (hlimb : KeccakLimbSpec rt Sk)
    (hSk : keccakLimbStack Sk + 2064 ≤ S) (hprod : ProdSpec rt Sp) (hSp : Sp + 2064 ≤ S) (hmem : MemorySpec rt Sm)
    (hSm : memoryStack Sm 1 + 2064 ≤ S) (hmia : MemoryIfAnySpec rt Sn) (hSn : memoryIfAnyStack Sn 1 + 2064 ≤ S)
    (hdrop : DropFormsSpec rt Sg) (hSg : Sg + 2064 ≤ S) (hvc : ValueColumnSpec Sv) (hSv : Sv + 2064 ≤ S)
    (hll : LayoutLimbSpec rt So) (hSo : layoutLimbStack So + 2064 ≤ S) (hpl : KeccakPlacedSpec rt Sq)
    (hSq : keccakPlacedStack Sq + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bA (GFacts rt σ0 m0 0 rB0 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (phaseB1 hp hc4 hSc hcol hSl hmal hSr hsd hSd hbc hSb hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (bBC_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (msgLoop hp hlimb hSk hmal hSr hprod hSp hmem hSm hdrop hSg hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (slotLoop hp hvc hSv hmal hSr hfree hSr hprod hSp hmem hSm hdrop hSg hpre hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact outLoop hp hll hSo hprod hSp hpl hSq hmal hfree hSr hmem hSm hmia hSn hdrop hSg hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
