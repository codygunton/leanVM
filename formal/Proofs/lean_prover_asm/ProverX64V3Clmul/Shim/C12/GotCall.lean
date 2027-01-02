module

public import Bridge.ProverAsm.Statement.Runtime
public import Elf.X64.Sym.Cfg.Step1
public import ProverAsm.Runtime.LibcWitness.Steps
public import ProverAsm.FieldLanes64.Tactic
public import ProverAsm.FieldLanes64.SeqEBase
public import ProverAsm.Bus.X64.Flush.Mem
public import ProverX64V3Clmul.Shim.P04.Edge

/-!
# A call through a GOT slot, from the slot's word and the stack alone

`got_enter`: at `call *l@GOTPCREL(%rip)` (directive `k`), in a state whose GOT slot of `l` holds `l`'s address
(`SlotBound`) and whose stack holds the 8 bytes of the return address (`StackOk m 8`), one step reaches the callee's
entry with the return address pushed. The slot need not be apart from the stack: the target is read before the push.
-/

namespace ProverX64V3Clmul.Runtime.Got

open NativeRustcX64 NativeRustcX64.Sym Kraken.X64 ProverAsm.Runtime ProverX64V3Clmul.Shim.P04 ProverAsm.FieldLanes64.Tactic

public section

/-- The data after a call pushed `ra`. -/
def callData (m : MachineData) (ra : BitVec 64) : MachineData :=
  { m with regs := m.regs.set64 .rsp (rspOf m - 8#64), dmem := Mem.storeInt m.dmem (rspOf m - 8#64) 8 ra.toInt }

variable [Host]

omit [Host] in
theorem rsp_callData (m : MachineData) (ra : BitVec 64) : rspOf (callData m ra) = rspOf m - 8#64 :=
  get64_set64_self (m.regs) .rsp (rspOf m - 8#64)

/-- One instruction, run from its address: the step's postcondition holds exactly when the effects' does. -/
theorem step1_iff_of_interp {k : Nat} {i : Instr} {p : Program}
    (hdp : (.instr i :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData} :
    _root_.step1 Host.exe ⟨s, Host.addrOf k⟩ post ↔
      (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post := by
  refine ⟨fun hh => ?_, fun h => step1_of_interp hdp h⟩
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (instr_size_pos hd)).symm⟩
  unfold _root_.step1 Executable.step at hh
  dsimp only at hh
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))] at hh
  simp only [Directives.interp, hsize] at hh
  rw [hsucc, hsize]
  exact hh

theorem got_enter {k : Nat} {l : Label} {m : MachineData}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))))
    (hslot : SlotBound m l) (hs : StackOk m 8) (post : MachineState → Prop) :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ post ↔
      post ⟨callData m (Host.addrOf (k + 1)).toBitVec, Kraken.label! l⟩ := by
  obtain ⟨i, hi, hv⟩ := ProverAsm.Runtime.LibcWitness.loadInt_word hslot
  obtain ⟨j, hj⟩ := ProverAsm.Bus.X64.Flush.loadInt_some (slot_mapped (S := 0) hs)
  have hdp : [Kraken.Directive.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))].IsInfixAt
      Host.prog k :=
    List.isInfixAt_iff_getElem?.mpr fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      simpa using hd
  rw [step1_iff_of_interp (p := []) hdp]
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, MachineData.load,
    MachineData.store, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All,
    Kraken.Effects.All_require_read_access, ProverAsm.FieldLanes64.SeqEBase.addr_rip]
  simp only [BitVec.setWidth_eq, Width.bytes, Width.bits, gotAddr, rspOf, callData] at hi hj ⊢
  simp only [hi, hj, Kraken.Effects.All, Kraken.Effects.All_require_write_access]
  rw [hv]
  rfl

/-- **A call through a GOT slot, then the callee's contract.** -/
theorem got_call {k : Nat} {l : Label} {m : MachineData}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) P Q)
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.call (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))))
    (hslot : SlotBound m l) (hs : StackOk m 8) :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.pc = Kraken.label! l ∧
      retOf st.data = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m - 8#64) ∧
    ∀ a, _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ st.data = a) → P a →
      Eventually (step1 Host.exe)
        (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ Q a st.data)
        ⟨m, Host.addrOf k⟩ := by
  have hret : retOf (callData m (Host.addrOf (k + 1)).toBitVec) = Host.addrOf (k + 1) := by
    rw [retOf_of_loadInt (x := (Host.addrOf (k + 1)).toBitVec)]
    · rfl
    · rw [rsp_callData]
      exact loadInt_storeInt_toNat _ _ 8 _ (by decide)
  refine ⟨(got_enter hd hslot hs _).2 ⟨rfl, hret, rsp_callData _ _⟩, fun a ha hP => ?_⟩
  have hae : a = callData m (Host.addrOf (k + 1)).toBitVec := ((got_enter hd hslot hs _).1 ha).symm
  subst hae
  refine NativeRustcX64.Eventually.bind (.one (P := fun st ↦ st = ⟨callData m (Host.addrOf (k + 1)).toBitVec, Kraken.label! l⟩)
    ((got_enter hd hslot hs _).2 rfl)) fun st hst => ?_
  subst hst
  refine (hspec.apply (s := ⟨callData m (Host.addrOf (k + 1)).toBitVec, Kraken.label! l⟩) rfl hP).mono
    fun st ⟨h1, h2, h3⟩ => ⟨?_, ?_, h3⟩
  · rw [h1]
    exact hret
  · rw [h2, rsp_callData]
    exact BitVec.sub_add_cancel _ _

end

end ProverX64V3Clmul.Runtime.Got
