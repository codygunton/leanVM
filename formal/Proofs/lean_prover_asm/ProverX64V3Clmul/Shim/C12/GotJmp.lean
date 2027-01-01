module

public import ProverX64V3Clmul.Shim.C12.GotCall

/-!
# A jump through a GOT slot

`got_jmp`: at `jmp *l@GOTPCREL(%rip)` (directive `k`), in a state whose GOT slot of `l` holds `l`'s address (`SlotBound`),
one step reaches the callee's entry with the state unchanged.
-/

namespace ProverX64V3Clmul.Runtime.Got

open NativeRustcX64 NativeRustcX64.Sym Kraken.X64 ProverAsm.Runtime ProverX64V3Clmul.Shim.P04 ProverAsm.FieldLanes64.Tactic

public section

variable [Host]

theorem got_jmp {k : Nat} {l : Label} {m : MachineData}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64
      (.jmp (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))))
    (hslot : SlotBound m l) (post : MachineState → Prop) :
    _root_.step1 Host.exe ⟨m, Host.addrOf k⟩ post ↔ post ⟨m, Kraken.label! l⟩ := by
  obtain ⟨i, hi, hv⟩ := ProverAsm.Runtime.LibcWitness.loadInt_word hslot
  have hdp : [Kraken.Directive.instr (.regular .W64 .W64
      (.jmp (.mem ⟨some .rip, none, .sub (.label (gotLabel l)) .after_current_instruction, none⟩)))].IsInfixAt
      Host.prog k :=
    List.isInfixAt_iff_getElem?.mpr fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      simpa using hd
  rw [step1_iff_of_interp (p := []) hdp]
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, MachineData.load,
    MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All,
    Kraken.Effects.All_require_read_access, ProverAsm.FieldLanes64.SeqEBase.addr_rip]
  simp only [BitVec.setWidth_eq, Width.bytes, gotAddr] at hi ⊢
  simp only [hi, Kraken.Effects.All]
  rw [hv]
  rfl

end

end ProverX64V3Clmul.Runtime.Got
