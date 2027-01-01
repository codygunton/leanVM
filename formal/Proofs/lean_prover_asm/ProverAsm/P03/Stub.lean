module

public import ProverAsm.P03.Text
import ProverAsm.Runtime.LibcWitness.Bcmp
import Elf.X64.Sym.Bytes
import Elf.X64.Sym.Lemmas
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import ProverAsm.Heavy

/-!
# The stub of `__tls_get_addr` in the linked file

`pltJmp_of_placed`: a placed `jmpq *slot(%rip)` with the label `__tls_get_addr@PLT` is the entry of the procedure linkage table that the contracts ask.
-/

namespace ProverAsm.P03

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustcX64.Sym ProverAsm.Runtime

/-- The stub: its label and `jmpq *slot(%rip)`. -/
@[expose] public def stubCode : Program :=
  [.label "__tls_get_addr@PLT", .instr (.regular .W64 .W64 (.jmp (.mem
    { base := some .rip, idx := none, disp := .sub (.label "__tls_get_addr@GOTPCREL") .after_current_instruction })))]

/-- A RIP-relative operand `b - .` at the next instruction's address `a` is `b`. -/
private theorem rip_label (a b : Int64) : BitVec.setWidth 64 (BitVec.ofInt 64 (a.toInt + 0 + (b - a).toInt)) = b.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt,
    Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

/-- An 8-byte load of a word reads it. -/
private theorem loadInt_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : ProverAsm.Runtime.WordAt d a 8 v) :
    Mem.loadInt d a 8 = some (v : Int) := by
  rw [loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
      rw [hy]
      rfl,
    ofBytes_natCast, ← ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes, h.2]

/-- **The placed stub is the procedure linkage table entry.** -/
public theorem pltJmp_of_placed [Host] {k : Nat} (h : Placed stubCode k) : PltJmp "__tls_get_addr" := by
  intro m hw
  have e : Kraken.label! ("__tls_get_addr" ++ "@PLT") = Host.addrOf k := h.label (j := 0) (l := "__tls_get_addr@PLT") rfl
  have hg : gotAddr "__tls_get_addr" = (Kraken.label! "__tls_get_addr@GOTPCREL").toBitVec := rfl
  rw [e]
  have hi := h.1
  unfold stubCode at hi
  have s1 : Eventually (step1 Host.exe) (fun st ↦ st = ⟨m, Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
    apply Host.eventually_of_interp hi
    simp only [Directive.interp, Kraken.Effects.All]
  refine s1.bind fun st hst ↦ ?_
  subst hst
  apply Host.eventually_of_interp hi.cons.2
  simp only [Directive.interp, Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All]
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  have ha := rip_label (Host.addrOf (k + 1 + 1)) (Kraken.label! "__tls_get_addr@GOTPCREL")
  have hl := loadInt_of_wordAt hw
  rw [hg] at hl
  simp only [Width.bytes, BitVec.zeroExtend] at ha hl ⊢
  rw [ha, hl]
  simp only [Kraken.Effects.All]
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

#guard_axioms pltJmp_of_placed

end ProverAsm.P03
