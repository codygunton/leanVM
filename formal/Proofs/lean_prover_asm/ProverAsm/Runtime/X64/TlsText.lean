module

public import ProverAsm.Runtime.X64.TlsPair
public import Elf.X64.Sym.Lemmas
import ProverAsm.Runtime.LibcWitness.Bcmp
import all ProverAsm.Runtime.X64.TlsPair
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# The linker's thread-local read, as program text (a trial)

`relaxTls` rewrites a function's ingested code: each pair `leaq S@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT` becomes `movq "%fs:0", %rax` and an empty directive, so no directive's
index moves (`relaxTls_length`).

**The model of the machine has no `%fs`.** The instruction here is a load from a FIXED address, the label `%fs:0`, which the host has to put at the thread pointer. So this text is right for one
thread only: two threads would need two hosts. That the processor's `mov %fs:0, %rax` is this load is a reading, not a theorem.

`fs_step`: at such a pair the machine puts the thread pointer into RAX and changes nothing else, if the thread pointer's own word holds it. No contract of `__tls_get_addr` is used.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsText

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

@[expose] public section

/-- The label at the thread pointer. -/
def fsSelf : _root_.Label := "%fs:0"

/-- `movq "%fs:0", %rax`: a load from the address of `fsSelf`. -/
def fsLoad : Directive :=
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem { base := none, idx := none, disp := .label fsSelf })))

/-- Is this a thread-local pair? -/
def isPair : Directive → Directive → Bool
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) { base := some .rip, idx := none, disp := .sub (.label _) .after_current_instruction })),
    .instr (.regular .W64 .W64 (.call (.rel (.sub (.label f) .after_current_instruction)))) => f == "__tls_get_addr@PLT"
  | _, _ => false

/-- **The rewriting.** -/
def relaxTls : List Directive → List Directive
  | a :: b :: r => if isPair a b then fsLoad :: .nops 0 :: relaxTls r else a :: relaxTls (b :: r)
  | l => l

/-- No directive's index moves. -/
theorem relaxTls_length : ∀ l, (relaxTls l).length = l.length
  | [] | [_] => rfl
  | a :: b :: r => by
    rw [relaxTls]
    split
    · simp only [List.length_cons, relaxTls_length r]
    · simp only [List.length_cons, relaxTls_length (b :: r)]

/-- `%fs:0` is the thread's block `tb`, and in the memory `d` its first word holds its own address. -/
def FsSelf [Kraken.Labels] (tb : BitVec 64) (d : DataMem) : Prop :=
  (Kraken.label! fsSelf).toBitVec = tb ∧ WordAt d tb 8 tb.toNat

end

public section

variable [Host] {k : Nat} {tb : BitVec 64} {m : MachineData}

omit [Host] in
private theorem abs_label (a : Int64) : BitVec.setWidth 64 (BitVec.ofInt 64 (0 + 0 + a.toInt)) = a.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, Int.zero_add, Int64.toInt, BitVec.ofInt_toInt]

omit [Host] in
/-- A word of 8 bytes, loaded. -/
private theorem load_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : Mem.loadInt d a 8 = some (v : Int) := by
  rw [loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast, ← LibcWitness.wordOf_eq_ofBytes, h.2]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [hb]
  rfl

private theorem one {j : Nat} {d : Directive} (h : Host.prog[j]? = some d) : [d].IsInfixAt Host.prog j :=
  List.isInfixAt_iff_getElem?.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simpa using h

/-- **The step**: RAX is the thread's block, all else as before. -/
theorem fs_step (h0 : Host.prog[k]? = some fsLoad) (h1 : Host.prog[k + 1]? = some (.nops 0)) (h : FsSelf tb m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st = ⟨movRax m tb, Host.addrOf (k + 2)⟩) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bind (p := fun st ↦ st = ⟨movRax m tb, Host.addrOf (k + 1)⟩) ?_ fun st e ↦ ?_
  · apply Host.eventually_of_interp (one h0)
    simp only [fsLoad, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, AddrExpr.interp,
      ConstExpr.interp!, Kraken.Effects.All]
    obtain ⟨hl, hw⟩ := h
    rw [show ∀ a : Int64, (BitVec.ofInt Width.W64.bits ((0 : Int) + 0 + a.toInt)).zeroExtend 64 = a.toBitVec from abs_label, hl]
    unfold MachineData.load
    rw [Kraken.Effects.All_require_read_access]
    simp only [Width.bytes, load_word hw]
    show (_ : MachineState) = _
    refine congrArg (fun v ↦ (⟨movRax m v, Host.addrOf (k + 1)⟩ : MachineState)) ?_
    exact (BitVec.ofInt_natCast 64 _).trans (BitVec.ofNat_toNat 64 tb |>.trans (BitVec.setWidth_eq tb))
  · subst e
    apply Host.eventually_of_interp (one h1)
    simp only [Directive.interp, beq_self_eq_true, ite_true, Kraken.Effects.All]

end

end ProverAsm.Runtime.TlsText
