module

public import Bridge.Elf.X64.BinaryBridge

/-!
# The decoded `ud2` is the bare `0F 0B`, of length 2

The return address of a call 2 bytes below the label after a `ud2` (`envSites`,
`ProverAsm/Statement/Runtime/Basic.lean`) relies on the `ud2`'s length. These facts carry that length
from the trusted decoder (`decodeX64Instr`) and matcher (`x64InstrMatches`):

- `decodeX64Instr_ud2`: a decoded `ud2` has widths 64 and length 2;
- `x64InstrMatches_ud2`: only a decoded `ud2` matches the expected `ud2`;
- `decodeX64Instr_ud2_bare`, `decodeX64Instr_ud2_rex`, `decodeX64Instr_ud2_legacy`: the bytes `0F 0B`
  decode to it, and the decoder rejects them after each REX byte and after each legacy prefix
  (regression cases, by the kernel).
-/

namespace NativeRustc.Binary.X64

@[expose] public section

/-- **A decoded `ud2` is of length 2.** -/
theorem decodeX64Instr_ud2 {bs : ByteArray} {off pc len : Nat} {aw w : Width}
    (h : decodeX64Instr bs off pc = .ok (.regular aw w .ud2, len)) :
    aw = .W64 ∧ w = .W64 ∧ len = 2 := by
  unfold decodeX64Instr at h
  cases hc : decodeX64InstrCore bs off pc with
  | error e => rw [hc] at h; cases h
  | ok r =>
    rw [hc] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hne
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [isUd2Instr, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hne
      simp only [Prod.mk.injEq, Instr.regular.injEq] at hne
      obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := hne
      exact ⟨rfl, rfl, rfl⟩

/-- **Only a decoded `ud2` matches an expected `ud2`.** -/
theorem x64InstrMatches_ud2 {decoded : Instr} {pc nextPc : Nat} {lookupLabel : Label → Option Nat}
    {allowExt : Label → Bool}
    (h : x64InstrMatches (.regular .W64 .W64 .ud2) decoded pc nextPc lookupLabel allowExt = true) :
    decoded = .regular .W64 .W64 .ud2 := by
  refine Classical.byContradiction fun hne => ?_
  have hf : x64InstrMatches (.regular .W64 .W64 .ud2) decoded pc nextPc lookupLabel allowExt = false := by
    cases decoded with
    | regular aw2 w2 op2 =>
      cases aw2 <;> cases w2 <;> first | rfl | (cases op2 <;> first | rfl | exact absurd rfl hne)
    | avx aw2 w2 op2 => rfl
  rw [hf] at h
  cases h

/-- Whether the bytes `bs` decode, at offset and address 0, to `r`. -/
def decodesTo (bs : List UInt8) (r : Instr × Nat) : Bool :=
  match decodeX64Instr ⟨bs.toArray⟩ 0 0 with
  | .ok r' => r' == r
  | .error _ => false

/-- Whether the decoder rejects the bytes `bs` at offset and address 0. -/
def decodeRejects (bs : List UInt8) : Bool :=
  match decodeX64Instr ⟨bs.toArray⟩ 0 0 with
  | .ok _ => false
  | .error _ => true

/-- The bare `0F 0B` decodes to a `ud2` of length 2. -/
theorem decodeX64Instr_ud2_bare : decodesTo [0x0F, 0x0B] (.regular .W64 .W64 .ud2, 2) = true := by
  decide +kernel

/-- Each REX byte (`0x40` to `0x4F`) before `0F 0B` is rejected. -/
theorem decodeX64Instr_ud2_rex :
    ((List.range 16).map fun n => decodeRejects [(0x40 + n).toUInt8, 0x0F, 0x0B]).all id = true := by
  decide +kernel

/-- Each legacy prefix before `0F 0B` is rejected: operand size, `rep`, `lock`, `repne`, address
size, and the segment overrides. -/
theorem decodeX64Instr_ud2_legacy :
    ([0x66, 0xF3, 0xF0, 0xF2, 0x67, 0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65].map fun p =>
      decodeRejects [p, 0x0F, 0x0B]).all id = true := by
  decide +kernel

end

end NativeRustc.Binary.X64
