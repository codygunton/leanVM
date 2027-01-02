import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Mle.C1.PackedTarget

/-!
# C1.02 (packed)'s premises hold together on the joint host

`fill_eq_doubling` is placed on `hostS`, and one state at its loop head meets `BlockInv` for the first of one turn
(`B = 1`, `half = 4`, `q = 0`): the output's 192 bytes at `0x1000` are zero, the old level and the factor are `0`,
YMM1 holds `G_SPILL_256` and YMM5 to YMM10 the factor's (zero) limbs. So the loop's turn is run from it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Witness ProverAsm.Witness.Place.Stand
open LeanVM.Parameters ProverX64V3Clmul.Field ProverX64V3Clmul.Mle.FillDbl

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The output: 192 zero bytes at `0x1000`. -/
def dPacked : DataMem := writeBytes ∅ 0x1000#64 (fun _ ↦ 0) 192

/-- The loop head's registers: the output's second half's cursor in R9, `24 half` in RBP, one turn left in R13,
`G_SPILL_256` in YMM1. -/
def mPacked : MachineData where
  regs := { r9 := 0x1040, rbp := 96, r13 := 1 }
  zmms := { zmm1 := 0xc3d8eef59982b4af6c77415a362d1b00c3d8eef59982b4af6c77415a362d1b00#512 }
  dmem := dPacked
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem dPacked_get (p : BitVec 64) :
    dPacked.get? p = if (p - 0x1000#64).toNat < 192 then some 0 else none := by
  rw [dPacked, get?_writeBytes _ _ _ _ _ (by decide), Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty]

theorem dPacked_at {c : Nat} (hc : c < 192) : dPacked.get? (0x1000#64 + BitVec.ofNat 64 c) = some 0 := by
  have e : (0x1000#64 + BitVec.ofNat 64 c - 0x1000#64).toNat = c := by bv_omega
  rw [dPacked_get, e]
  simp [hc]

theorem dPacked_word {c : Nat} (hc : c + 8 ≤ 192) : WordAt dPacked (0x1000#64 + BitVec.ofNat 64 c) 8 0 :=
  TranscriptTier.wordAt_zeros fun i hi => by
    simp only [List.length_replicate] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, dPacked_at (by omega), List.getElem_replicate]

theorem dPacked_e {x : Nat} (hx : x < 4) :
    ProverX64V3Clmul.Mle.EqEval.EAt dPacked (0x1000#64 + BitVec.ofNat 64 (24 * x)) 0 := by
  have h0 : (ProverAsm.Mle.F192.ofE 0).c0.toNat = 0 ∧ (ProverAsm.Mle.F192.ofE 0).c1.toNat = 0 ∧
      (ProverAsm.Mle.F192.ofE 0).c2.toNat = 0 := by decide +kernel
  have e : ∀ o, 0x1000#64 + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 o = 0x1000#64 + BitVec.ofNat 64 (24 * x + o) :=
    fun o => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0.1]
    have := dPacked_word (c := 24 * x) (by omega)
    exact this
  · rw [h0.2.1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
    exact dPacked_word (by omega)
  · rw [h0.2.2, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
    exact dPacked_word (by omega)

/-- **`BlockInv` holds at the loop head** for the first of one turn, the old level and the factor `0`. -/
theorem packed_inv : BlockInv (fun _ ↦ (0 : E)) 0 0x1000#64 4 1 0 mPacked mPacked where
  r9 := by decide +kernel
  rbp := by decide +kernel
  r13 := by decide +kernel
  df := by rfl
  kept := fun _ _ => rfl
  tab := by unfold TableReg; decide +kernel
  rkr := by unfold RkRegs Packed; decide +kernel
  part := fun x hx => by
    have hx : x < 4 := by omega
    have hl : ProverAsm.Mle.levelPartial (fun _ ↦ (0 : E)) 0 4 (4 * 0) x = 0 := by
      simp [ProverAsm.Mle.levelPartial]
    rw [hl]
    exact dPacked_e hx
  mapped := fun i hi => by
    show (dPacked.get? _).isSome
    rw [dPacked_at (by omega)]
    rfl
  same := fun _ _ => rfl
  keptMem := fun _ h => h

/-- **C1.02 (packed) on the joint host**: `fill_eq_doubling` is placed and the loop head meets the turn's premises,
so the turn is run: the loop exits at 160 with the four products and fused sums stored. -/
example : ∃ k, Placed MultilinearFillEqDoubling.code k ∧ NoWrap 0x1000#64 (48 * 4) ∧
    BlockInv (fun _ ↦ (0 : E)) 0 0x1000#64 4 1 0 mPacked mPacked ∧
    Eventually (step1 Host.exe) (fun s =>
      (if 0 + 1 < 1 then s.pc = Host.addrOf (k + 64) else s.pc = Host.addrOf (k + 160)) ∧
      BlockInv (fun _ ↦ (0 : E)) 0 0x1000#64 4 1 (0 + 1) mPacked s.data ∧
      ∀ j : Fin 4, let i := 4 * 0 + j.val
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (0x1000#64 + BitVec.ofNat 64 (24 * (4 + i))) (0 * 0) ∧
        ProverX64V3Clmul.Mle.EqEval.EAt s.data.dmem (0x1000#64 + BitVec.ofNat 64 (24 * i)) (0 + 0 * 0))
      ⟨mPacked, Host.addrOf (k + 64)⟩ := by
  obtain ⟨k, hk⟩ := placedS_Field_MultilinearFillEqDoubling
  have hw : NoWrap 0x1000#64 (48 * 4) := by unfold NoWrap; decide +kernel
  exact ⟨k, hk, hw, packed_inv,
    Deployment.C1.Target.c102_packed k _ 0 0x1000#64 4 1 0 mPacked ⟨mPacked, Host.addrOf (k + 64)⟩ hk rfl
      (by decide) hw rfl packed_inv⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
