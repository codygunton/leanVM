import ProverX64V3Clmul.Runtime.Witness.Joint.StateC2
import ProverX64V3Clmul.Mle.C1.ScalarTarget
import ProverX64V3Clmul.Mle.C1.PackedTarget

/-!
# C1.02 at states on the joint host

C1.02 (scalar, `Deployment.C1.Target.C102Scalar`) and C1.02 (packed, `Deployment.C1.Target.C102Packed`) have no thread and no
library in their text: their premises are the placement of the function, the registers of the cut, and for the packed turn
the memory of the block. So each example gives the placement on `hostS` (`Joint/Host.lean`) and one state for its own premises,
in the memory of `StateC2.lean` (`TwoState.dT` with the data `esC2`), and applies the row's theorem there.

- `c102_scalar_joint`: at directive 20 of `eq_eval`, the limbs `1, 2, 3` in XMM1 and R8, the factor `4, 5, 6` in R9 to R11, the
  spill table in XMM0. The product is that of the two elements.
- `c102_packed_joint`: at directive 64 of `fill_eq_doubling`, before the first block of a level of four entries, the entries
  and the factor `0`, in the 200 zero bytes at `0x20001000`. After the turn the loop is at 160.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.Place.All ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Mle.FillDbl
open ProverX64V3Clmul.Mle.EqEval (EAt)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- The vector registers of the scalar example: the spill table in XMM0, the limbs `1` and `2` in XMM1. -/
def zSc : RegZmms :=
  { zmm0 := 0xc3d8eef59982b4af6c77415a362d1b00#512, zmm1 := 0x00000000000000020000000000000001#512 }

section
variable [End]

/-- The scalar example's state: the call `mKF`'s memory and stack, the limbs and the spill table in the vector registers. -/
def mSc : MachineData :=
  { mKF slotOf (startOf cellsAt) with
    regs := { (mKF slotOf (startOf cellsAt)).regs with r8 := 3, r9 := 4, r10 := 5, r11 := 6 }
    zmms := zSc }

end

/-- **C1.02 (scalar) on the joint host**: `eq_eval` is placed, and the cut at directive 20 holds the operands `(1, 2, 3)` and
`(4, 5, 6)` and the spill table, so the product at directive 69 is the product of the elements. -/
theorem c102_scalar_joint : ∃ (k : Nat) (m : MachineData) (a b : ProverAsm.FieldE.F192),
    Placed ProverX64V3Clmul.Field.MultilinearEqEval.code k ∧
    (m.zmms.get512 .mm1).lane 64 0 = a.c0 ∧ (m.zmms.get512 .mm1).lane 64 1 = a.c1 ∧
    reg m .r8 = a.c2 ∧ reg m .r9 = b.c0 ∧ reg m .r10 = b.c1 ∧ reg m .r11 = b.c2 ∧
    (m.zmms.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill ∧
    Eventually (step1 Host.exe) (fun s =>
      s.pc = Host.addrOf (k + 69) ∧ s.data.dmem = m.dmem ∧
      (ProverAsm.FieldE.F192.mk ((s.data.zmms.get512 .mm1).lane 64 0) ((s.data.zmms.get512 .mm1).lane 64 1)
        (reg s.data .r8)).toE = a.toE * b.toE) ⟨m, Host.addrOf (k + 20)⟩ := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_eqEval
  have h1 : (zSc.get512 .mm1).lane 64 0 = (⟨1, 2, 3⟩ : ProverAsm.FieldE.F192).c0 := by decide +kernel
  have h2 : (zSc.get512 .mm1).lane 64 1 = (⟨1, 2, 3⟩ : ProverAsm.FieldE.F192).c1 := by decide +kernel
  have h7 : (zSc.get512 .mm0).lane 128 0 = ProverAsm.FieldE.gSpill := by decide +kernel
  exact ⟨k, mSc, ⟨1, 2, 3⟩, ⟨4, 5, 6⟩, hk, h1, h2, rfl, rfl, rfl, rfl, h7,
    Deployment.C1.Target.c102Scalar k mSc ⟨1, 2, 3⟩ ⟨4, 5, 6⟩ hk h1 h2 rfl rfl rfl rfl h7⟩


/-! ## The packed turn -/

/-- The vector registers of the packed example: the reduction table in YMM1, the factor `0` in YMM5 to YMM10. -/
def zPk : RegZmms :=
  { zmm1 := 0xc3d8eef59982b4af6c77415a362d1b00c3d8eef59982b4af6c77415a362d1b00#512 }

/-- The element `0`, as the limbs `0, 0, 0`. -/
def z0 : LeanVM.Parameters.E := (ProverAsm.FieldE.F192.mk 0 0 0).toE

section
variable [End] {G C : Label → Nat}

/-- The element `0` at the `x`th entry of the 200 zero bytes at `0x20001000`. -/
theorem eat_c2 {x : Nat} (hx : x < 8) :
    EAt (dT G C esC2) (BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 (24 * x)) z0 := by
  have h := dT_holds (G := G) (C := C) data_c2 _ List.mem_cons_self
  have hz : ∀ (o : Nat), o + 8 ≤ 200 →
      ProverAsm.Runtime.WordAt (dT G C esC2) (BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 o) 8 0 := fun o ho =>
    wordIn h o 8 0 (by show o + 8 ≤ (List.replicate 200 (0 : UInt8)).length; rw [List.length_replicate]; exact ho)
      (by decide) fun i _ => by
      show (List.replicate 200 (0 : UInt8)).getD (o + i) 0 = UInt8.ofNat (0 / 256 ^ i)
      rw [Nat.zero_div, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  refine ⟨hz (24 * x) (by omega), ?_, ?_⟩
  · have e : BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 (24 * x) + 8#64 =
        BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 (24 * x + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact hz _ (by omega)
  · have e : BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 (24 * x) + 16#64 =
        BitVec.ofNat 64 0x20001000 + BitVec.ofNat 64 (24 * x + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact hz _ (by omega)

/-- The packed example's state: the memory and stack of `mKF`, the block loop's registers for one block of a level of four
entries, the table and the factor `0` in the vector registers. -/
def mPk : MachineData :=
  { mKF G C with
    regs := { (mKF G C).regs with r9 := 0x20001040, rbp := 96, r13 := 1 }
    zmms := zPk }

end

/-- **C1.02 (packed) on the joint host**: `fill_eq_doubling` is placed, and the loop at directive 64 is before its first block of
a level of four entries, the entries `0` in the zero bytes at `0x20001000`, the factor `0`. After the turn the loop is at 160
with the block's entries stored. -/
theorem c102_packed_joint : ∃ (k : Nat) (old : ProverAsm.Mle.Buf LeanVM.Parameters.E) (rk : LeanVM.Parameters.E)
    (O : BitVec 64) (half B q : Nat) (d0 : MachineData) (st : MachineState),
    Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code k ∧ half = 4 * B ∧ q < B ∧ NoWrap O (48 * half) ∧
    st.pc = Host.addrOf (k + 64) ∧ BlockInv old rk O half B q d0 st.data ∧
    Eventually (step1 Host.exe) (fun s =>
      (if q + 1 < B then s.pc = Host.addrOf (k + 64) else s.pc = Host.addrOf (k + 160)) ∧
      BlockInv old rk O half B (q + 1) d0 s.data ∧
      ∀ j : Fin 4, let i := 4 * q + j.val
        EAt s.data.dmem (O + BitVec.ofNat 64 (24 * (half + i))) (old i * rk) ∧
        EAt s.data.dmem (O + BitVec.ofNat 64 (24 * i)) (old i + old i * rk)) st := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placedS_Field_MultilinearFillEqDoubling
  have htab : TableReg zPk := by
    unfold TableReg
    decide +kernel
  have hrk : RkRegs (ProverAsm.Mle.F192.ofE z0) zPk := by
    unfold RkRegs Packed
    decide +kernel
  have hI : BlockInv (fun _ => z0) z0 (BitVec.ofNat 64 0x20001000) 4 1 0 (mPk (G := slotOf) (C := startOf cellsAt))
      (mPk (G := slotOf) (C := startOf cellsAt)) :=
    { r9 := rfl
      rbp := rfl
      r13 := rfl
      kept := fun _ _ => rfl
      tab := htab
      rkr := hrk
      part := fun x hx => by
        have hx : x < 4 := by omega
        have e : ProverAsm.Mle.levelPartial (fun _ => z0) z0 4 (4 * 0) x = z0 := by
          simp [ProverAsm.Mle.levelPartial]
        rw [e]
        show EAt (dC2 slotOf (startOf cellsAt)) _ _
        rw [dC2_eq]
        exact eat_c2 (by omega)
      mapped := by
        show Mapped (dC2 slotOf (startOf cellsAt)) _ _
        rw [dC2_eq]
        exact dT_mapped data_c2 (A := 0x20001000) (n := 192) (by decide)
      same := fun _ _ => rfl
      keptMem := fun _ h => h
      df := rfl }
  exact ⟨k, _, _, _, 4, 1, 0, _, ⟨mPk (G := slotOf) (C := startOf cellsAt), Host.addrOf (k + 64)⟩, hk, rfl, by decide,
    by unfold NoWrap; decide, rfl, hI,
    Deployment.C1.Target.c102_packed k _ _ _ 4 1 0 _ ⟨mPk (G := slotOf) (C := startOf cellsAt), Host.addrOf (k + 64)⟩ hk rfl
      (by decide) (by unfold NoWrap; decide) rfl hI⟩

end ProverX64V3Clmul.Runtime.Witness.Joint
