module

public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord

/-!
# Part of `Word` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.Word`:
`add_ofInt_zero'`, `add_ofNat_zero'`, `ofNat_inj`, `saved_ro`, `mul8_eval`, `add64_eval`, `shr16_eval`, `ret_done`.
-/

namespace ProverX64V3Clmul.Execute.Word

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Execute.MemoryWord

public section

/-- `i >> 16`. -/
theorem shr16_eval (x : BitVec 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x.toNat / 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, shiftCount, shiftMask, low, ext, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `ofNat p * 8`. -/
theorem mul8_eval (p : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * p) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

/-- A 64-bit add. -/
theorem add64_eval (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- Two words below `2 ^ 64` are equal as bit vectors exactly when they are equal. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl
    rfl

section
variable [Kraken.Labels]

/-- What a function keeps from a state of its entry's environment, under `Env.WFRo`. -/
theorem saved_ro {env : Env} {S0 S : SState} {m m' : MachineData} (hm0 : Match env S0 m)
    (hm : Match env S m') (hwf : env.WFRo) (hd : m.dmem = env.mem0) (h : keeps S0 S = true) :
    Saved m m' := by
  simp only [keeps, List.all_eq_true] at h
  refine ⟨fun r hr => ?_, hd ▸ hm.kept_ro hwf⟩
  have := h r (mem_allRegs r)
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at this
  obtain ⟨⟨v, hv⟩, hS⟩ := this
  exact Match.reg_eq hm0 hm hv (hS.trans hv)

omit [Kraken.Labels] in
theorem add_ofNat_zero' (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

omit [Kraken.Labels] in
theorem add_ofInt_zero' (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

section
variable [Host] {k : Nat}

/-- **The return**, at a `ret` leaf of a walk in the environment of the entry's frame of `F`
bytes: back at the return address, RSP 8 above, while the return address is the entry's. -/
theorem ret_done {F : Nat} {rest : List (BitVec 64 × Nat)} {ro : List Nat} {m : MachineData}
    (hst : StackOk m F) {S : SState} {st : MachineState}
    (hm : Match { frameEnv m m F rest with roRegions := ro } S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hpc : (Stop.ret (.load 0 F 8)).Ok { frameEnv m m F rest with roRegions := ro } k st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · simp only [Stop.Ok] at hpc
    rw [hpc]
    exact load_ret hst fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp (m0 := m) (m := m) (rest := rest) F 8

end

end

end ProverX64V3Clmul.Execute.Word
