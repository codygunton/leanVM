module

public import ProverX64V3Clmul.Shim.ProgramNew.Entry.At
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Regions

/-!
# `Program::new`'s entry (P0): the values it computes

From `n` (`16(%rsi)`, `n < 2^56`): its tests (`n0_eval`, `n128_eval`), the capacity check passing
(`cap_eval`: `128 n` below `isize::MAX - 7` and `n >> 57 = 0`, so `.LBB188_2` is dead), the
shifts `16 n` and `128 n` (`shl4_n`, `shl7_n`). The compiled program's words (`cp_load`), the first
instruction's tag (`opAt_tag`, `zext8`), and `calloc`'s zeros as the stacked words
(`wordsAt_zeros`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The operations at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply]
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply]
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply]
theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply]
theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by simp [CmpOp.apply]

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem shl7 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 7) = x <<< 7 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem shr57 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 57) = x >>> 57 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

/-! ## `n` -/

theorem lt64 {N : Nat} (hN : N < 2 ^ 56) : N < 2 ^ 64 := Nat.lt_trans hN (by decide)

theorem toNat_n {N : Nat} (hN : N < 2 ^ 56) : (BitVec.ofNat 64 N).toNat = N := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt64 hN)

theorem mul_lt {N c : Nat} (hN : N < 2 ^ 56) (hc : c ≤ 128) : c * N < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.le_refl N))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hN (by decide)) (by decide))

/-- `16 n`. -/
theorem shl4_n {N : Nat} (hN : N < 2 ^ 56) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * N) := by
  rw [shl4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_n hN, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  rw [show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_comm]

/-- `128 n`. -/
theorem shl7_n {N : Nat} (hN : N < 2 ^ 56) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * N) := by
  rw [shl7]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_n hN, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  rw [show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm]

/-- A word below `2^64` is `0` exactly when it reads `0`. -/
theorem ofNat_beq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 0) = true ↔ a = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.zero_mod] at this
  · rintro rfl
    rfl

section
variable [Kraken.Labels]

/-- The test `n = 0` (`testq %r12, %r12`). -/
theorem n0_eval {env : Env} {x : BitVec 64} (hx : env.load 2 16 8 = x) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval env =
      (x == BitVec.ofNat 64 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 16 8) (env.load 2 16 8))
    (BitVec.ofNat 64 0) = _
  rw [hx, and64, eq64]

/-- The test `128 n = 0` (`testq %r13, %r13`). -/
theorem n128_eval {env : Env} {N : Nat} (hN : N < 2 ^ 56) (hx : env.load 2 16 8 = BitVec.ofNat 64 N) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7))
      (.bin .shl .W64 (.load 2 16 8) (.lit 7))) (.lit 0)).eval env =
      (BitVec.ofNat 64 (128 * N) == BitVec.ofNat 64 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
    (BinOp.apply .shl .W64 (env.load 2 16 8) (BitVec.ofNat 64 7))
    (BinOp.apply .shl .W64 (env.load 2 16 8) (BitVec.ofNat 64 7))) (BitVec.ofNat 64 0) = _
  rw [hx, shl7_n hN, and64, eq64]

/-- The low byte of a word whose low byte was replaced. -/
theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- `isize::MAX - 7`, the largest size `Layout::array::<u64>` accepts. -/
abbrev capMax : Nat := 9223372036854775800

/-- The capacity check (`.LBB188_2` when it fails): `128 n > isize::MAX - 7` or `n >> 57 ≠ 0`. -/
def capC : SBool :=
  .cmp .eq .W8
    (.bin .or .W8
      (.bin .merge .W8 (.lit capMax)
        (.ite ((SBool.cmp .ult .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7)) (.lit capMax)).not.and
            (SBool.cmp .eq .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7)) (.lit capMax)).not)
          (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 (.load 2 16 8) (.lit 57))
        (.ite (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 2 16 8) (.lit 57)) (.lit 0)).not
          (.lit 1) (.lit 0))))
    (.lit 0)

/-- **The capacity check passes** for `n < 2^56`: `.LBB188_2`'s panic is dead. -/
theorem cap_eval {env : Env} {N : Nat} (hN : N < 2 ^ 56) (hx : env.load 2 16 8 = BitVec.ofNat 64 N) :
    capC.eval env = true := by
  have h128 : 128 * N < capMax :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 128 (Nat.le_pred_of_lt hN)) (by decide)
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (128 * N)) (BitVec.ofNat 64 capMax) = true := by
    simp only [CmpOp.apply, low_W64]
    show decide ((BitVec.ofNat 64 (128 * N)).toNat < (BitVec.ofNat 64 capMax).toNat) = true
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (mul_lt hN (le_refl _)),
      Nat.mod_eq_of_lt (by decide)]
    exact decide_eq_true h128
  have hshr : BinOp.apply .shr .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 57) = BitVec.ofNat 64 0 := by
    rw [shr57]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, toNat_n hN, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.zero_mod]
    exact Nat.div_eq_of_lt (Nat.lt_trans hN (by decide))
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (BitVec.ofNat 64 capMax)
      (if (!(CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (env.load 2 16 8) (BitVec.ofNat 64 7))
            (BitVec.ofNat 64 capMax)) &&
          !(CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (env.load 2 16 8) (BitVec.ofNat 64 7))
            (BitVec.ofNat 64 capMax))) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (BinOp.apply .shr .W64 (env.load 2 16 8) (BitVec.ofNat 64 57))
      (if (!(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.load 2 16 8) (BitVec.ofNat 64 57))
            (BitVec.ofNat 64 0))) = true
        then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true
  rw [hx, shl7_n hN, hult, hshr]
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]

end

/-! ## The compiled program and the first instruction -/

/-- A load is the word `wordOf` reads at the region's base. -/
theorem env_load [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [Repr.addr_add]

/-- A one-byte word is the byte. -/
theorem wordOf_one (d : DataMem) (a : BitVec 64) : wordOf d a 1 = ((d.get? a).getD 0).toNat := by
  simp [wordOf, BitVec.add_zero]

/-- A byte, zero-extended to 32 bits. -/
theorem zext8 {b : Nat} (hb : b < 256) :
    (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b)).toNat = b := by
  simp [UnOp.apply, low, ext, Width.bits]
  omega

/-- `isa::Op`'s discriminant is below `6`. -/
theorem opTag_lt (op : Op) : opTag op < 6 := by
  cases op <;> simp [opTag]

/-- **An instruction's first byte is its tag.** -/
theorem opAt_tag {d : DataMem} {a : BitVec 64} {op : Op} (h : OpAt d a op) : byteAt d a 0 = opTag op := by
  cases op <;> exact h.1

/-- **`calloc`'s zeros are words `0`.** -/
theorem wordsAt_zeros {d : DataMem} {p : BitVec 64} {m : Nat}
    (h : BytesAt d p (List.replicate (8 * m) 0)) : WordsAt d p.toNat (List.replicate m 0) := by
  intro j hj
  rw [List.length_replicate] at hj
  have hb : ∀ i < 8, d.get? (elemAddr p.toNat 8 j + BitVec.ofNat 64 i) = some 0 := fun i hi => by
    simp only [elemAddr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [Repr.addr_add, h (8 * j + i) (by rw [List.length_replicate]; omega), List.getElem_replicate]
  refine ⟨fun i hi => by rw [hb i hi]; rfl, ?_⟩
  rw [List.getElem_replicate]
  unfold u64At wordOf
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    List.map_congr_left (g := fun _ => 0) fun i hi => by
      rw [hb i (List.mem_range.mp hi)]; simp]
  simp

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- **A word of the compiled program**, through a region at its address whose memory is the
entry's there. -/
theorem cp_load (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {env : Env}
    (hb : env.base 2 = reg m0 .rsi)
    (hk : ∀ i < 128, env.mem0.get? (reg m0 .rsi + BitVec.ofNat 64 i) =
      m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ 128) :
    env.load 2 o 8 = BitVec.ofNat 64 (bsWord cbs o 8) := by
  rw [env_load, hb]
  congr 1
  unfold wordOf bsWord
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hlen : cbs.length = 128 := hpre.2.2.2.2.1
  rw [Repr.addr_add, hk _ (by omega), hpre.2.2.2.2.2.1 (o + i) (by omega), Option.getD_some,
    List.getD_eq_getElem _ _ (by omega)]

/-- `n` below `2^56` (`ProgramNewPre`'s last conjunct). -/
theorem pre_len (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) : prog.length < 2 ^ 56 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `n` is the compiled program's word `16`. -/
theorem pre_n (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) : bsWord cbs 16 8 = prog.length :=
  hpre.2.2.2.2.2.2.2.1.1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Entry
