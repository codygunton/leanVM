module

public import ProverX64V3Clmul.Shim.DecodeOp.Keccak
public import ProverX64V3Clmul.Shim.DecodeOp.Kept.Arms
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf
public meta import ProverX64V3Clmul.Shim.DecodeOp.Flags
public meta import ProverX64V3Clmul.Shim.DecodeOp.Keccak
import all ProverX64V3Clmul.Shim.DecodeOp.Keccak

/-!
# `decode_op`'s `KECCAK` arm, with no new data memory
-/

namespace ProverX64V3Clmul.Shim.DecodeOp.Kept

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput decodeFlags)

set_option Elab.async false

public section

/-- At `kFlags`: RAX the flag word. -/
def KP136 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 21 = BitVec.ofNat 64 (w m0 11) ∧ Regs136 (g 21) (g 22) (g 23) = true ∧ WalkKept m0 d

/-- At `kMid`: R11, R15, RBX, RBP's low bytes the flag bits `1` to `4`, RCX `recon` of the flag
word. -/
def KPM (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  KP136 m0 g d ∧ (g 24).setWidth 8 = bitByte (g 21) 1 ∧ (g 25).setWidth 8 = bitByte (g 21) 2 ∧
    (g 26).setWidth 8 = bitByte (g 21) 3 ∧ (g 27).setWidth 8 = bitByte (g 21) 4 ∧
    g 28 = recon (g 21)

/-- At `kWords`: the flag test passed, R11, R15, RBX, RBP's low bytes the flag bits `1` to `4`. -/
def KP218 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  KP136 m0 g d ∧ flagsOkBV (g 21) = true ∧ (g 24).setWidth 8 = bitByte (g 21) 1 ∧
    (g 25).setWidth 8 = bitByte (g 21) 2 ∧ (g 26).setWidth 8 = bitByte (g 21) 3 ∧
    (g 27).setWidth 8 = bitByte (g 21) 4

variable [Host] {k : Nat} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {s : MachineState}

/-- **The arm to `kFlags`**: the placed byte `0` or a power of two, else an error. -/
theorem keccak_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (KF : ∀ g s, At2 k m0 frameSize NoOut NoH kFlags (KP136 m0) g s →
      Eventually (step1 Host.exe) (Final m0) s)
    (hA : At2 k m0 frameSize NoOut NoH (arm 102) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s := by
  have hl : ((arm 102).envAt k g s.data).load 2 88 8 = BitVec.ofNat 64 (w m0 11) :=
    rec_load' h rfl rfl hA (o := 88) (by decide) (by decide)
  have hw11 := w_lt m0 11
  refine At2.walk hp hA wKeccak ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The placed byte `0`.
    have h1 := hc.1
    beta_reduce at h1
    simp only [SBool.eval, Sym.eval, hl, zext_pByte] at h1
    have hpc' : s1.pc = Host.addrOf (k + kFlags.i) := hpc
    have hcv : ((arm 102).dirty ++ [(0, 0, frameSize)]).all
        (covered sigP0 [] (arm 102) kFlags) = true := by heavy_decide
    refine KF _ _ (At2.next (B := kFlags) hA hm hpc' (σ := sigP0) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨hl, ?_, hnn.of_match hA.wf rfl rfl hm⟩)
    show Regs136 (((arm 102).envAt k g s.data).load 2 88 8) (BitVec.ofNat 64 0)
      (BitVec.ofNat 64 0) = true
    rw [hl]
    unfold Regs136
    generalize pByte (BitVec.ofNat 64 (w m0 11)) = p at h1 ⊢
    revert h1
    revert p
    refine forall_bv ?_
    heavy_decide
  · -- The placed byte not a power of two: an error.
    have h1 := hc.1
    have h2 := hc.2.1
    beta_reduce at h1 h2
    simp only [SBool.eval, Sym.eval, hl, zext_pByte] at h1 h2
    have hbad : flagsOkBV (BitVec.ofNat 64 (w m0 11)) = false := by
      cases hf : flagsOkBV (BitVec.ofNat 64 (w m0 11))
      · rfl
      have hq := pByte_ok hf
      generalize pByte (BitVec.ofNat 64 (w m0 11)) = p at h1 h2 hq
      revert h1 h2 hq
      revert p
      refine forall_bv ?_
      heavy_decide
    exact .done _ (exit_final h rfl rfl hA hnn hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inl (decodeFlags_bad hw11 hbad)))))
  · -- The placed byte a power of two.
    have h1 := hc.1
    have h2 := hc.2.1
    beta_reduce at h1 h2
    simp only [SBool.eval, Sym.eval, hl, zext_pByte] at h1 h2
    have hpc' : s1.pc = Host.addrOf (k + kFlags.i) := hpc
    have hcv : ((arm 102).dirty ++ [(0, 0, frameSize)]).all
        (covered sigP1 [] (arm 102) kFlags) = true := by heavy_decide
    refine KF _ _ (At2.next (B := kFlags) hA hm hpc' (σ := sigP1) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨hl, ?_, hnn.of_match hA.wf rfl rfl hm⟩)
    show Regs136 (((arm 102).envAt k g s.data).load 2 88 8)
      (BinOp.apply .merge .W8 (((arm 102).envAt k g s.data).regs .r8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W32 (UnOp.apply .ctz .W64 (UnOp.apply (.zext .W8) .W32
        (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
          (((arm 102).envAt k g s.data).load 2 88 8)) (BitVec.ofNat 64 5))))
        (BitVec.ofNat 64 25)) = true
    rw [hl]
    generalize BitVec.ofNat 64 (w m0 11) = x at h1 h2 ⊢
    generalize ((arm 102).envAt k g s.data).regs .r8 = r8
    have hpw : pByte x ≠ 0 ∧ pByte x &&& (pByte x - 1) = 0 := by
      generalize pByte x = p at h1 h2
      revert h1 h2
      revert p
      refine forall_bv ?_
      heavy_decide
    have hpow := pow2_regs (pByte x).toNat (pByte x).isLt (by simpa using hpw.1)
      (by simpa using hpw.2)
    have e : BitVec.ofNat 8 (pByte x).toNat = pByte x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e] at hpow
    unfold Regs136 R136
    rw [zext_pByte, merge_one_low]
    simp only [beq_self_eq_true, Bool.and_true, hpow, Bool.or_true]

/-- **`kFlags` to `kMid`**: the flag bits and the rebuilt word. -/
theorem flags_final (hp : Placed code k)
    (KM : ∀ g s, At2 k m0 frameSize NoOut NoH kMid (KPM m0) g s →
      Eventually (step1 Host.exe) (Final m0) s)
    (hA : At2 k m0 frameSize NoOut NoH kFlags (KP136 m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨h21, hr, hnn⟩ := hA.p
  have hv : ∀ j, (kFlags.envAt k g s.data).vars j = g j := fun _ ↦ rfl
  refine At2.walk hp hA wFlags ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : s1.pc = Host.addrOf (k + kMid.i) := hpc
  have hcv : (kFlags.dirty ++ [(0, 0, frameSize)]).all
      (covered sigMid [] kFlags kMid) = true := by heavy_decide
  have h28 : rcxSym.eval (kFlags.envAt k g s.data) = recon (g 21) := by
    rw [rcx_eval, placeSym_eval]
    simp only [hv]
    exact rcx_recon _ _ _ hr
  exact KM _ _ (At2.next (B := kMid) hA hm hpc' (σ := sigMid) (p := 4)
    (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h)
    ⟨⟨h21, hr, hnn.of_match hA.wf rfl rfl hm⟩, bitReg_low _ (by decide), bitReg_low _ (by decide), bitReg_low _ (by decide),
      bitReg_low _ (by decide), h28⟩)

/-- **`kMid` to `kWords`**: the flag test, else an error. The test reads RCX, `recon` of the flag
word, below `2 ^ 13`, and compares it with RAX, the flag word. -/
theorem mid_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (KW : ∀ g s, At2 k m0 frameSize NoOut NoH kWords (KP218 m0) g s →
      Eventually (step1 Host.exe) (Final m0) s)
    (hA : At2 k m0 frameSize NoOut NoH kMid (KPM m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨⟨h21, hr, hnn⟩, h24, h25, h26, h27, h28⟩ := hA.p
  have hw11 := w_lt m0 11
  refine At2.walk hp hA wMid ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The test failing: an error.
    have h1 := hc.1
    beta_reduce at h1
    have hbad : flagsOkBV (g 21) = false := by
      cases hf : flagsOkBV (g 21)
      · rfl
      have hx := recon_of_ok hf
      obtain ⟨n, hn, e⟩ := exists_ofNat (by rw [← hx]; exact recon_lt _ : (g 21).toNat < 8192)
      have hb := mid_bad n hn (h28.trans (hx.trans e)) e wMid rfl rfl h1
      rwa [← e, hf] at hb
    rw [h21] at hbad
    exact .done _ (exit_final h rfl rfl hA hnn hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inl (decodeFlags_bad hw11 hbad)))))
  · -- The test passing: to `kWords`.
    have h1 := hc.1
    beta_reduce at h1
    have hok : flagsOkBV (g 21) = true := by
      by_cases hx : recon (g 21) = g 21
      · obtain ⟨n, hn, e⟩ := exists_ofNat (by rw [← hx]; exact recon_lt _ : (g 21).toNat < 8192)
        rw [e]
        exact mid_ok n hn (h28.trans (hx.trans e)) e wMid rfl rfl h1
      · obtain ⟨n, hn, e⟩ := exists_ofNat (recon_lt (g 21))
        exact (mid_ne n hn (h28.trans e) (fun h ↦ hx (h28.symm.trans h)) wMid rfl rfl h1).elim
    have hpc' : s1.pc = Host.addrOf (k + kWords.i) := hpc
    have hcv : (kMid.dirty ++ [(0, 0, frameSize)]).all
        (covered [] [] kMid kWords) = true := by heavy_decide
    exact KW _ _ (At2.next (B := kWords) hA hm hpc' (σ := []) (p := 4)
      (lim := [(0, 0, frameSize)]) (by heavy_decide) (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨⟨h21, hr, hnn.of_match hA.wf rfl rfl hm⟩, hok, h24, h25, h26, h27⟩)

/-- **`kWords` to the end**: the ten offsets below `2 ^ 32`, then the op. -/
theorem words_final (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (hA : At2 k m0 frameSize NoOut NoH kWords (KP218 m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨⟨h21, hr, hnn⟩, hok, h24, h25, h26, h27⟩ := hA.p
  have hw11 := w_lt m0 11
  rw [h21] at hok
  obtain ⟨f, hf, hfb⟩ := decodeFlags_good hw11 hok
  refine At2.walk hp hA wWords ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    rintro s1 ⟨hm, hc, hpc⟩
    refine .done _ (exit_final h rfl rfl hA hnn hm hpc (by heavy_decide) ?_)
    simp (disch := decide) only [CondsOk, AllOf, eval_not, eval_eq0, toNat_shr32,
      toNat_rec h rfl rfl hA, Nat.reduceDiv, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hc
    try
      exact err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_keccak_bad _ h0 hw11 (.inr (by omega)))
  -- The op.
  rw [decodeOp_keccak_good _ h0 hf (by omega)]
  have hb : (kWords.envAt k g s.data).regions[1]? = some (out m0, 48) := base1 rfl hA.fixed _ _
  have hv : ∀ j, (kWords.envAt k g s.data).vars j = g j := fun _ ↦ rfl
  have hx : ∀ i < 64, (bitByte (g 21) i).toNat = ((w m0 11).testBit i).toNat := fun i hi ↦ by
    rw [bitByte_toNat, h21, getLsbD_w hi]
  have hod := odd_byte (kWords.envAt k g s.data)
  obtain ⟨ho1, ho2⟩ := outVal_bytes (kWords.envAt k g s.data) h24 h25
  obtain ⟨hm1, hm2, hm3, hm4⟩ := modes_bytes (kWords.envAt k g s.data) hr h26 h27
  rw [hv] at hod ho1 ho2 hm1 hm2 hm3 hm4
  have hplace : f.place = placeB (pByte (g 21)) := by
    rw [h21, ← placeOf_eq hw11]
    exact congrArg (·.place) hfb
  have hl := fun o (h1 : o % 8 = 0) (h2 : o < 96) ↦ toNat_rec h rfl rfl hA (o := o) h1 h2
  refine ⟨tag_find hm hb (by decide) (by heavy_decide), ?_, ?_, ?_, ?_, ?_, ?_, fun c hc ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [byteAt_find hm hb (o := 1) (v := vOdd) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, hod, hx 0 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.odd) hfb).symm
  · rw [byteAt_find hm hb (o := 2) (v := vOutVal) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, ho1, hx 1 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.outOdd) hfb).symm
  · rw [byteAt_find hm hb (o := 3) (v := vOutVal) (t := 1) (by decide) (by heavy_decide),
      byteOf_toNat, ho2, hx 2 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.val) hfb).symm
  · rw [byteAt_find hm hb (o := 4) (v := vModes) (t := 0) (by decide) (by heavy_decide),
      byteOf_toNat, hm1, hx 3 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.state) hfb).symm
  · rw [byteAt_find hm hb (o := 5) (v := vModes) (t := 1) (by decide) (by heavy_decide),
      byteOf_toNat, hm2, hx 4 (by decide)]
    exact congrArg (fun b : Bool ↦ b.toNat) (congrArg (·.two) hfb).symm
  · rw [byteAt_find hm hb (o := 6) (v := vModes) (t := 2) (by decide) (by heavy_decide),
      byteOf_toNat, hm3, ← hplace]
  · rw [byteAt_find hm hb (o := 7) (v := vModes) (t := 3) (by decide) (by heavy_decide),
      byteOf_toNat]
    exact hm4 c (hplace ▸ hc)
  · rw [u32_find hm hb (o := 8) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 8 8))
      (.bin .shl .W64 (.load 2 16 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_lohi_lo, hl 8 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 1
    omega
  · rw [u32_find hm hb (o := 12) (v := .bin .or .W64 (.un .trunc .W32 (.load 2 8 8))
      (.bin .shl .W64 (.load 2 16 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_lohi_hi, hl 16 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 2
    omega
  · rw [u32_find hm hb (o := 16) (v := .bin .add .W64 (.load 2 24 8)
      (.bin .shl .W64 (.load 2 32 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_add_lo, hl 24 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 3
    omega
  · have h3 : ((Sym.load 2 24 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 24 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 20) (v := .bin .add .W64 (.load 2 24 8)
      (.bin .shl .W64 (.load 2 32 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_add_hi _ _ _ h3, hl 32 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 4
    omega
  · rw [u32_find hm hb (o := 24) (v := .bin .or .W64 (.bin .shl .W64 (.load 2 48 8) (.lit 32))
      (.load 2 40 8)) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_orhl_lo, hl 40 rfl (by decide),
      Nat.reduceDiv]
    omega
  · have h5 : ((Sym.load 2 40 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 40 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 28) (v := .bin .or .W64 (.bin .shl .W64 (.load 2 48 8) (.lit 32))
      (.load 2 40 8)) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_orhl_hi _ _ _ h5, hl 48 rfl (by decide), Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 32) (v := .un .trunc .W32 (.load 2 56 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32, hl 56 rfl (by decide),
      Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 36) (v := .un .trunc .W32 (.load 2 64 8)) (s := 0) (by decide)
      (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, toNat_trunc32, hl 64 rfl (by decide),
      Nat.reduceDiv]
    omega
  · rw [u32_find hm hb (o := 40) (v := .bin .add .W64 (.load 2 72 8)
      (.bin .shl .W64 (.load 2 80 8) (.lit 32))) (s := 0) (by decide) (by heavy_decide)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, eval_add_lo, hl 72 rfl (by decide),
      Nat.reduceDiv]
    show _ = w m0 9
    omega
  · have h9 : ((Sym.load 2 72 8).eval (kWords.envAt k g s.data)).toNat < 2 ^ 32 := by
      rw [hl 72 rfl (by decide)]
      simp only [Nat.reduceDiv]
      omega
    rw [u32_find hm hb (o := 44) (v := .bin .add .W64 (.load 2 72 8)
      (.bin .shl .W64 (.load 2 80 8) (.lit 32))) (s := 4) (by decide) (by heavy_decide)]
    simp only [Nat.reduceMul, eval_add_hi _ _ _ h9, hl 80 rfl (by decide), Nat.reduceDiv]
    show _ = w m0 10
    omega

/-- **The `KECCAK` arm.** -/
theorem keccak_all (hp : Placed code k) (h : Pre k m0) (h0 : w m0 0 = 5)
    (hA : At2 k m0 frameSize NoOut NoH (arm 102) P g s) (hnn : WalkKept m0 s.data) :
    Eventually (step1 Host.exe) (Final m0) s :=
  keccak_final hp h h0 (fun _ _ hB ↦ flags_final hp
    (fun _ _ hC ↦ mid_final hp h h0 (fun _ _ hD ↦ words_final hp h h0 hD) hC) hB) hA hnn

end

end ProverX64V3Clmul.Shim.DecodeOp.Kept
