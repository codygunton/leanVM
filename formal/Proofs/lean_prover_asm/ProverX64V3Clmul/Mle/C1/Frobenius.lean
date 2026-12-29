module

public import ProverX64V3Clmul.Mle.C1.FrobeniusStatement
public import ProverX64V3Clmul.Mle.C1.Scalar
public import ProverAsm.FieldLanes64.Tactic

/-!
# C1.02, the scalar Frobenius of the prover

The three pinned sequences build `φ(a)` in XMM1 (limbs 0 and 1) and `φ²(a)` in XMM2 (limbs 0 and 1), and one `xor` gives the third limb of `φ(a)` (and, for `φ²(a)`, its third limb is the unchanged `c1`). Each sequence is run by Kraken's semantics (`field_loop`), as the field sites are; the cuts are then read off with `E.frobenius`.

- `c102ScalarFrobenius`: `C102ScalarFrobenius`, both serial arms;
- `c102SegmentFrobenius`: `C102SegmentFrobenius`.
-/

namespace ProverX64V3Clmul.Mle.C1

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.SeqEBase
  ProverAsm.FieldLanes64.Tactic Deployment.C1
open NativeRustcX64
open ProverX64V3Clmul.Mle.EqEval (get_xmm lane_get_xmm regs_get_low)

public section

theorem invHint_length : invHintFrobenius.length = 5 := by decide
theorem mulBacksolve_length : mulBacksolveFrobenius.length = 5 := by decide
theorem segInvHint_length : segInvHintFrobenius.length = 5 := by decide

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `invHintFrobenius`: `c0 = r15`, `c1 = rbx`, `c2 = r14`; RAX, XMM1 and XMM2 written. -/
theorem invHint_spec [Kraken.Labels] (n : Fin 5 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (c0 c1 c2 : BitVec 64)
    (h0 : s.regs.get (⸨reg| %r15 ⸩) = c0) (h1 : s.regs.get (⸨reg| %rbx ⸩) = c1)
    (h2 : s.regs.get (⸨reg| %r14 ⸩) = c2)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rax → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → z.get512 r = s.zmms.get512 r) →
      regs.get (⸨reg| %rax ⸩) = c2 ^^^ c1 →
      z.get (⸨reg| %xmm1 ⸩) = pair c0 c2 → z.get (⸨reg| %xmm2 ⸩) = pair c0 (c2 ^^^ c1) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk invHintFrobenius (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
    take_drop_zero, drop_zero_64, take_64_self] at h0 h1 h2
  simp only [invHintFrobenius, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h0, h1, h2])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl
  · field_frame
  all_goals
    simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
      drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
      take_zeroExtend_128, Nat.reduceBEq, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true,
      h0, h1, h2]

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `mulBacksolveFrobenius`: `c0 = rdi`, `c1 = rax`, `c2 = rsi`; RDX, XMM1 and XMM2 written. -/
theorem mulBacksolve_spec [Kraken.Labels] (n : Fin 5 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (c0 c1 c2 : BitVec 64)
    (h0 : s.regs.get (⸨reg| %rdi ⸩) = c0) (h1 : s.regs.get (⸨reg| %rax ⸩) = c1)
    (h2 : s.regs.get (⸨reg| %rsi ⸩) = c2)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rdx → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → z.get512 r = s.zmms.get512 r) →
      regs.get (⸨reg| %rdx ⸩) = c2 ^^^ c1 →
      z.get (⸨reg| %xmm1 ⸩) = pair c0 c2 → z.get (⸨reg| %xmm2 ⸩) = pair c0 (c2 ^^^ c1) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulBacksolveFrobenius (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
    take_drop_zero, drop_zero_64, take_64_self] at h0 h1 h2
  simp only [mulBacksolveFrobenius, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h0, h1, h2])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl
  · field_frame
  all_goals
    simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
      drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
      take_zeroExtend_128, Nat.reduceBEq, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true,
      h0, h1, h2]

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- `segInvHintFrobenius`: `c0 = r13`, `c1 = r14`, `c2 = r12`; RAX, XMM1 and XMM2 written. -/
theorem segInvHint_spec [Kraken.Labels] (n : Fin 5 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (c0 c1 c2 : BitVec 64)
    (h0 : s.regs.get (⸨reg| %r13 ⸩) = c0) (h1 : s.regs.get (⸨reg| %r14 ⸩) = c1)
    (h2 : s.regs.get (⸨reg| %r12 ⸩) = c2)
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rax → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → z.get512 r = s.zmms.get512 r) →
      regs.get (⸨reg| %rax ⸩) = c2 ^^^ c1 →
      z.get (⸨reg| %xmm1 ⸩) = pair c0 c2 → z.get (⸨reg| %xmm2 ⸩) = pair c0 (c2 ^^^ c1) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk segInvHintFrobenius (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits,
    take_drop_zero, drop_zero_64, take_64_self] at h0 h1 h2
  simp only [segInvHintFrobenius, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  field_loop (fail) (field_step_e [h0, h1, h2])
  rw [Directives.interp]
  refine hpost _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    cases r <;> first | exact absurd rfl hr | rfl
  · field_frame
  all_goals
    simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
      drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
      take_zeroExtend_128, Nat.reduceBEq, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true,
      h0, h1, h2]

/-- The two low lanes of an XMM register that holds a `pair`. -/
theorem lanes_of_pair (z : RegZmms) (q : RegMm) {x y : BitVec 64}
    (h : z.get (AvxReg.xmm q) = pair x y) :
    (z.get512 q).lane 64 0 = x ∧ (z.get512 q).lane 64 1 = y := by
  have e0 := lane_get_xmm z q 0 (by decide)
  have e1 := lane_get_xmm z q 1 (by decide)
  rw [h, lane_pair_zero] at e0
  rw [h, lane_pair_one] at e1
  exact ⟨e0.symm, e1.symm⟩

/-- The two factors, from the lanes and the third limbs the sequences leave. -/
theorem frobeniusFactors_of {a : F192} {m : MachineData} {hi₁ hi₂ : BitVec 64}
    (h1 : (m.zmms.get512 .mm1).lane 64 0 = a.c0 ∧ (m.zmms.get512 .mm1).lane 64 1 = a.c2)
    (h2 : (m.zmms.get512 .mm2).lane 64 0 = a.c0 ∧ (m.zmms.get512 .mm2).lane 64 1 = a.c2 ^^^ a.c1)
    (e1 : hi₁ = a.c2 ^^^ a.c1) (e2 : hi₂ = a.c1) : frobeniusFactors a m hi₁ hi₂ := by
  unfold frobeniusFactors
  refine ⟨?_, ?_⟩
  · have f1 : F192.mk ((m.zmms.get512 .mm1).lane 64 0) ((m.zmms.get512 .mm1).lane 64 1) hi₁ =
        a.frobenius := by
      rw [h1.1, h1.2, e1]
      show _ = F192.mk a.c0 a.c2 (a.c1 ^^^ a.c2)
      rw [BitVec.xor_comm a.c2 a.c1]
    rw [f1, toE_frobenius]
  · have f2 : F192.mk ((m.zmms.get512 .mm2).lane 64 0) ((m.zmms.get512 .mm2).lane 64 1) hi₂ =
        a.frobenius.frobenius := by
      rw [h2.1, h2.2, e2]
      show _ = F192.mk a.c0 (a.c1 ^^^ a.c2) (a.c2 ^^^ (a.c1 ^^^ a.c2))
      have : a.c2 ^^^ (a.c1 ^^^ a.c2) = a.c1 := by
        rw [BitVec.xor_comm a.c1 a.c2, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      rw [this, BitVec.xor_comm a.c2 a.c1]
    rw [f2, toE_frobenius, toE_frobenius]

/-- **The serial Frobenius**, both arms of the inverse. -/
theorem c102ScalarFrobenius [Host] : C102ScalarFrobenius := by
  intro k i j m a hp hi hj
  refine ⟨fun ⟨h15, hbx, h14⟩ => ?_, fun ⟨hdi, hax, hsi⟩ => ?_⟩
  · have hk : invHintFrobenius.IsInfixAt Host.prog (k + i) :=
      hi.trans_of hp.1 (List.ne_nil_of_length_pos (by rw [invHint_length]; decide)) rfl
    refine eventually_of_directives hk ?_
    rw [invHint_length, sizesFrom_eq_ofFn]
    have hfold := foldl_sizesFrom hk
    rw [invHint_length, sizesFrom_eq_ofFn] at hfold
    refine invHint_spec _ m _ _ _ a.c0 a.c1 a.c2 ((regs_get_low _ _).trans h15)
      ((regs_get_low _ _).trans hbx) ((regs_get_low _ _).trans h14)
      fun regs z sf hr hz hax hx1 hx2 => ?_
    simp only [Kraken.Effects.All]
    rw [hfold]
    refine ⟨rfl, trivial, ?_⟩
    exact frobeniusFactors_of (lanes_of_pair _ .mm1 hx1) (lanes_of_pair _ .mm2 hx2)
      ((regs_get_low regs .rax).symm.trans hax) ((hr .rbx (by decide)).trans hbx)
  · have hk : mulBacksolveFrobenius.IsInfixAt Host.prog (k + j) :=
      hj.trans_of hp.1 (List.ne_nil_of_length_pos (by rw [mulBacksolve_length]; decide)) rfl
    refine eventually_of_directives hk ?_
    rw [mulBacksolve_length, sizesFrom_eq_ofFn]
    have hfold := foldl_sizesFrom hk
    rw [mulBacksolve_length, sizesFrom_eq_ofFn] at hfold
    refine mulBacksolve_spec _ m _ _ _ a.c0 a.c1 a.c2 ((regs_get_low _ _).trans hdi)
      ((regs_get_low _ _).trans hax) ((regs_get_low _ _).trans hsi)
      fun regs z sf hr hz hdx hx1 hx2 => ?_
    simp only [Kraken.Effects.All]
    rw [hfold]
    refine ⟨rfl, trivial, ?_⟩
    exact frobeniusFactors_of (lanes_of_pair _ .mm1 hx1) (lanes_of_pair _ .mm2 hx2)
      ((regs_get_low regs .rdx).symm.trans hdx) ((hr .rax (by decide)).trans hax)

/-- **The segment's Frobenius.** -/
theorem c102SegmentFrobenius [Host] : C102SegmentFrobenius := by
  intro k i m a hp hi h13 h14 h12
  have hk : segInvHintFrobenius.IsInfixAt Host.prog (k + i) :=
    hi.trans_of hp.1 (List.ne_nil_of_length_pos (by rw [segInvHint_length]; decide)) rfl
  refine eventually_of_directives hk ?_
  rw [segInvHint_length, sizesFrom_eq_ofFn]
  have hfold := foldl_sizesFrom hk
  rw [segInvHint_length, sizesFrom_eq_ofFn] at hfold
  refine segInvHint_spec _ m _ _ _ a.c0 a.c1 a.c2 ((regs_get_low _ _).trans h13)
    ((regs_get_low _ _).trans h14) ((regs_get_low _ _).trans h12)
    fun regs z sf hr hz hax hx1 hx2 => ?_
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine ⟨rfl, trivial, ?_⟩
  exact frobeniusFactors_of (lanes_of_pair _ .mm1 hx1) (lanes_of_pair _ .mm2 hx2)
    ((regs_get_low regs .rax).symm.trans hax) ((hr .r14 (by decide)).trans h14)

end

end ProverX64V3Clmul.Mle.C1
