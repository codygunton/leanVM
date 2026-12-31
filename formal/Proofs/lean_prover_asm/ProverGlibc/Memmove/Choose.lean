module

public import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Memmove.Common
public meta import ProverGlibc.Text.Memmove
import ProverAsm.Heavy

/-!
# More than 64 bytes: the choice of the path

`choose`: from the second head, with more than 64 bytes, the code reaches one of its blocks, and each in a state where the block is right for the two strings:

- the forward loop and `rep movsb` where no destination byte is a source byte still to read (`FwdOk`: the destination begins below the source, or the strings are apart);
- the backward loop where the destination begins above the source, or the strings are apart (`BwdOk`);
- the non-temporal loops where the strings are apart.

The blocks themselves are the hypotheses `Blocks`. The choice between forward and backward for lengths up to the non-temporal threshold tests the sign of the distance plus the length; it is
right since the threshold is below `2 ^ 63`. This is the one use of its upper bound.
-/

namespace ProverGlibc.Memmove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverGlibc.Text.Memmove

@[expose] public section

/-- A forward copy is right. -/
def FwdOk (m : MachineData) : Prop := (F m).D.toNat < (F m).S.toNat ∨ (F m).S.toNat + (F m).n ≤ (F m).D.toNat

/-- A backward copy is right. -/
def BwdOk (m : MachineData) : Prop := (F m).S.toNat ≤ (F m).D.toNat ∨ (F m).D.toNat + (F m).n ≤ (F m).S.toNat

/-- The two strings are apart. -/
def ApartOk (m : MachineData) : Prop := (F m).S.toNat + (F m).n ≤ (F m).D.toNat ∨ (F m).D.toNat + (F m).n ≤ (F m).S.toNat

/-- The blocks that `choose` leads to. -/
structure Blocks [Host] (m : MachineData) (k : Nat) : Prop where
  small : ∀ st, Big m k 65 st → 64 < (F m).n → (F m).n ≤ 256 → Eventually (step1 Host.exe) (Post m) st
  fwd : ∀ st, Big m k 99 st → FwdOk m → 256 < (F m).n → Eventually (step1 Host.exe) (Post m) st
  bwd : ∀ st, Big m k 136 st → BwdOk m → 256 < (F m).n → Eventually (step1 Host.exe) (Post m) st
  movs1 : ∀ st, Big m k 167 st → FwdOk m → 256 < (F m).n → st.data.regs.get64 .rcx = (F m).D - (F m).S → st.data.regs.get64 .r8 = (F m).D → Eventually (step1 Host.exe) (Post m) st
  movs2 : ∀ st, Big m k 194 st → FwdOk m → 256 < (F m).n → st.data.regs.get64 .r8 = (F m).D → Eventually (step1 Host.exe) (Post m) st
  nt : ∀ st, Big m k 215 st → ApartOk m → 0x4040 ≤ (F m).n → Eventually (step1 Host.exe) (Post m) st

end

public section

sym_walk w61 := run code jt [65, 85, 183] 61 (gprInit [8] [("__x86_rep_movsb_threshold", 0)])
sym_walk w85 := run code jt [99, 129, 136, 209] 85 (gprInit [8] [("__x86_shared_non_temporal_threshold", 0)])
sym_walk w183 := run code jt [129, 136, 190, 209] 183 (gprInit [8] [("__x86_rep_movsb_stop_threshold", 0)])
sym_walk w190 := run code jt [99, 167, 194] 190 (gprInit [4] [("__x86_string_control", 0)])
sym_walk w209 := run code jt [99, 136, 215] 209 (gprInit [8] [("__x86_shared_non_temporal_threshold", 0)])

/-- The sign test: with the destination below the source by less than the length, the sum is not zero. -/
theorem sign_test {x n : BitVec 64} (hx : 2 ^ 63 ≤ x.toNat) (hn : 2 ^ 64 ≤ x.toNat + n.toNat) (hn' : n.toNat < 2 ^ 63) (a : BitVec 32) :
    (((x + n) ^^^ x) >>> 63).setWidth 32 + (a &&& 3840#32) ≠ 0#32 := by
  have h1 : ((x + n) ^^^ x) >>> 63 = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have hm : ((x + n) ^^^ x).msb = true := by
      rw [BitVec.msb_xor, show (x + n).msb = false by rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_add]; omega,
        show x.msb = true by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega]
      rfl
    rw [BitVec.msb_eq_true_iff_two_mul_ge] at hm
    have := ((x + n) ^^^ x).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  rw [h1]
  intro h
  have h2 : (a &&& 3840#32).toNat % 2 = 0 := by
    have : (a &&& 3840#32).getLsbD 0 = false := by simp
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at this
    omega
  have h3 := congrArg BitVec.toNat h
  rw [show (1#64).setWidth 32 = 1#32 from rfl, BitVec.toNat_add] at h3
  change (1 + (a &&& 3840#32).toNat) % 2 ^ 32 = 0 at h3
  omega

variable [Host] {k : Nat} {m : MachineData}

theorem lt_sub (he : Entry m) : ((F m).D - (F m).S).toNat < (F m).n ↔ (F m).S.toNat ≤ (F m).D.toNat ∧ (F m).D.toNat < (F m).S.toNat + (F m).n := by
  have h1 := he.ok.wrapD
  have h2 := he.ok.wrapS
  have := (F m).D.isLt
  have := (F m).S.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The strings are the same: nothing is left to copy. -/
theorem same_done (hp : Placed code k) (he : Entry m) {st : MachineState} (h : Big m k 129 st) (hD : (F m).D = (F m).S) : Eventually (step1 Host.exe) (Post m) st := by
  refine finish (C := fun j ↦ 0 ≤ j ∧ j < (F m).n) (V := fun _ ↦ none) hp (by decide +kernel) he h.pc h.tr ⟨⟨fun _ _ _ h ↦ (nomatch h), ?_, fun p _ ↦ by rw [h.dmem]; rfl⟩, fun j h ↦ h⟩ fun j h0 h1 ↦ ⟨h0, h1⟩
  rintro p ⟨j, ⟨h0, h1⟩, rfl⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [h.dmem, hD, show (F m).S - (F m).S = 0#64 by bv_omega, BitVec.add_zero, BitVec.ofInt_natCast]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (he.ok.mapS i (by omega))
  change m.dmem.get? ((F m).S + BitVec.ofNat 64 i) = _ at hb
  show m.dmem.get? ((F m).S + BitVec.ofNat 64 i) = some ((m.dmem.get? ((F m).S + BitVec.ofNat 64 i)).getD 0)
  rw [hb]; rfl

/-- The registers' values in a head state. -/
theorem Big.rdi {i : Nat} {st : MachineState} (h : Big m k i st) : st.data.regs.get64 .rdi = (F m).D := h.roles.1.trans (BitVec.add_zero _)

theorem Big.rsi {i : Nat} {st : MachineState} (h : Big m k i st) : st.data.regs.get64 .rsi = (F m).S := h.roles.2.1.trans (BitVec.add_zero _)

/-- `sub %rsi, %rcx` of the destination, as a walk writes it. -/
theorem dist_eval {i : Nat} {st : MachineState} (h : Big m k i st) {env : Env} (hr : env.regs = st.data.regs.get64) :
    (Sym.bin .sub .W64 (.reg .rdi) (.reg .rsi)).eval env = (F m).D - (F m).S := by
  show low .W64 (env.regs .rdi) - low .W64 (env.regs .rsi) = _
  rw [hr, h.rdi, h.rsi]
  simp

theorem rdx_eval {i : Nat} {st : MachineState} (h : Big m k i st) {env : Env} (hr : env.regs = st.data.regs.get64) : ((Sym.reg .rdx).eval env).toNat = (F m).n := by
  show (env.regs .rdx).toNat = _
  rw [hr, h.rdx]

theorem self_test {env : Env} (x : Sym) : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = (x.eval env == 0#64) := eval_test_self x

/-- The forward test's sum, for a distance that is negative and smaller than the length. -/
theorem sign_eval {env : Env} {x n : Sym} (hx : 2 ^ 63 ≤ (x.eval env).toNat) (hn : 2 ^ 64 ≤ (x.eval env).toNat + (n.eval env).toNat) (hn' : (n.eval env).toNat < 2 ^ 63) :
    (SBool.cmp .eq .W32 (.bin .add .W32 (.bin .shr .W64 (.bin .xor .W64 (.bin .add .W64 x n) x) (.lit 63)) (.bin .and .W32 x (.lit 3840))) (.lit 0)).eval env = false := by
  have := sign_test hx hn hn' ((x.eval env).setWidth 32)
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, beq_eq_false_iff_ne, ne_eq]
  intro h
  apply this
  have e : shiftCount .W64 63#64 = 63 := by decide
  simpa [e] using h

/-- From the head of the non-temporal test. -/
theorem from_209 (hp : Placed code k) (he : Entry m) (b : Blocks m k) (h256 : 256 < (F m).n) {st : MachineState} (h : Big m k 209 st)
    (hc : st.data.regs.get64 .rcx = (F m).D - (F m).S) (hf : ¬ ((F m).D - (F m).S).toNat < (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨v, hv1, hv2, hw⟩ := he.nt
  have hw := hw.of_dmem h.dmem
  have hv := word_eval hw
  have h1 := he.ok.wrapD
  have h2 := he.ok.wrapS
  have hrcx : (Sym.reg .rcx).eval (wordEnv st.data "__x86_shared_non_temporal_threshold" 8) = (F m).D - (F m).S := hc
  have hrdx := rdx_eval h (env := wordEnv st.data "__x86_shared_non_temporal_threshold" 8) rfl
  have hn := h.n32
  rw [lt_sub he] at hf
  have hfwd : FwdOk m := by unfold FwdOk; omega
  refine walk1 hp w209 (by decide) hw ⟨trivial, trivial, trivial, trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · refine b.bwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) (Classical.byContradiction fun hb ↦ ?_) h256
    have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    dsimp only at c1 c2
    rw [jb_eval, hv, hrdx, decide_eq_true_eq, BitVec.toNat_ofNat] at c2
    unfold BwdOk at hb
    rw [sign_eval (by rw [hrcx, BitVec.toNat_sub]; omega) (by rw [hrcx, hrdx, BitVec.toNat_sub]; omega) (by rw [hrdx]; omega)] at c1
    cases c1
  · exact b.fwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) hfwd h256
  · exact b.fwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) hfwd h256
  · have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    dsimp only at c1 c2
    rw [jb_eval, hv, hrdx, decide_eq_false_iff_not, BitVec.toNat_ofNat] at c2
    have hneg : (Sym.un .neg .W64 (.reg .rcx)).eval (wordEnv st.data "__x86_shared_non_temporal_threshold" 8) = -((F m).D - (F m).S) := by
      show ext _ (-(low .W64 _)) = _
      rw [hrcx]; simp
    rw [ja_eval, hneg, hrdx, decide_eq_false_iff_not] at c1
    refine b.nt _ (h.walk rfl h'.1 hq (by decide) h'.2.2) ?_ (by omega)
    unfold ApartOk
    unfold FwdOk at hfwd
    have := (F m).D.isLt
    have := (F m).S.isLt
    rw [BitVec.toNat_neg, BitVec.toNat_sub] at c1
    omega

/-- From the head of 257 bytes and more, without `rep movsb`. -/
theorem from_85 (hp : Placed code k) (he : Entry m) (b : Blocks m k) (h256 : 256 < (F m).n) {st : MachineState} (h : Big m k 85 st) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨v, hv1, hv2, hw⟩ := he.nt
  have hw := hw.of_dmem h.dmem
  have hv := word_eval hw
  have h1 := he.ok.wrapD
  have h2 := he.ok.wrapS
  have hd := dist_eval h (env := wordEnv st.data "__x86_shared_non_temporal_threshold" 8) rfl
  have hrdx := rdx_eval h (env := wordEnv st.data "__x86_shared_non_temporal_threshold" 8) rfl
  have hn := h.n32
  have hlt := lt_sub he
  refine walk1 hp w85 (by decide) hw ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc
    ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [self_test, hd, beq_iff_eq] at c1
    exact same_done hp he (h.walk rfl h'.1 hq (by decide) h'.2.2) (by bv_omega)
  · have c2 := h'.2.1.2.1
    dsimp only at c2
    rw [jb_eval, hd, hrdx, decide_eq_true_eq] at c2
    exact b.bwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) (.inl (hlt.mp c2).1) h256
  · have c2 := h'.2.1.2.1
    dsimp only at c2
    rw [jb_eval, hd, hrdx, decide_eq_false_iff_not] at c2
    exact from_209 hp he b h256 (h.walk rfl h'.1 hq (by decide) h'.2.2) ((h'.1.regs .rcx _ rfl).trans hd) c2
  · have c1 := h'.2.1.1
    have c2 := h'.2.1.2.1
    have c3 := h'.2.1.2.2.1
    dsimp only at c1 c2 c3
    rw [jb_eval, hd, hrdx, decide_eq_false_iff_not, hlt] at c3
    rw [ja_eval, hv, hrdx, decide_eq_false_iff_not, BitVec.toNat_ofNat] at c2
    refine b.bwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) (Classical.byContradiction fun hb ↦ ?_) h256
    unfold BwdOk at hb
    rw [sign_eval (by rw [hd, BitVec.toNat_sub]; omega) (by rw [hd, hrdx, BitVec.toNat_sub]; omega) (by rw [hrdx]; omega)] at c1
    cases c1
  · have c3 := h'.2.1.2.2.1
    dsimp only at c3
    rw [jb_eval, hd, hrdx, decide_eq_false_iff_not, hlt] at c3
    exact b.fwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) (by unfold FwdOk; omega) h256

/-- From the head of the lengths above the `rep movsb` threshold. -/
theorem from_183 (hp : Placed code k) (he : Entry m) (b : Blocks m k) (h256 : 256 < (F m).n) {st : MachineState} (h : Big m k 183 st) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨v, hv2, hw⟩ := he.stop
  have hw := hw.of_dmem h.dmem
  have hd := dist_eval h (env := wordEnv st.data "__x86_rep_movsb_stop_threshold" 8) rfl
  have hrdx := rdx_eval h (env := wordEnv st.data "__x86_rep_movsb_stop_threshold" 8) rfl
  have hlt := lt_sub he
  refine walk1 hp w183 (by decide) hw ⟨trivial, trivial, trivial, trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [self_test, hd, beq_iff_eq] at c1
    exact same_done hp he (h.walk rfl h'.1 hq (by decide) h'.2.2) (by bv_omega)
  · have c2 := h'.2.1.2.1
    dsimp only at c2
    rw [jb_eval, hd, hrdx, decide_eq_true_eq] at c2
    exact b.bwd _ (h.walk rfl h'.1 hq (by decide) h'.2.2) (.inl (hlt.mp c2).1) h256
  · have c2 := h'.2.1.2.1
    dsimp only at c2
    rw [jb_eval, hd, hrdx, decide_eq_false_iff_not] at c2
    exact from_209 hp he b h256 (h.walk rfl h'.1 hq (by decide) h'.2.2) ((h'.1.regs .rcx _ rfl).trans hd) c2
  · have c2 := h'.2.1.2.1
    dsimp only at c2
    rw [jb_eval, hd, hrdx, decide_eq_false_iff_not, hlt] at c2
    have hf : FwdOk m := by unfold FwdOk; omega
    have h1 := h.walk rfl h'.1 hq (by decide) h'.2.2
    have hrcx := (h'.1.regs .rcx _ rfl).trans hd
    have hr8 : st'.data.regs.get64 .r8 = (F m).D := (h'.1.regs .r8 _ rfl).trans h.rdi
    obtain ⟨c, hc, hw'⟩ := he.control
    refine walk1 hp w190 (by decide) (hw'.of_dmem h1.dmem) ⟨trivial, trivial, trivial, trivial⟩ h1.pc ⟨fun st2 h2 hq2 ↦ ?_, fun st2 h2 hq2 ↦ ?_, fun st2 h2 hq2 ↦ ?_, trivial⟩
    · exact b.movs1 _ (h1.walk rfl h2.1 hq2 (by decide) h2.2.2) hf h256 ((h2.1.regs .rcx _ rfl).trans hrcx) ((h2.1.regs .r8 _ rfl).trans hr8)
    · exact b.fwd _ (h1.walk rfl h2.1 hq2 (by decide) h2.2.2) hf h256
    · exact b.movs2 _ (h1.walk rfl h2.1 hq2 (by decide) h2.2.2) hf h256 ((h2.1.regs .r8 _ rfl).trans hr8)

/-- **The choice of the path.** -/
theorem choose (hp : Placed code k) (he : Entry m) (b : Blocks m k) {st : MachineState} (h : Big m k 61 st) (h64 : 64 < (F m).n) : Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨v, hv1, hv2, hw⟩ := he.movsb
  have hw := hw.of_dmem h.dmem
  have hv := word_eval hw
  have hrdx := rdx_eval h (env := wordEnv st.data "__x86_rep_movsb_threshold" 8) rfl
  refine walk1 hp w61 (by decide) hw ⟨trivial, trivial, trivial, trivial⟩ h.pc ⟨fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, fun st' h' hq ↦ ?_, trivial⟩
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [ja_eval, hv, hrdx, decide_eq_true_eq, BitVec.toNat_ofNat] at c1
    exact from_183 hp he b (by omega) (h.walk rfl h'.1 hq (by decide) h'.2.2)
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [ja_eval, hrdx, decide_eq_true_eq] at c1
    exact from_85 hp he b c1 (h.walk rfl h'.1 hq (by decide) h'.2.2)
  · have c1 := h'.2.1.1
    dsimp only at c1
    rw [ja_eval, hrdx, decide_eq_false_iff_not] at c1
    exact b.small _ (h.walk rfl h'.1 hq (by decide) h'.2.2) h64 (Nat.not_lt.mp c1)

end

end ProverGlibc.Memmove
