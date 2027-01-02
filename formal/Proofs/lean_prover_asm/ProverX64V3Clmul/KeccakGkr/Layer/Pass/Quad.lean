module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Env
public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Stored
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: a task's quad and its weight (x86-64)

`qPtr`: where the rows of the quad are, in the buffer or among the padding rows (`quad_row`). `weight_lt`: the index of the weight. `slot_sums`: the slot once `Round::add` wrote its sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

@[expose] public section

/-- The address of row `k` of the quad of the task `t`. -/
def qPtr (x : Cx) (a : BitVec 64) (t k : Nat) : BitVec 64 :=
  if k % x.M.group < x.M.n t then a + BitVec.ofNat 64 (8 * (4800 * (k % x.M.group))) else x.E.pads + BitVec.ofNat 64 (8 * (4800 * x.M.seg t))

/-- Word `k` of an element. -/
def eltW (e : F192) (k : Nat) : BitVec 64 := [e.c0, e.c1, e.c2].getD k 0

/-- Whether `group` is `1`, as the code computes `1 % group`. -/
def oneT : Sym := .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit 1) (.lit 0))
def one48T : Sym := .ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit 4800) (.lit 0)

end

public section

section
variable [Kraken.Labels] {E : Env} {g : Nat}

theorem one_val (h : ((Sym.reg .rcx).eval E).toNat = g) (h0 : 0 < g) : (oneT.eval E).toNat = 1 % g ∧ (one48T.eval E).toNat = 4800 * (1 % g) := by
  have c : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))).eval E = !decide (g = 1) := by rw [cv_not, cv_eq, h, tn_lit]
  have e : ∀ n : Nat, (Sym.ite (.not (.cmp .eq .W64 (.reg .rcx) (.lit 1))) (.lit n) (.lit 0)).eval E = if g = 1 then 0#64 else BitVec.ofNat 64 n := fun n ↦ by
    rw [Sym.eval, c]
    by_cases h1 : g = 1 <;> simp [h1, Sym.eval]
  have e1 : (oneT.eval E).toNat = (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if g = 1 then 0#64 else BitVec.ofNat 64 1)).toNat := by
    rw [← e 1]; rfl
  rw [e1, show one48T.eval E = _ from e 4800]
  by_cases h1 : g = 1
  · subst h1; decide
  · rw [Nat.mod_eq_of_lt (by omega : 1 < g), ite_eq_right h1, ite_eq_right h1]; decide

end

/-- **A row that is in the buffer passes the slice's check.** -/
theorem slice_ok {i e : Nat} (h : i < e) (he : e ≤ 4) :
    ¬ (18446744073709551616 - i * 4800 % 18446744073709551616 + 4800 * e) % 18446744073709551616 < 4800 ∧
      ¬ (18446744073709551616 - 4800 * i + 4800 * e) % 18446744073709551616 < 4800 := by
  interval_cases e <;> interval_cases i <;> decide

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

omit [Kraken.Labels] in
theorem keccakWord_iff {d : DataMem} {a w : BitVec 64} : KeccakF.WordAt d a w ↔ WordAt d a 8 w.toNat := by
  refine ⟨fun h ↦ wordAt_of_digits (by have := w.isLt; norm_num; exact this) fun i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · refine (h i (by simpa using hi)).trans ?_
    simp [Sym.byteOf, Nat.pow_mul]
  · have hi' : i < 8 := by simpa using hi
    refine (h.get? hi').trans ?_
    simp [Sym.byteOf, Nat.pow_mul]

omit [Kraken.Labels] in
/-- An element as three words. -/
theorem f192_iff {d : DataMem} {a : BitVec 64} {e : F192} : F192At d a e ↔ ∀ k < 3, WordAt d (a + BitVec.ofNat 64 (8 * k)) 8 (eltW e k).toNat := by
  have z : a + BitVec.ofNat 64 (8 * 0) = a := BitVec.add_zero a
  unfold F192At
  rw [keccakWord_iff, keccakWord_iff, keccakWord_iff]
  refine ⟨fun ⟨h0, h1, h2⟩ k hk ↦ ?_, fun h ↦ ⟨by have := h 0 (by decide); rwa [z] at this, h 1 (by decide), h 2 (by decide)⟩⟩
  interval_cases k
  · rw [z]; exact h0
  · exact h1
  · exact h2

/-- An address that is a multiple of `16` meets a walk's alignment fact. -/
theorem align16 {E : Env} {r o : Nat} {y : BitVec 64} (e : (Sym.ptr r (o : Int)).eval E = y) (h : y.toNat % 16 = 0) : ((alignFactAt r o 16).1.eval E).toNat < (alignFactAt r o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply] at e ⊢
  rw [e]
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem align32 {E : Env} {r o : Nat} {y : BitVec 64} (e : (Sym.ptr r (o : Int)).eval E = y) (h : y.toNat % 32 = 0) : ((alignFactAt r o 32).1.eval E).toNat < (alignFactAt r o 32).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply] at e ⊢
  rw [e]
  simp [ext, low, Width.bits]
  rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **A row of the quad in memory**, of one kind that the claim does not write at the call. -/
theorem quad_row (hx : x.Ok WInv) (hb : Buf x bs a) (ht : t < x.c.stop) {d : DataMem} {l : List (Nat × BitVec 64)} (hm : Mem x (some a) l d) (hB : BufRows x a t (x.M.n t) d)
    (i : Fin 4) : (∃ κ, (κ = .fix ∨ κ = .buf) ∧ Rg x (some a) (κ, qPtr x a t i, 38400)) ∧
      ∀ j < 4800, WordAt d (qPtr x a t i + BitVec.ofNat 64 (8 * j)) 8 (quadRow x.M t i j) := by
  obtain ⟨g1, g2⟩ := hx.inp.group
  have hs := (hx.task ht).1
  have hl : 4800 * x.M.segments ≤ x.E.nPads := hx.inp.lens.1
  have hp : 4800 * x.M.seg t + 4800 ≤ x.E.nPads := by omega
  have m1 := Nat.mod_lt i.val g1
  unfold qPtr quadRow
  by_cases h : i.val % x.M.group < x.M.n t
  · rw [ite_eq_left h]
    refine ⟨⟨.buf, .inr rfl, (hb.bufR hx).sub (by decide) ?_⟩, fun j hj ↦ ?_⟩
    · have : 38400 * (i.val % x.M.group + 1) ≤ 38400 * x.M.group := Nat.mul_le_mul_left _ m1
      show _ ≤ 38400 * x.M.group
      omega
    · simp only [ite_eq_left h]
      rw [add_off, show 8 * (4800 * (i.val % x.M.group)) + 8 * j = 38400 * (i.val % x.M.group) + 8 * j by omega]
      exact hB _ h j hj
  · rw [ite_eq_right h]
    have nP : NoWrap x.E.pads (8 * x.E.nPads) := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold NoWrap at nP
    have rd : ∀ i < 38400, PassRd x.E x.R x.WRd (x.E.pads + BitVec.ofNat 64 (8 * (4800 * x.M.seg t) + i)) := fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat (by omega) (by omega))))))))))))))
    refine ⟨⟨.fix, .inl rfl, rdR (by decide) (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega) fun i hi ↦ by rw [add_off]; exact rd i hi⟩, fun j hj ↦ ?_⟩
    simp only [ite_eq_right h]
    have := hm.rd (n := 8) hx (hx.inp.pads (x.M.seg t * 4800 + j) (by omega)) fun i hi ↦ by
      rw [add_off, show 8 * (x.M.seg t * 4800 + j) + i = 8 * (4800 * x.M.seg t) + (8 * j + i) by omega]
      exact rd _ (by omega)
    rw [add_off, show 8 * (4800 * x.M.seg t) + 8 * j = 8 * (x.M.seg t * 4800 + j) by omega]
    exact this

/-- **The slot after its sums are written.** -/
theorem slot_sums {v' : Fin 8 → ℕ → ℕ} (hx : x.Ok WInv) {d d' : DataMem} (h : SlotAt x a v d) {p : Option (BitVec 64)}
    (hd : ∀ q, x.In p .slot q → ¬ InRange (sumsAddr x.L x.c.worker) 576 q → d'.get? q = d.get? q)
    (hn : ∀ n < 72, WordAt d' (sumsAddr x.L x.c.worker + BitVec.ofNat 64 (8 * n)) 8 (v' ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))) : SlotAt x a v' d' := by
  have hr := hx.rows
  have nw := (hx.slotR (p := none)).2.1
  have nw : x.sl.toNat + 640 ≤ 2 ^ 64 := nw
  have ln : ∀ {o : Nat}, o + 8 ≤ x.L.rowsOff + 24 → ∀ i < 8, d'.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) = d.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) := fun {o} ho i hi ↦
    hd _ (slotAt_line (by omega)) fun hq ↦ by
      have e1 : (x.sl + BitVec.ofNat 64 (o + i)).toNat = x.sl.toNat + (o + i) := Sym.toNat_add_ofNat _ _ (by omega)
      have e2 : (x.sl + BitVec.ofNat 64 (x.L.rowsOff + 24)).toNat = x.sl.toNat + (x.L.rowsOff + 24) := Sym.toNat_add_ofNat _ _ (by omega)
      have hq : InRange (x.sl + BitVec.ofNat 64 (x.L.rowsOff + 24)) 576 (x.sl + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hq
      rw [add_off, Sym.inRange_iff (by rw [e2]; omega), e1, e2] at hq
      omega
  have z : slotAt x.L x.c.worker 0 = x.sl := BitVec.add_zero _
  obtain ⟨h1, h2, h3, h4⟩ := h.holds
  have hp : 8 * (preWords x.L).length ≤ x.L.rowsOff := by unfold preWords; rcases hr with hr | hr <;> simp [hr]
  refine ⟨?_, ?_, fun j hj ↦ (h1 j hj).of_agree (ln (by omega)), h2.of_agree (ln (by omega)), h3.of_agree (ln (by omega)), hn⟩
  · rw [← z, wordOf_congr (ln (by omega)), z]; exact h.full
  · rw [← h.ptr]
    unfold slotBuf Skip.wordAt
    rw [wordOf_congr (ln (by omega))]

/-- **The index of the task's weight.** -/
theorem weight_lt (hx : x.Ok WInv) (ht : t < x.c.stop) : x.M.groups * x.M.seg t + t % x.M.tasks < x.E.nEq ∧ 24 * x.E.nEq ≤ 2 ^ 64 ∧
    x.M.groups * x.M.seg t < 2 ^ 64 ∧ x.M.groups < 2 ^ 64 := by
  obtain ⟨s, -, -, -, -, n1, -⟩ := hx.task ht
  obtain ⟨-, l2, l3⟩ := hx.inp.lens
  have m := Nat.mod_lt t n1
  have h : x.M.groups * (x.M.seg t + 1) ≤ x.M.groups * x.M.segments := Nat.mul_le_mul_left _ s
  rw [Nat.mul_add, Nat.mul_one] at h
  have nw : NoWrap x.E.eqs (24 * x.E.nEq) := hx.inp.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap at nw
  omega

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
