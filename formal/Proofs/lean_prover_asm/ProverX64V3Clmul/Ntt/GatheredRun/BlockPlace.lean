module

public import ProverX64V3Clmul.Ntt.GatheredRun.CopyRun
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: where a block's lines go

A task `x` has 8 residues, `8 x` to `8 x + 7`. For one group `t` of eight lanes and one block `bl`, its group is `2^g`
rows of 8 lines: line `q` of row `i` has the lanes `8 t` to `8 t + 7` of the domain's row `bl B + 8 x + q + i step`.

- `GJob.slot`: the row of the window that line `c` goes to. `GJob.place`: the word of the window at which the block's
  first line starts.
- `dst_eq`: line `c`, where the code puts it (`lineDst`), is at the word `slot c * numNtts + 8 t`.
- `line_byte`, `line_win`, `line_W`: a line's bytes are in the window, and claim `c` owns them if it has the task `x`.
- `line_sep`: two lines share no byte. `line_align`: on a window on 64-byte lines, each line is on 32 bytes.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt

set_option Elab.async false

@[expose] public section

/-- **A block of a task**: `bl` is a block of the window, `x` a task of the pass, `t` a group of eight lanes. -/
structure BlockIx (y : GJob) (bl x t : Nat) : Prop where
  lo : y.gp.firstBlock ≤ bl
  hi : bl < y.gp.firstBlock + y.gp.held / y.gp.B
  task : 8 * x + 8 ≤ y.gp.step
  lane : 8 * t + 8 ≤ y.gp.numNtts

/-- The rows of a block's group. -/
def GJob.rows (y : GJob) : Nat := 2 ^ y.gp.g

/-- The window's row that the block's first line goes to. -/
def GJob.first (y : GJob) (bl x : Nat) : Nat := bl * y.gp.B + 8 * x - y.gp.firstRow

/-- The window's row that line `c` goes to. -/
def GJob.slot (y : GJob) (bl x c : Nat) : Nat := y.first bl x + c % 8 + c / 8 * y.gp.step

/-- The window's word at which the block's first line starts. -/
def GJob.place (y : GJob) (bl x t : Nat) : Nat := y.first bl x * y.gp.numNtts + 8 * t

/-- Where line `c` goes, as the code computes it. -/
def GJob.dst (y : GJob) (bl x t : Nat) : Nat → BitVec 64 :=
  lineDst (y.w + BitVec.ofNat 64 (8 * y.place bl x t)) (y.gp.step * y.gp.numNtts) y.gp.numNtts

end

public section

variable {y : GJob} {bl x t c : Nat}

/-- The window starts at its first block, and holds whole blocks. -/
theorem BlockIx.bounds (hok : y.gp.Ok) (h : BlockIx y bl x t) :
    y.gp.firstRow ≤ bl * y.gp.B ∧ bl * y.gp.B + y.gp.B ≤ y.gp.firstRow + y.gp.held := by
  obtain ⟨a, ha⟩ := hok.first
  obtain ⟨n, hn⟩ := hok.held
  have hB : 0 < y.gp.B := Nat.two_pow_pos _
  have e1 : y.gp.firstBlock = a := by
    unfold Gathered.firstBlock
    rw [ha, Nat.mul_div_cancel_left _ hB]
  have e2 : y.gp.held / y.gp.B = n := by rw [hn, Nat.mul_div_cancel_left _ hB]
  have h1 := h.lo
  have h2 := h.hi
  rw [e1] at h1 h2
  rw [e2] at h2
  have m1 : a * y.gp.B ≤ bl * y.gp.B := Nat.mul_le_mul_right _ h1
  have m2 : (bl + 1) * y.gp.B ≤ (a + n) * y.gp.B := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at m2
  rw [ha, hn, Nat.mul_comm y.gp.B a, Nat.mul_comm y.gp.B n]
  omega

/-- Line `c`'s row in its block. -/
theorem BlockIx.in_block (hok : y.gp.Ok) (h : BlockIx y bl x t) (hc : c < 8 * y.rows) :
    8 * x + c % 8 < y.gp.step ∧ 8 * x + c % 8 + c / 8 * y.gp.step < y.gp.B := by
  have h1 := h.task
  have hi : c / 8 + 1 ≤ y.rows := by omega
  have m : (c / 8 + 1) * y.gp.step ≤ y.rows * y.gp.step := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at m
  have e : y.gp.B = y.rows * y.gp.step := y.gp.B_eq hok.layer_g
  omega

/-- The domain's row of line `c`. -/
theorem BlockIx.row_eq (hok : y.gp.Ok) (h : BlockIx y bl x t) (c : Nat) :
    y.gp.firstRow + y.slot bl x c = bl * y.gp.B + (8 * x + c % 8 + c / 8 * y.gp.step) := by
  have h1 := (h.bounds hok).1
  unfold GJob.slot GJob.first
  omega

/-- A line's row is a row of the window. -/
theorem BlockIx.slot_lt (hok : y.gp.Ok) (h : BlockIx y bl x t) (hc : c < 8 * y.rows) : y.slot bl x c < y.gp.held := by
  have h1 := h.bounds hok
  have h2 := (h.in_block hok hc).2
  have h3 := h.row_eq hok c
  omega

/-- A line's words are in its row. -/
theorem BlockIx.word_lt (hok : y.gp.Ok) (h : BlockIx y bl x t) (hc : c < 8 * y.rows) :
    8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + 64 ≤ y.winLen := by
  have h1 : y.slot bl x c + 1 ≤ y.gp.held := h.slot_lt hok hc
  have m : (y.slot bl x c + 1) * y.gp.numNtts ≤ y.gp.held * y.gp.numNtts := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul] at m
  have h2 := h.lane
  unfold GJob.winLen
  omega

/-- **Where the code puts line `c`.** -/
theorem dst_eq (y : GJob) (bl x t c : Nat) :
    y.dst bl x t c = y.w + BitVec.ofNat 64 (8 * (y.slot bl x c * y.gp.numNtts + 8 * t)) := by
  unfold GJob.dst lineDst
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  refine congrArg (fun n => y.w + BitVec.ofNat 64 n) ?_
  unfold GJob.slot GJob.place
  rw [Nat.add_mul (y.first bl x + c % 8), Nat.add_mul (y.first bl x), Nat.mul_assoc (c / 8)]
  omega

/-- The row of a byte of a line. -/
theorem BlockIx.byte_row (h : BlockIx y bl x t) {n j : Nat} (hj : j < 64) :
    (8 * (n * y.gp.numNtts + 8 * t) + j) / 8 / y.gp.numNtts = n := by
  have h1 := h.lane
  have hn : 0 < y.gp.numNtts := by omega
  rw [show (8 * (n * y.gp.numNtts + 8 * t) + j) / 8 = 8 * t + j / 8 + n * y.gp.numNtts by omega,
    Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- A byte of a line, by its offset in the window. -/
theorem line_byte {q : BitVec 64} (hq : InRange (y.dst bl x t c) 64 q) :
    ∃ j < 64, q = y.w + BitVec.ofNat 64 (8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + j) := by
  refine ⟨(q - y.dst bl x t c).toNat, hq, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← dst_eq, BarFix.at_off]

/-- **The claim that has the task owns the line.** -/
theorem line_W (hok : y.gp.Ok) (h : BlockIx y bl x t) (hc : c < 8 * y.rows) {cl : Claim} (h1 : cl.start ≤ x)
    (h2 : x < cl.stop) {q : BitVec 64} (hq : InRange (y.dst bl x t c) 64 q) : y.W cl q := by
  obtain ⟨j, hj, rfl⟩ := line_byte hq
  have hw := h.word_lt hok hc
  have e : y.row (8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + j) = y.gp.firstRow + y.slot bl x c := by
    unfold GJob.row
    rw [h.byte_row hj]
  have et : y.task (8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + j) = x := by
    show y.row (8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + j) % y.gp.step / 8 = x
    have eB : y.gp.B = y.rows * y.gp.step := y.gp.B_eq hok.layer_g
    have hs := (h.in_block hok hc).1
    rw [e, h.row_eq hok c, eB, show bl * (y.rows * y.gp.step) + (8 * x + c % 8 + c / 8 * y.gp.step) =
      8 * x + c % 8 + (c / 8 + bl * y.rows) * y.gp.step by rw [Nat.add_mul, Nat.mul_assoc]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    omega
  exact ⟨_, by omega, rfl, by rw [et]; exact h1, by rw [et]; exact h2⟩

/-- **Two lines share no byte.** -/
theorem line_sep (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) (h : BlockIx y bl x t) {c' : Nat} (hc : c < 8 * y.rows)
    (hc' : c' < 8 * y.rows) (hne : c' ≠ c) {q : BitVec 64} (hq : InRange (y.dst bl x t c') 64 q) :
    ¬ InRange (y.dst bl x t c) 64 q := fun hq' => by
  obtain ⟨j', hj', e'⟩ := line_byte hq
  obtain ⟨j, hj, e⟩ := line_byte hq'
  have w1 := h.word_lt hok hc
  have w2 := h.word_lt hok hc'
  have o1 := win_offset (a := y.w) (n := y.winLen) (b := 8 * (y.slot bl x c * y.gp.numNtts + 8 * t) + j) (by omega) hn
  have o2 := win_offset (a := y.w) (n := y.winLen) (b := 8 * (y.slot bl x c' * y.gp.numNtts + 8 * t) + j') (by omega) hn
  rw [← e] at o1
  rw [← e', o1] at o2
  have es : y.slot bl x c = y.slot bl x c' := (h.byte_row (n := y.slot bl x c) hj).symm.trans
    ((congrArg (fun b => b / 8 / y.gp.numNtts) o2).trans (h.byte_row (n := y.slot bl x c') hj'))
  have r1 := h.row_eq hok c
  have r2 := h.row_eq hok c'
  rw [es, r2] at r1
  have s1 := (h.in_block hok hc).1
  have s2 := (h.in_block hok hc').1
  have r3 : 8 * x + c' % 8 + c' / 8 * y.gp.step = 8 * x + c % 8 + c / 8 * y.gp.step := Nat.add_left_cancel r1
  have r4 := congrArg (· % y.gp.step) r3
  simp only [Nat.add_mul_mod_self_right] at r4
  rw [Nat.mod_eq_of_lt s1, Nat.mod_eq_of_lt s2] at r4
  have r5 : c' / 8 * y.gp.step = c / 8 * y.gp.step := by omega
  have r6 := Nat.eq_of_mul_eq_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) s1) r5
  omega

/-- A line does not wrap around. -/
theorem line_nw (hok : y.gp.Ok) (hw : y.w.toNat + y.winLen ≤ 2 ^ 64) (h : BlockIx y bl x t) (hc : c < 8 * y.rows) :
    NoWrap (y.dst bl x t c) 64 := by
  have h1 := h.word_lt hok hc
  unfold NoWrap
  rw [dst_eq, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A line of a window on 64-byte lines is on 32 bytes**, for `vmovntdq`. -/
theorem line_align (hok : y.gp.Ok) (hw : y.w.toNat + y.winLen ≤ 2 ^ 64) (h : BlockIx y bl x t)
    (h8 : y.gp.numNtts % 8 = 0) (ha : y.w.toNat % 64 = 0) (hc : c < 8 * y.rows) : (y.dst bl x t c).toNat % 32 = 0 := by
  have h1 := h.word_lt hok hc
  obtain ⟨n, hn⟩ : ∃ n, y.slot bl x c * y.gp.numNtts = 8 * n := by
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h8
    exact ⟨y.slot bl x c * m, by rw [hm, Nat.mul_left_comm]⟩
  rw [dst_eq, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), hn]
  omega

end

#guard_axioms dst_eq
#guard_axioms line_W
#guard_axioms line_sep
#guard_axioms line_align

end ProverX64V3Clmul.Ntt.GatheredRun
