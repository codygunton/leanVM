module

public import ProverX64V3Clmul.Ntt.GatheredRun.BlockPlace
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: the rows that its blocks write

- `GroupAt`: a group's words in memory. `GJob.msgG` is the group that `Stage::fill` writes, `GJob.blockG` the group
  that the layers of a block leave.
- `Done`: the blocks of a set are written, in the window.
- `block_sep`: two blocks share no byte. So `Done.step`: a block's write-back adds the block and keeps the others.
- `Done.rows`: when all the claim's blocks are written, its rows are those of its effect.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Ntt
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- Byte `j` of line `c` of a group: line `c` is the words `8 (c % 8)` to `8 (c % 8) + 7` of row `c / 8`. -/
def groupByte (G : Nat → Nat → K) (c j : Nat) : UInt8 := (G (c / 8) (8 * (c % 8) + j / 8)).toBytes.getD (j % 8) 0

/-- **The group `G` is at `s`**: `R` rows of 64 words. -/
def GroupAt (d : DataMem) (s : BitVec 64) (R : Nat) (G : Nat → Nat → K) : Prop :=
  ∀ c < 8 * R, ∀ j < 64, d.get? (s + BitVec.ofNat 64 (64 * c + j)) = some (groupByte G c j)

/-- **The group of task `x`** and of the lanes from `8 t`: the message's rows. -/
def GJob.msgG (y : GJob) (x t i j : Nat) : K :=
  (y.src.model y.msg).buf y.gp.B y.gp.firstRow y.gp.numNtts (fun _ _ => 0) (8 * x + j / 8 + i * y.gp.step)
    (8 * t + j % 8)

/-- **The group after the layers of block `bl`**: the rows that the pass leaves. -/
def GJob.blockG (y : GJob) (bl x t i j : Nat) : K :=
  y.out (bl * y.gp.B + (8 * x + j / 8 + i * y.gp.step)) (8 * t + j % 8)

/-- **The claim's blocks in `P` are written**, in the window. -/
def Done (y : GJob) (c : Claim) (d : DataMem) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ bl x t, BlockIx y bl x t → c.start ≤ x → x < c.stop → P bl x t → ∀ q < 8 * y.rows, ∀ j < 64,
    d.get? (y.dst bl x t q + BitVec.ofNat 64 j) = some (groupByte (y.blockG bl x t) q j)

end

public section

/-- A quotient and its remainder are one. -/
theorem split_eq {a a' r r' B : Nat} (h : a * B + r = a' * B + r') (h1 : r < B) (h2 : r' < B) : a = a' ∧ r = r' := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have e : (r + a * B) / B = (r' + a' * B) / B := by rw [Nat.add_comm r, Nat.add_comm r', h]
  rw [Nat.add_mul_div_right r a hB, Nat.add_mul_div_right r' a' hB, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
    Nat.zero_add, Nat.zero_add] at e
  subst e
  exact ⟨rfl, Nat.add_left_cancel h⟩

variable {y : GJob} {bl x t bl' x' t' : Nat} {c : Claim} {d d' : DataMem}

/-- **Two blocks share no byte.** -/
theorem block_sep (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) (h : BlockIx y bl x t) (h' : BlockIx y bl' x' t')
    (hne : ¬ (bl = bl' ∧ x = x' ∧ t = t')) {q q' : Nat} (hq : q < 8 * y.rows) (hq' : q' < 8 * y.rows) {p : BitVec 64}
    (hp : InRange (y.dst bl x t q) 64 p) : ¬ InRange (y.dst bl' x' t' q') 64 p := fun hp' => by
  obtain ⟨j, hj, e⟩ := line_byte hp
  obtain ⟨j', hj', e'⟩ := line_byte hp'
  have w1 := h.word_lt hok hq
  have w2 := h'.word_lt hok hq'
  have o1 := win_offset (a := y.w) (n := y.winLen) (b := 8 * (y.slot bl x q * y.gp.numNtts + 8 * t) + j) (by omega) hn
  have o2 := win_offset (a := y.w) (n := y.winLen) (b := 8 * (y.slot bl' x' q' * y.gp.numNtts + 8 * t') + j')
    (by omega) hn
  rw [← e] at o1
  rw [← e', o1] at o2
  have es : y.slot bl x q = y.slot bl' x' q' := (h.byte_row (n := y.slot bl x q) hj).symm.trans
    ((congrArg (fun b => b / 8 / y.gp.numNtts) o2).trans (h'.byte_row (n := y.slot bl' x' q') hj'))
  rw [es] at o2
  have et : t = t' := by omega
  have r1 := h.row_eq hok q
  have r2 := h'.row_eq hok q'
  rw [es, r2] at r1
  obtain ⟨a1, a2⟩ := h.in_block hok hq
  obtain ⟨b1, b2⟩ := h'.in_block hok hq'
  obtain ⟨eb, er⟩ := split_eq r1 b2 a2
  have er' : q' / 8 * y.gp.step + (8 * x' + q' % 8) = q / 8 * y.gp.step + (8 * x + q % 8) := by omega
  have ex := (split_eq er' b1 a1).2
  exact hne ⟨eb.symm, by omega, et⟩

/-- The blocks of `P` stay written where the claim's bytes do not change. -/
theorem Done.keep {P : Nat → Nat → Nat → Prop} (h : Done y c d P) (hok : y.gp.Ok)
    (hs : ∀ q, y.W c q → d'.get? q = d.get? q) : Done y c d' P := fun bl x t hx h1 h2 hp q hq j hj =>
  (hs _ (line_W hok hx hq h1 h2 (ProverAsm.Runtime.inRange_ofLt hj))).trans (h bl x t hx h1 h2 hp q hq j hj)

/-- A smaller set. -/
theorem Done.mono {P P' : Nat → Nat → Nat → Prop} (h : Done y c d P)
    (hP : ∀ bl x t, BlockIx y bl x t → c.start ≤ x → x < c.stop → P' bl x t → P bl x t) : Done y c d P' :=
  fun bl x t hx h1 h2 hp => h bl x t hx h1 h2 (hP bl x t hx h1 h2 hp)

/-- **A block's write-back** adds the block and keeps the others. -/
theorem Done.step {P : Nat → Nat → Nat → Prop} (h : Done y c d P) (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64)
    (hx : BlockIx y bl x t) {s : BitVec 64} (hG : GroupAt d s y.rows (y.blockG bl x t)) {V : BitVec 64 → Prop}
    (hD : Drained d d' (y.dst bl x t) s (8 * y.rows) V) (hV : ∀ q, y.W c q → ¬ V q) :
    Done y c d' fun b x' t' => P b x' t' ∨ (b = bl ∧ x' = x ∧ t' = t) := by
  intro b x' t' hx' h1 h2 hp q hq j hj
  have hin : InRange (y.dst b x' t' q) 64 (y.dst b x' t' q + BitVec.ofNat 64 j) := ProverAsm.Runtime.inRange_ofLt hj
  by_cases he : b = bl ∧ x' = x ∧ t' = t
  · obtain ⟨rfl, rfl, rfl⟩ := he
    exact (hD.done q hq j hj).trans (hG q hq j hj)
  · refine (hD.same _ fun h' => ?_).trans (h b x' t' hx' h1 h2 (hp.resolve_right he) q hq j hj)
    rcases h' with ⟨q', hq', hin'⟩ | h'
    · exact block_sep hok hn hx' hx he hq hq' hin hin'
    · exact hV _ (line_W hok hx' hq h1 h2 hin) h'

/-- The pass's step is a multiple of 8. -/
theorem step_mod (gp : Gathered) (h : 8 ≤ gp.step) : gp.step % 8 = 0 := by
  have h3 : 3 ≤ gp.logStep := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h1 : gp.step ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hlt)
    omega
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h3)

/-- **The block, the line and the byte of a byte of the claim's rows.** -/
theorem byte_place (hok : y.gp.Ok) (h8 : y.gp.numNtts % 8 = 0) (hp : 0 < y.gp.numNtts) (hs : 8 ≤ y.gp.step) {b : Nat}
    (hb : b < y.winLen) : ∃ bl t q j, BlockIx y bl (y.task b) t ∧ q < 8 * y.rows ∧ j < 64 ∧
      8 * (y.slot bl (y.task b) q * y.gp.numNtts + 8 * t) + j = b ∧
      groupByte (y.blockG bl (y.task b) t) q j = (y.out (y.row b) (b / 8 % y.gp.numNtts)).toBytes.getD (b % 8) 0 := by
  have hB : 0 < y.gp.B := Nat.two_pow_pos _
  have hst : 0 < y.gp.step := Nat.two_pow_pos _
  have hsm := step_mod y.gp hs
  have hr1 : y.gp.firstRow ≤ y.row b := Nat.le_add_right _ _
  have hr2 := GJob.row_lt hb
  obtain ⟨hdec, hi⟩ := y.gp.row_decomp hok.layer_g (y.row b)
  have hr : y.row b % y.gp.step < y.gp.step := Nat.mod_lt _ hst
  have hl : b / 8 % y.gp.numNtts < y.gp.numNtts := Nat.mod_lt _ hp
  -- the parts, as variables
  obtain ⟨r, er⟩ : ∃ r, r = y.row b % y.gp.step := ⟨_, rfl⟩
  obtain ⟨l, el⟩ : ∃ l, l = b / 8 % y.gp.numNtts := ⟨_, rfl⟩
  obtain ⟨i, ei⟩ : ∃ i, i = y.row b % y.gp.B / y.gp.step := ⟨_, rfl⟩
  have et : y.task b = r / 8 := by rw [er]; rfl
  rw [← er] at hdec hr
  rw [← el] at hl
  rw [← ei] at hdec hi
  have hx : BlockIx y (y.row b / y.gp.B) (r / 8) (l / 8) := by
    refine ⟨Nat.div_le_div_right hr1, (Nat.div_lt_iff_lt_mul hB).mpr ?_, by omega, by omega⟩
    show y.row b < (y.gp.firstRow / y.gp.B + y.gp.held / y.gp.B) * y.gp.B
    rw [Nat.add_mul, Nat.div_mul_cancel hok.first, Nat.div_mul_cancel hok.held]
    exact hr2
  have hq : 8 * i + r % 8 < 8 * y.rows := by
    have : i < y.rows := hi
    omega
  have q1 : (8 * i + r % 8) / 8 = i := by omega
  have q2 : (8 * i + r % 8) % 8 = r % 8 := by omega
  have erow : y.row b / y.gp.B * y.gp.B + (8 * (r / 8) + r % 8 + i * y.gp.step) = y.row b := by omega
  refine ⟨y.row b / y.gp.B, l / 8, 8 * i + r % 8, 8 * (l % 8) + b % 8, by rw [et]; exact hx, hq, by omega, ?_, ?_⟩
  · have e1 := hx.row_eq hok (8 * i + r % 8)
    rw [q1, q2, erow] at e1
    have e2 : y.slot (y.row b / y.gp.B) (r / 8) (8 * i + r % 8) = b / 8 / y.gp.numNtts := by
      refine Nat.add_left_cancel (n := y.gp.firstRow) (e1.trans ?_)
      rfl
    rw [et, e2]
    have e3 : b / 8 / y.gp.numNtts * y.gp.numNtts + l = b / 8 := by
      rw [el]
      exact Nat.div_add_mod' _ _
    omega
  · have j1 : (8 * (l % 8) + b % 8) / 8 = l % 8 := by omega
    have j2 : (8 * (l % 8) + b % 8) % 8 = b % 8 := by omega
    have j3 : (8 * (r % 8) + l % 8) / 8 = r % 8 := by omega
    have j4 : (8 * (r % 8) + l % 8) % 8 = l % 8 := by omega
    have j5 : 8 * (l / 8) + l % 8 = l := by omega
    unfold groupByte GJob.blockG
    rw [q1, q2, j1, j2, j3, j4, j5, et, erow, el]

/-- **All the claim's blocks written, its rows are those of its effect.** -/
theorem Done.rows (h : Done y c d fun _ _ _ => True) (hok : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64)
    (h8 : y.gp.numNtts % 8 = 0) (hp : 0 < y.gp.numNtts) (hs : 8 ≤ y.gp.step) (M : DataMem) {q : BitVec 64}
    (hq : y.W c q) : d.get? q = (y.eff c M).get? q := by
  obtain ⟨b, hb, rfl, h1, h2⟩ := hq
  obtain ⟨bl, t, p, j, hx, hp', hj, eb, eg⟩ := byte_place hok h8 hp hs hb
  have e := h bl (y.task b) t hx h1 h2 trivial p hp' j hj
  rw [dst_eq, BitVec.add_assoc, ← BitVec.ofNat_add, eb, eg] at e
  rw [e, GJob.eff_byte hn c M hb, loopEff_in _ (GJob.own_byte hok hb) h1 h2]

end

#guard_axioms block_sep
#guard_axioms Done.rows

end ProverX64V3Clmul.Ntt.GatheredRun
