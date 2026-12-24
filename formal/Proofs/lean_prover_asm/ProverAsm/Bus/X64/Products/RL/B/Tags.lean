module

public import ProverAsm.Bus.X64.Products.RL.B.CoSteps

/-!
# `RL`'s scalar message (part b): the slots and their tags

From `TOPOLOGY` ready (6632) to the tags cleared (6765), for each tree:

- `ti_next`: the slots' `posix_memalign` to 6658 (`b_posix`), or no slot to 6765; the overflow
  branch (8829) refuted by the workers' count below `2^32` (`ovfP_small`, `RL.E.sN_T`), the tags'
  loops not reached without the call (`cT`, `cS`).
- `pa_next`: from 6658 the tags' loops' entries (`b_win`, `winOk`) with their facts (`Z4b`, `Z1b`,
  from `TOPOLOGY`'s count, `lkOk` with `paSp`), no slot to 6765, or `posix_memalign`'s failure
  (9309, a stop).
- The loops (`z4_out`, `z1_out`): each edge by `RL.z_edge` (`zB_edge`): the window in the slots'
  block (`ZZ`, `win_z4`, `win_z1`), part b's facts carried as the loops change only their ghosts
  (`xb_congr`, `zKeep`), the tags' facts by the walks' ghosts and branches (`zLk`), the slots or
  bytes to go down.
- `b_tags`: from 6632 to 6765 with part b's facts, or `posix_memalign`'s failure.
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open R BIN
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ### The tags' facts -/

/-- In the loop that clears four tags at once (6744): the slots done (1162) and to do so (1163),
multiples of four, at least four to go; those and the slots left over (1164, fewer than four) the
slots' count (1193); the window (1165) at the next slot of the block (1158), `128` bytes a slot. -/
def Z4b (g : Nat → BitVec 64) : Prop :=
  (g 1162).toNat % 4 = 0 ∧ (g 1162).toNat + 4 ≤ (g 1163).toNat ∧ (g 1163).toNat % 4 = 0 ∧
    (g 1163).toNat + (g 1164).toNat = (g 1193).toNat ∧ (g 1164).toNat < 4 ∧
    g 1165 = g 1158 + BitVec.ofNat 64 (128 * (g 1162).toNat)

/-- In the loop that clears one tag at a time (6760): from the slot `c` (1166) the slots left over's
bytes (1164, within the count's), the offset (1167) at one of them; the tag's window (1165) at the
slot. -/
def Z1b (g : Nat → BitVec 64) : Prop :=
  ∃ c : Nat, g 1166 = g 1158 + BitVec.ofNat 64 (128 * c) ∧ 128 * c + (g 1164).toNat ≤ 128 * (g 1193).toNat ∧
    (g 1164).toNat % 128 = 0 ∧ (g 1167).toNat % 128 = 0 ∧ (g 1167).toNat < (g 1164).toNat ∧
    g 1165 = g 1166 + g 1167

/-- The tags' facts at cut `i` (`Z4b`, `Z1b`; none elsewhere). -/
def ZI (i : Nat) (g : Nat → BitVec 64) : Prop :=
  if i = 6744 then Z4b g else if i = 6760 then Z1b g else True

theorem zi_6744 {g : Nat → BitVec 64} : ZI 6744 g ↔ Z4b g := by simp [ZI]

theorem zi_6760 {g : Nat → BitVec 64} : ZI 6760 g ↔ Z1b g := by simp [ZI]

theorem zi_6765 {g : Nat → BitVec 64} : ZI 6765 g := by simp [ZI]

/-- Part b's facts and the tags'. -/
def XZ (t T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop) (i : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  XB t T sc bk i σ g d ∧ ZI i g

/-! ### The cuts -/

theorem tgts_z : ∀ t < 3, ∀ n ∈ [6658, 6744, 6760, 6765], (tgts t).find? (·.i == n) = some (cutAt t n)
  | 0, _, _, hn | 1, _, _, hn | 2, _, _, hn => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> rfl
  | _ + 3, h, _, _ => absurd h (by omega)

theorem cutAt_z {t n : Nat} (ht : t < 3) (hn : n ∈ [6658, 6744, 6760, 6765]) : (cutAt t n).i = n := by
  simpa using List.find?_some (tgts_z t ht n hn)

theorem wc_z : ∀ t < 3, isWin (cutAt t 6658) = true ∧ isWin (cutAt t 6744) = true ∧
    isWin (cutAt t 6760) = true ∧ isWin (cutAt t 6765) = true ∧ isPlain (cutAt t 6658) = true := by
  decide +kernel

theorem rs_z : ∀ t < 3, (cutAt t 6744).rs[26]? = some (1165, 512) ∧ (cutAt t 6760).rs[26]? = some (1165, 8) ∧
    (cutAt t 6765).rs.length ≤ 26 ∧ (cutAt t 6658).rs.length ≤ 26 := by decide +kernel

theorem al_z : ∀ t < 3, (cutAt t 6744).aliases.drop 2 = [] ∧ (cutAt t 6765).aliases.drop 2 = [] ∧
    (cutAt t 6760).aliases.drop 2 = [(.bin .add .W64 (.var 1166) (.var 1167), 26, 0)]
  | 0, _ | 1, _ | 2, _ => ⟨rfl, rfl, rfl⟩
  | _ + 3, h => absurd h (by omega)

theorem bs_z : ∀ t < 3, (bsS t 6760 = bsS t 6744 ∧ bdS t 6760 = bdS t 6744 ∧ fS t 6760 = fS t 6744) ∧
    (bsS t 6765 = bsS t 6744 ∧ bdS t 6765 = bdS t 6744 ∧ fS t 6765 = fS t 6744) ∧ ZZ ∈ bsS t 6744
  | 0, _ | 1, _ | 2, _ => ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide⟩
  | _ + 3, h => absurd h (by omega)

theorem zHs_26 : ∀ i, ∀ r ∈ zHs i, r = 26 := by
  intro i r hr
  unfold zHs at hr
  split at hr
  · exact List.mem_singleton.mp hr
  · cases hr

/-- The ghosts part b's facts at tree `t`'s cut at `i` read. -/
def xbV (t i : Nat) : List Nat :=
  (bsS t i).flatMap SBlk.vars ++ (bdS t i).flatMap (·.1.vars) ++ (fS t i).flatMap fun q => q.1.vars ++ q.2.1.vars

theorem xbV_keep : ∀ t < 3, ∀ j ∈ xbV t 6744, zKeep j = true := by decide +kernel

/-! ### Part b's facts across the tags' loops -/

section
variable {t T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}

/-- **Part b's facts at the ghosts they read**: at a cut with the same `Vec`s, ranges and fits, at
ghosts that agree on those `xbV` names, to memory that keeps the scratches' cells. -/
theorem xb_congr {i i' : Nat} (hb : bsS t i' = bsS t i) (hd : bdS t i' = bdS t i) (hf : fS t i' = fS t i)
    {g g' : Nat → BitVec 64} (hg : ∀ j ∈ xbV t i, g' j = g j) {d d' : MachineData}
    (hc : CellsKept T sc d.dmem d'.dmem) (h : XB t T sc bk i σ g d) : XB t T sc bk i' σ g' d' := by
  obtain ⟨ho, hbd, hfit⟩ := h
  have e : blks g' (bsS t i') = blks g (bsS t i) := by
    rw [hb]
    exact List.flatMap_congr fun b hb' => blk_congr fun j hj => hg j (by
      simp only [xbV, List.mem_append, List.mem_flatMap]
      exact .inl (.inl ⟨b, hb', hj⟩))
  refine ⟨by rw [e]; exact ho.keep hc fun _ h => h, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hd] at hq
    have e' : q.1.eval g' = q.1.eval g := GT.eval_congr _ fun j hj => hg j (by
      simp only [xbV, List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨q, hq, hj⟩))
    rw [e']
    exact hbd q hq
  · rw [hf] at hq
    have e1 : q.1.eval g' = q.1.eval g := GT.eval_congr _ fun j hj => hg j (by
      simp only [xbV, List.mem_append, List.mem_flatMap]
      exact .inr ⟨q, hq, .inl hj⟩)
    have e2 : q.2.1.eval g' = q.2.1.eval g := GT.eval_congr _ fun j hj => hg j (by
      simp only [xbV, List.mem_append, List.mem_flatMap]
      exact .inr ⟨q, hq, .inr hj⟩)
    have := hfit q hq
    unfold FitG at this ⊢
    rwa [e1, e2]

/-- The slots' block (`ZZ`: 1158, `128 ·` the count 1193) at ghosts `g`, of a nonzero count. -/
theorem zz_mem {i : Nat} (hb : ZZ ∈ bsS t i) {g : Nat → BitVec 64} (h0 : g 1193 ≠ 0) :
    (g 1158, 128 * (g 1193).toNat) ∈ blks g (bsS t i) :=
  blk_mem hb (by rw [show blk g ZZ = vblk 128 (g 1193) (g 1158) from rfl]; exact vblk_mem h0)

/-- The slots' bytes below `2^63`: none, or the live block part b holds. -/
theorem zz_bound {i : Nat} (hb : ZZ ∈ bsS t i) {g : Nat → BitVec 64} {d : MachineData} {dm : DataMem}
    (hx : XB t T sc bk i σ g d) (hlm : LiveMapped σ dm) : 128 * (g 1193).toNat < 2 ^ 63 := by
  by_cases h0 : g 1193 = 0
  · rw [h0]; decide
  · exact (hlm _ (hx.1.live _ (zz_mem hb h0)).1).2.2.2

/-- **`z4`'s window** (512 bytes from 1165) in the slots' block (`Z4b`). -/
theorem win_z4 (ht : t < 3) {g : Nat → BitVec 64} {d : MachineData} (hx : XB t T sc bk 6744 σ g d)
    (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2) (hz : Z4b g) : WinIn bk σ g (cutAt t 6744) := by
  intro u n hr
  rw [(rs_z t ht).1] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  obtain ⟨-, h2, -, h4, -, h6⟩ := hz
  have h0 : g 1193 ≠ 0 := fun h => by
    have h' : (g 1193).toNat = 0 := by rw [h]; rfl
    omega
  obtain ⟨hlv, hbk⟩ := hx.1.live _ (zz_mem (bs_z t ht).2.2 h0)
  have hw := hnw _ hlv
  unfold NoWrap at hw
  dsimp only at hw
  refine ⟨_, hlv, hbk, ?_, ?_⟩ <;> dsimp only <;> rw [h6, toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **`z1`'s window** (8 bytes at the slot plus the offset) in the slots' block (`Z1b`). -/
theorem win_z1 (ht : t < 3) {g : Nat → BitVec 64} {d : MachineData} (hx : XB t T sc bk 6760 σ g d)
    (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2) (hz : Z1b g) : WinIn bk σ g (cutAt t 6760) := by
  intro u n hr
  rw [(rs_z t ht).2.1] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := hz
  have h0 : g 1193 ≠ 0 := fun h => by
    have h' : (g 1193).toNat = 0 := by rw [h]; rfl
    omega
  have hb : ZZ ∈ bsS t 6760 := by rw [(bs_z t ht).1.1]; exact (bs_z t ht).2.2
  obtain ⟨hlv, hbk⟩ := hx.1.live _ (zz_mem hb h0)
  have hw := hnw _ hlv
  unfold NoWrap at hw
  dsimp only at hw
  have e66 : (g 1166).toNat = (g 1158).toNat + 128 * c := by rw [h1, toNat_add_ofNat _ _ (by omega)]
  refine ⟨_, hlv, hbk, ?_, ?_⟩ <;> dsimp only <;>
    rw [h6, BitVec.toNat_add, e66, Nat.mod_eq_of_lt (by omega)] <;> omega

/-- **A tags' cut's window** in the slots' block, none at 6765. -/
theorem win_zj (ht : t < 3) {j : Nat} (hj : j = 6765 ∨ j = 6744 ∨ j = 6760) {g : Nat → BitVec 64}
    {d : MachineData} (hx : XB t T sc bk j σ g d) (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2) (hz : ZI j g) :
    WinIn bk σ g (cutAt t j) := by
  rcases hj with rfl | rfl | rfl
  · exact winIn_none (rs_z t ht).2.2.1
  · exact win_z4 ht hx hnw (zi_6744.mp hz)
  · exact win_z1 ht hx hnw (zi_6760.mp hz)

end

/-! ### The arithmetic of the tags' loops -/

/-- The slots left over, as the code computes them: the count's low 32 bits' low two bits. -/
theorem and3t_toNat (x : BitVec 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 3)).toNat = x.toNat % 4 := by
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  have : (BitVec.ofNat 64 3).toNat = 3 := rfl
  rw [this, show (3 : Nat) % 2 ^ 32 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The slots to do four at a time: the count's multiple of four. -/
theorem mask57_toNat (x : BitVec 64) (h : x.toNat < 2 ^ 57) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 144115188075855868)).toNat = x.toNat - x.toNat % 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  have : (BitVec.ofNat 64 144115188075855868).toNat = 144115188075855868 := rfl
  rw [this]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x.toNat - x.toNat % 4 = x.toNat / 2 ^ 2 * 2 ^ 2 by omega, Nat.testBit_mul_two_pow]
  by_cases h57 : 57 ≤ i
  · have h1 : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) h57))
    have h2 : Nat.testBit 144115188075855868 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 144115188075855868 < 2 ^ 57)
        (Nat.pow_le_pow_right (by omega) h57))
    rw [h1, h2]
    by_cases h2 : 2 ≤ i
    · simp only [Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega, h1, h2, decide_true, Bool.and_false]
    · simp [h2]
  · by_cases h2 : 2 ≤ i
    · simp only [Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega, h2, decide_true, Bool.true_and]
      have : Nat.testBit 144115188075855868 i = true :=
        (by decide : ∀ i < 57, 2 ≤ i → Nat.testBit 144115188075855868 i = true) i (by omega) h2
      rw [this, Bool.and_true]
    · have : Nat.testBit 144115188075855868 i = false :=
        (by decide : ∀ i < 2, Nat.testBit 144115188075855868 i = false) i (by omega)
      simp [this, h2]

/-- `x << 7` at 32 bits of `x` below `4`: `128 x`. -/
theorem shl7w_toNat {x : BitVec 64} (h : x.toNat < 4) :
    (BinOp.apply .shl .W32 x (BitVec.ofNat 64 7)).toNat = 128 * x.toNat := by
  have h7 : shiftCount .W32 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, h7, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 7 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 7 < 2 ^ 64)]
  omega

/-- The first slot past four more, as the code computes it: `b + 128 (c + 4)`. -/
theorem next128_eq {b c : BitVec 64} (h : 128 * (c.toNat + 4) < 2 ^ 64) :
    BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) c) (BitVec.ofNat 64 7)) =
      b + BitVec.ofNat 64 (128 * (c.toNat + 4)) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  refine congrArg (b + ·) ?_
  apply BitVec.eq_of_toNat_eq
  have h4 : (BitVec.ofNat 64 4 + c).toNat = c.toNat + 4 := by
    rw [BitVec.toNat_add]; have : (BitVec.ofNat 64 4).toNat = 4 := rfl; rw [this]; omega
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h4, BitVec.toNat_ofNat]
  rw [h64] at h ⊢
  omega

/-- Less `2^64 - 128`: plus `128`. -/
theorem sub128_eq (x : BitVec 64) :
    BinOp.apply .sub .W64 x (BitVec.ofNat 64 18446744073709551488) = x + BitVec.ofNat 64 128 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.sub_eq_add_neg, show -(BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 128 from rfl]

/-- `4 + x` below `y`. -/
theorem add4b_toNat {x y : BitVec 64} (h : x.toNat + 4 ≤ y.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 4) x).toNat = x.toNat + 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := y.isLt
  omega

/-- `x + 128` below `y`. -/
theorem add128_toNat {x y : BitVec 64} (h : x.toNat + 128 ≤ y.toNat) :
    (x + BitVec.ofNat 64 128).toNat = x.toNat + 128 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := y.isLt
  omega

theorem pos_of_ne0 {x : BitVec 64} (h : x ≠ 0) : 0 < x.toNat := by
  rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)) h
  · exact h0

/-- The count less one (`cz3`'s operand): the count's less one, the count not `0`. -/
theorem sub1_toNat {x : BitVec 64} (h : x ≠ 0) : (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact toNat_sub_ofNat (by have := pos_of_ne0 h; omega)

/-! ### The tags' facts along an edge -/

/-- 6658 to `z4`: four slots or more. -/
theorem pa_z4 {g g' : Nat → BitVec 64} {x : BitVec 64} (h3 : 3 ≤ (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)).toNat)
    (h0 : x ≠ 0) (hb : x.toNat < 2 ^ 57) (e93 : g' 1193 = x)
    (e63 : g' 1163 = BinOp.apply .and .W64 x (BitVec.ofNat 64 144115188075855868))
    (e64 : g' 1164 = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 3))
    (e62 : g' 1162 = BitVec.ofNat 64 0)
    (e65 : g' 1165 = BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 1158) (BitVec.ofNat 64 384)) (BitVec.ofNat 64 384))
    (e58 : g' 1158 = g 1158) : Z4b g' := by
  rw [sub1_toNat h0] at h3
  have a63 : (g' 1163).toNat = x.toNat - x.toNat % 4 := by rw [e63, mask57_toNat _ hb]
  have a64 : (g' 1164).toNat = x.toNat % 4 := by rw [e64, and3t_toNat]
  have a62 : (g' 1162).toNat = 0 := by rw [e62]; rfl
  have a93 : (g' 1193).toNat = x.toNat := by rw [e93]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [e65, e58, a62]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_sub_cancel, Nat.mul_zero, BitVec.add_zero]

/-- 6658 to `z1`: one to three slots. -/
theorem pa_z1 {g g' : Nat → BitVec 64} {x : BitVec 64} (h3 : (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)).toNat < 3)
    (h0 : x ≠ 0) (e93 : g' 1193 = x)
    (e64 : g' 1164 = BinOp.apply .shl .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 7))
    (e67 : g' 1167 = BitVec.ofNat 64 0) (e66 : g' 1166 = g 1158)
    (e65 : g' 1165 = BinOp.apply .add .W64 (g 1158) (BitVec.ofNat 64 0)) (e58 : g' 1158 = g 1158) : Z1b g' := by
  rw [sub1_toNat h0] at h3
  have hx := pos_of_ne0 h0
  have a64 : (g' 1164).toNat = 128 * x.toNat := by
    rw [e64, shl7w_toNat (by rw [and3t_toNat]; omega), and3t_toNat]; omega
  have a67 : (g' 1167).toNat = 0 := by rw [e67]; rfl
  have a93 : (g' 1193).toNat = x.toNat := by rw [e93]
  refine ⟨0, by rw [e66, e58]; simp, by omega, by omega, by omega, by omega, ?_⟩
  rw [e65, e66, e67]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `z4` to itself: four more slots. -/
theorem z4_z4b {g g' : Nat → BitVec 64} (hz : Z4b g)
    (hne : g 1163 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1162))
    (e62 : g' 1162 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1162)) (e63 : g' 1163 = g 1163)
    (e64 : g' 1164 = g 1164) (e65 : g' 1165 = g 1165 + BitVec.ofNat 64 512) (e93 : g' 1193 = g 1193)
    (e58 : g' 1158 = g 1158) :
    Z4b g' ∧ (g' 1163).toNat - (g' 1162).toNat < (g 1163).toNat - (g 1162).toNat := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have hx := add4b_toNat h2
  have hne' : (g 1163).toNat ≠ (g 1162).toNat + 4 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hx]; exact h))
  have a62 : (g' 1162).toNat = (g 1162).toNat + 4 := by rw [e62, hx]
  have a63 : (g' 1163).toNat = (g 1163).toNat := by rw [e63]
  have a64 : (g' 1164).toNat = (g 1164).toNat := by rw [e64]
  have a93 : (g' 1193).toNat = (g 1193).toNat := by rw [e93]
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
  rw [e65, e58, h6, a62, BitVec.add_assoc, show 128 * ((g 1162).toNat + 4) = 128 * (g 1162).toNat + 512 by omega,
    BitVec.ofNat_add]

/-- `z4` to `z1`: the slots left over. -/
theorem z4_z1b {g g' : Nat → BitVec 64} (hz : Z4b g)
    (heq : g 1163 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1162)) (h64 : g 1164 ≠ 0)
    (hb : 128 * (g 1193).toNat < 2 ^ 63)
    (e66 : g' 1166 = BinOp.apply .add .W64 (g 1158)
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 1162)) (BitVec.ofNat 64 7)))
    (e67 : g' 1167 = BitVec.ofNat 64 0) (e64 : g' 1164 = BinOp.apply .shl .W32 (g 1164) (BitVec.ofNat 64 7))
    (e65 : g' 1165 = g' 1166 + g' 1167) (e93 : g' 1193 = g 1193) (e58 : g' 1158 = g 1158) : Z1b g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have h63 : (g 1163).toNat = (g 1162).toNat + 4 := by rw [heq, add4b_toNat h2]
  have h64' := pos_of_ne0 h64
  have a64 : (g' 1164).toNat = 128 * (g 1164).toNat := by rw [e64, shl7w_toNat h5]
  have a67 : (g' 1167).toNat = 0 := by rw [e67]; rfl
  have a93 : (g' 1193).toNat = (g 1193).toNat := by rw [e93]
  exact ⟨(g 1162).toNat + 4, by rw [e66, next128_eq (by omega), e58], by omega, by omega, by omega, by omega, e65⟩

/-- `z1` to itself: the next slot. -/
theorem z1_z1b {g g' : Nat → BitVec 64} (hz : Z1b g) (hne : g 1164 ≠ g 1167 + BitVec.ofNat 64 128)
    (e67 : g' 1167 = g 1167 + BitVec.ofNat 64 128) (e66 : g' 1166 = g 1166) (e64 : g' 1164 = g 1164)
    (e65 : g' 1165 = g' 1166 + g' 1167) (e93 : g' 1193 = g 1193) (e58 : g' 1158 = g 1158) :
    Z1b g' ∧ (g' 1164).toNat - (g' 1167).toNat < (g 1164).toNat - (g 1167).toNat := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := hz
  have h128 : (g 1167).toNat + 128 ≤ (g 1164).toNat := by omega
  have hx := add128_toNat h128
  have hne' : (g 1164).toNat ≠ (g 1167).toNat + 128 := fun h => hne (BitVec.eq_of_toNat_eq (by rw [hx]; exact h))
  have a67 : (g' 1167).toNat = (g 1167).toNat + 128 := by rw [e67, hx]
  have a64 : (g' 1164).toNat = (g 1164).toNat := by rw [e64]
  have a93 : (g' 1193).toNat = (g 1193).toNat := by rw [e93]
  exact ⟨⟨c, by rw [e66, e58]; exact h1, by omega, by omega, by omega, by omega, e65⟩, by omega⟩

/-! ### The branches -/

section
variable [Kraken.Labels] {env : Env}

theorem cz4_true (h : cz4.eval env = true) :
    env.vars 1163 ≠ BinOp.apply .add .W64 (BitVec.ofNat 64 4) (env.vars 1162) := by
  simpa [cz4, SBool.eval, CmpOp.apply, Sym.eval] using h

theorem cz4_false (h : cz4.eval env = false) :
    env.vars 1163 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (env.vars 1162) := by
  simpa [cz4, SBool.eval, CmpOp.apply, Sym.eval] using h

theorem c64_false (h : c64.eval env = false) : env.vars 1164 ≠ 0 := by
  simpa [c64, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using h

theorem cz1_true (h : cz1.eval env = true) : env.vars 1164 ≠ env.vars 1167 + BitVec.ofNat 64 128 := by
  rw [← sub128_eq]
  simpa [cz1, SBool.eval, CmpOp.apply, Sym.eval] using h

theorem cz3_true (h : cz3.eval env = true) :
    3 ≤ (BinOp.apply .sub .W64 (thr.eval env) (BitVec.ofNat 64 1)).toNat := by
  simp only [cz3, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_true', BitVec.ult,
    decide_eq_false_iff_not, Nat.not_lt] at h
  simpa using h

theorem cz3_false (h : cz3.eval env = false) :
    (BinOp.apply .sub .W64 (thr.eval env) (BitVec.ofNat 64 1)).toNat < 3 := by
  simp only [cz3, SBool.eval, CmpOp.apply, Sym.eval, low_W64, Bool.not_eq_false', BitVec.ult,
    decide_eq_true_eq] at h
  simpa using h

theorem cT0_false (h : cT0.eval env = false) : thr.eval env ≠ 0 := by
  simpa [cT0, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using h

theorem cP0_false (h : cP0.eval env = false) : env.vars 1158 ≠ 0 := by
  simpa [cP0, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using h

theorem cT_false (h : cT.eval env = false) : sT.eval env ≠ 0 := by
  simpa [cT, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using h

theorem cS_true (h : cS.eval env = true) : (sT.eval env <<< 7) = 0 := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simpa [cS, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, h7] using h

/-- **The slots' overflow branch not taken** for fewer than `2^32` slots. -/
theorem ovfP_small {x : Sym} (h : (x.eval env).toNat < 2 ^ 32) : (ovfP x).eval env = false := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have hs : (x.eval env <<< 7).toNat = (x.eval env).toNat * 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have c1 : (x.eval env <<< 7).ult (BitVec.ofNat 64 9223372036854775680) = true := by
    simp only [BitVec.ult, hs, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  have c2 : (x.eval env).ult (BitVec.ofNat 64 144115188075855871) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  simp only [ovfP, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h7, c1, c2]
  simp only [low, ext, Width.bits, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), CD.setWidth_replaceLow,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  decide

end

/-! ### The tags' loops -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At tree `t`'s cut `i`: `Base` and `PR` with part b's facts and the tags' there. -/
abbrev PZb (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (t i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XZ t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d

/-- At tree `t`'s cut at directive `i` with `PZb`. -/
abbrev AtZ (t k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
    (PZb rt σ0 m0 T pool wp cell dtpoff sc a t i) g st

theorem envAt_vars {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} : (c.envAt k g d).vars = g := rfl

/-- **An edge of the tags' loops** (`zEdge`): `RL.z_edge` with the windows in the slots' block
(`win_zj`), part b's facts carried (`xb_congr`: the loops change only their ghosts), 6760's alias at
its window, the tags' facts at the target given (`hz`, the slots' bytes below `2^63`). -/
theorem zB_edge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {t : Nat} (ht : t < 3) {i j : Nat} (hi : i = 6744 ∨ i = 6760) (hj : j = 6765 ∨ j = 6744 ∨ j = 6760)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t i) g st)
    {Sy : SState} (hm : Match ((cutAt t i).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (cutAt t j).i)) (he : zEdge bWs zKeep zHs (cutAt t i) (cutAt t j) Sy = true)
    (hz : 128 * (g 1193).toNat < 2 ^ 63 → ZI i g →
      ZI j (gOf (zσ bWs (cutAt t i) (cutAt t j) Sy) ((cutAt t i).envAt k g st.data))) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t j)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t j) (gOf (zσ bWs (cutAt t i) (cutAt t j) Sy) ((cutAt t i).envAt k g st.data)) st' := by
  have hw := wc_z t ht
  have hb := bs_z t ht
  have wA : WinCut (cutAt t i) := by rcases hi with rfl | rfl; exacts [isWin_winCut hw.2.1, isWin_winCut hw.2.2.1]
  have wB : WinCut (cutAt t j) := by
    rcases hj with rfl | rfl | rfl; exacts [isWin_winCut hw.2.2.2.1, isWin_winCut hw.2.1, isWin_winCut hw.2.2.1]
  have heq : ∀ {i'}, i' = 6765 ∨ i' = 6744 ∨ i' = 6760 → bsS t i' = bsS t 6744 ∧ bdS t i' = bdS t 6744 ∧ fS t i' = fS t 6744 :=
    fun h => by rcases h with rfl | rfl | rfl; exacts [hb.2.1, ⟨rfl, rfl, rfl⟩, hb.1]
  have hiA : i = 6765 ∨ i = 6744 ∨ i = 6760 := hi.elim (.inr ∘ .inl) (.inr ∘ .inr)
  have hkv : ∀ u ∈ xbV t i, zKeep u = true := fun u hu => xbV_keep t ht u (by
    unfold xbV at hu ⊢; rw [(heq hiA).1, (heq hiA).2.1, (heq hiA).2.2] at hu; exact hu)
  have hkg : ∀ u ∈ xbV t i, gOf (zσ bWs (cutAt t i) (cutAt t j) Sy) ((cutAt t i).envAt k g st.data) u = g u :=
    fun u hu => gOf_keep ((zEdge_parts he).2.2.2.1 u (hkv u hu))
  have hxb : ∀ {σr : RtState} {d d' : MachineData}, CellsKept T sc d.dmem d'.dmem →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) i σr g d →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) j σr (gOf (zσ bWs (cutAt t i) (cutAt t j) Sy) ((cutAt t i).envAt k g st.data)) d' :=
    fun hc h => xb_congr ((heq hj).1.trans (heq hiA).1.symm) ((heq hj).2.1.trans (heq hiA).2.1.symm)
      ((heq hj).2.2.trans (heq hiA).2.2.symm) hkg hc h
  have hzz : ZZ ∈ bsS t i := by rw [(heq hiA).1]; exact hb.2.2
  obtain ⟨σ1, hrt1, -, -, hx1⟩ := hA.p.2.rt
  have hzB1 := hz (zz_bound hzz hx1.1 hrt1.2.1.1.2.2) hx1.2
  refine z_edge hpre hS wA.std wA.rs' wA.born (fun r hr => zHs_26 _ r hr) wB.std wB.rs' wB.rs wB.al wB.bounds
    hA hm hpc he (fun σr hrt hx => win_zj ht hiA hx.1 (fun b hb => (hrt.2.1.1.2.2 b hb).2.1) hx.2)
    (fun σr hrt hx => win_zj ht hj (hxb (fun _ _ _ _ => rfl) hx.1) (fun b hb => (hrt.2.1.1.2.2 b hb).2.1)
      (hz (zz_bound hzz hx.1 hrt.2.1.1.2.2) hx.2)) ?_
    (fun σr hrt hx hc => ⟨hxb (CellsKept.of_pool hc) hx.1, hz (zz_bound hzz hx.1 hrt.2.1.1.2.2) hx.2⟩)
  /- `B`'s aliases past the `ProverState`'s -/
  rcases hj with rfl | rfl | rfl
  · intro q hq; rw [(al_z t ht).2.1] at hq; cases hq
  · intro q hq; rw [(al_z t ht).1] at hq; cases hq
  · intro q hq
    rw [(al_z t ht).2.2, List.mem_singleton] at hq
    subst hq
    obtain ⟨-, -, -, -, -, -, h6⟩ := zi_6760.mp hzB1
    dsimp only
    rw [base26 (rs_z t ht).2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h6]
    simp only [Sym.eval, envAt_vars, BinOp.apply, low_W64, ext_W64]

/-- **A walk of the tags' loops** (`zOk`) from tree `t`'s cut `i`: each leaf at a cut `j` of `js` by
`zB_edge`, the tags' facts there and what follows given by `hnext` from the leaf's edge and branch. -/
theorem z_walkB (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {i : Nat} (hi : i = 6744 ∨ i = 6760) {js : List Nat}
    (hjs : ∀ j ∈ js, j = 6765 ∨ j = 6744 ∨ j = 6760) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t i) g st)
    {lv : List Leaf} (hw : run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S = some lv)
    (hok : zOk bWs zKeep zHs (cutAt t i) (js.map (cutAt t)) (some lv) = true) {R : MachineState → Prop}
    (hnext : ∀ lf ∈ lv, ∀ j ∈ js, lf.stop = .at (cutAt t j).i →
      zEdge bWs zKeep zHs (cutAt t i) (cutAt t j) lf.S = true → CondsOk ((cutAt t i).envAt k g st.data) lf.conds →
      (128 * (g 1193).toNat < 2 ^ 63 → ZI i g →
        ZI j (gOf (zσ bWs (cutAt t i) (cutAt t j) lf.S) ((cutAt t i).envAt k g st.data))) ∧
      ∀ st', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t j)
        (PZb rt σ0 m0 T pool wp cell dtpoff sc a t j)
        (gOf (zσ bWs (cutAt t i) (cutAt t j) lf.S) ((cutAt t i).envAt k g st.data)) st' →
        Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hc, hpc⟩ => ?_)
  · obtain ⟨B, -, hst, -⟩ := zOk_leaf hok hlf
    rw [hst]; trivial
  · obtain ⟨B, hB, hst, he⟩ := zOk_leaf hok hlf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
    rw [hst] at hpc
    obtain ⟨hz, hR⟩ := hnext lf hlf j hj hst he hc
    exact hR st' (zB_edge hpre hS ht hi (hjs j hj) hA hm hpc he hz)

omit [Host] in
theorem zo_z : ∀ t < 3,
    zOk bWs zKeep zHs (cutAt t 6744) ([6765, 6744, 6760].map (cutAt t))
      (run code jumpTargets (stops t) (cutAt t 6744).i (cutAt t 6744).S) = true ∧
    zLk bWs (cutAt t 6744) (z4Sp t) (run code jumpTargets (stops t) (cutAt t 6744).i (cutAt t 6744).S) = true ∧
    zOk bWs zKeep zHs (cutAt t 6760) ([6765, 6760].map (cutAt t))
      (run code jumpTargets (stops t) (cutAt t 6760).i (cutAt t 6760).S) = true ∧
    zLk bWs (cutAt t 6760) (z1Sp t) (run code jumpTargets (stops t) (cutAt t 6760).i (cutAt t 6760).S) = true
  | 0, _ => ⟨zo6744_0, zl6744_0, zo6760_0, zl6760_0⟩
  | 1, _ => ⟨zo6744_1, zl6744_1, zo6760_1, zl6760_1⟩
  | 2, _ => ⟨zo6744_2, zl6744_2, zo6760_2, zl6760_2⟩
  | _ + 3, h => absurd h (by omega)

/- A ghost a leaf of the tags' walks sets, its value in the arithmetic's terms. -/
set_option hygiene false in
local macro "zev " l:term : tactic =>
  `(tactic| (rw [gOf_some $l]; simp only [Sym.eval, envAt_vars]))

/-- The slots' block's ghosts (1158, 1193) along the tags' walks (`zKeep`). -/
theorem zg_keep {A B : Cut2} {Sy : SState} (he : zEdge bWs zKeep zHs A B Sy = true) {g : Nat → BitVec 64}
    {d : MachineData} :
    gOf (zσ bWs A B Sy) (A.envAt k g d) 1158 = g 1158 ∧ gOf (zσ bWs A B Sy) (A.envAt k g d) 1193 = g 1193 :=
  ⟨gOf_keep ((zEdge_parts he).2.2.2.1 1158 (by decide)), gOf_keep ((zEdge_parts he).2.2.2.1 1193 (by decide))⟩

omit [Host] in
/-- Into `z1` the window's ghost (1165) is the slot's (1166) plus the offset (1167) (`zσ`). -/
theorem zσ_1165 [Kraken.Labels] {A : Cut2} {t : Nat} (ht : t < 3) {Sy : SState} (env : Env) :
    gOf (zσ bWs A (cutAt t 6760) Sy) env 1165 =
      gOf (zσ bWs A (cutAt t 6760) Sy) env 1166 + gOf (zσ bWs A (cutAt t 6760) Sy) env 1167 :=
  zσ_win (by rw [cutAt_z ht (by decide)]; rfl) (by decide) (by decide) env

/-- **`z4` to 6765, `z1`, or `z4` with fewer slots to do** (1163 less 1162). -/
theorem z4_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t 6744)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t 6744) g st) :
    Eventually (step1 Host.exe) (fun st' => AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765 st' ∨
      AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6760 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t 6744)
        (PZb rt σ0 m0 T pool wp cell dtpoff sc a t 6744) g' st' ∧
        (g' 1163).toNat - (g' 1162).toNat < (g 1163).toNat - (g 1162).toNat) st := by
  obtain ⟨hok, hlk, -, -⟩ := zo_z t ht
  cases hw : run code jumpTargets (stops t) (cutAt t 6744).i (cutAt t 6744).S with
  | none => rw [hw] at hok; cases hok
  | some lv =>
    rw [hw] at hok hlk
    have hz4 : Z4b g := by obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt; exact zi_6744.mp hx1.2
    have eb : ((cutAt t 6744).envAt k g st.data).base 26 = g 1165 := base26 (rs_z t ht).1
    refine z_walkB hp hpre hS ht (.inl rfl) (js := [6765, 6744, 6760]) (by decide) hA hw hok
      fun lf hlf j hj hst he hc => ?_
    obtain ⟨e58, e93⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨fun _ _ => zi_6765, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l62, l65, l63, l64, -⟩ := hls
      have k1 := cz4_true (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      have h := z4_z4b hz4 k1 (by zev l62) (gOf_keep l63) (gOf_keep l64)
        (by
          rw [gOf_some l65]
          simp only [Sym.eval, eb, BinOp.apply, low_W64, ext_W64]
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
            show BitVec.ofInt 64 896 + -BitVec.ofNat 64 384 = BitVec.ofNat 64 512 from rfl])
        e93 e58
      exact ⟨fun _ _ => zi_6744.mpr h.1, fun st' hB => .done _ (.inr (.inr ⟨_, hB, h.2⟩))⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨c1, c2, -⟩ := hcs
      obtain ⟨l64, l67, l66, -⟩ := hls
      have k1 := c64_false (mem_of_allOf hc c1)
      have k2 := cz4_false (mem_of_allOf hc c2)
      simp only [envAt_vars] at k1 k2
      exact ⟨fun hb _ => zi_6760.mpr (z4_z1b hz4 k2 k1 hb (by zev l66) (by zev l67) (by zev l64)
        (zσ_1165 ht _) e93 e58), fun st' h => .done _ (.inr (.inl ⟨_, h⟩))⟩

/-- **`z1` to 6765, or `z1` with fewer bytes to do** (1164 less 1167). -/
theorem z1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t 6760)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t 6760) g st) :
    Eventually (step1 Host.exe) (fun st' => AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765 st' ∨
      ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t 6760)
        (PZb rt σ0 m0 T pool wp cell dtpoff sc a t 6760) g' st' ∧
        (g' 1164).toNat - (g' 1167).toNat < (g 1164).toNat - (g 1167).toNat) st := by
  obtain ⟨-, -, hok, hlk⟩ := zo_z t ht
  cases hw : run code jumpTargets (stops t) (cutAt t 6760).i (cutAt t 6760).S with
  | none => rw [hw] at hok; cases hok
  | some lv =>
    rw [hw] at hok hlk
    have hz1 : Z1b g := by obtain ⟨σ1, -, -, -, hx1⟩ := hA.p.2.rt; exact zi_6760.mp hx1.2
    refine z_walkB hp hpre hS ht (.inr rfl) (js := [6765, 6760]) (by decide) hA hw hok
      fun lf hlf j hj hst he hc => ?_
    obtain ⟨e58, e93⟩ := zg_keep (k := k) (g := g) (d := st.data) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨fun _ _ => zi_6765, fun st' h => .done _ (.inl ⟨_, h⟩)⟩
    · obtain ⟨hcs, hls⟩ := zLk_leaf hlk hlf (List.mem_cons_self ..) hst
      simp only [List.forall_mem_cons] at hcs hls
      obtain ⟨l67, l64, l66, -⟩ := hls
      have k1 := cz1_true (mem_of_allOf hc hcs.1)
      simp only [envAt_vars] at k1
      have h := z1_z1b hz1 k1 (by rw [gOf_some l67]; simp only [Sym.eval, envAt_vars]; exact sub128_eq _)
        (gOf_keep l66) (gOf_keep l64) (zσ_1165 ht _) e93 e58
      exact ⟨fun _ _ => zi_6760.mpr h.1, fun st' hB => .done _ (.inr ⟨_, hB, h.2⟩)⟩

/-- **The `z1` loop to 6765**: by the bytes left (1164 less 1167). -/
theorem z1_out (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6760 st) :
    Eventually (step1 Host.exe) (AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765) st := by
  obtain ⟨g, hA⟩ := hA
  induction hn : (g 1164).toNat - (g 1167).toNat using Nat.strong_induction_on generalizing g st with
  | _ n ih =>
    refine (z1_next hp hpre hS ht hA).bind fun st' h => ?_
    rcases h with h | ⟨g', hB, hlt⟩
    · exact .done _ h
    · exact ih _ (hn ▸ hlt) _ hB rfl

/-- **The `z4` loop to 6765 or `z1`**: by the slots left (1163 less 1162). -/
theorem z4_out (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6744 st) :
    Eventually (step1 Host.exe) (fun st' => AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765 st' ∨
      AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6760 st') st := by
  obtain ⟨g, hA⟩ := hA
  induction hn : (g 1163).toNat - (g 1162).toNat using Nat.strong_induction_on generalizing g st with
  | _ n ih =>
    refine (z4_next hp hpre hS ht hA).bind fun st' h => ?_
    rcases h with h | h | ⟨g', hB, hlt⟩
    · exact .done _ (.inl h)
    · exact .done _ (.inr h)
    · exact ih _ (hn ▸ hlt) _ hB rfl

/-! ### From `posix_memalign` (6658) into the loops -/

omit [Host] in
theorem pa_ok : ∀ t < 3,
    walkOk t (cutAt t 6658) (tgts t) (run code jumpTargets (stops t) (cutAt t 6658).i (cutAt t 6658).S) = true ∧
    winOk (cutAt t 6658) (tgts t) [6765, 6744, 6760]
      (run code jumpTargets (stops t) (cutAt t 6658).i (cutAt t 6658).S) = true ∧
    lkOk t (cutAt t 6658) (tgts t) paSp (run code jumpTargets (stops t) (cutAt t 6658).i (cutAt t 6658).S) = true
  | 0, _ => ⟨e6658_0, wo6658_0, lk6658_0⟩
  | 1, _ => ⟨e6658_1, wo6658_1, lk6658_1⟩
  | 2, _ => ⟨e6658_2, wo6658_2, lk6658_2⟩
  | _ + 3, h => absurd h (by omega)

omit [Host] in
/-- The tags' facts on 6658's edge into the loops, from the leaf's ghosts and branch (`paSp`) and
the slots' bytes not wrapping around (`hw`). -/
theorem pa_zi [Kraken.Labels] {n : Nat} {l : Leaf} {env : Env} {g' : Nat → BitVec 64}
    (hn : n = 6744 ∨ n = 6760) {σ : List (Nat × Sym)}
    (hlk : ∀ cs ls, (n, cs, ls) ∈ paSp → (∀ c ∈ cs, c ∈ l.conds) ∧ ∀ q ∈ ls, σ.lookup q.1 = q.2)
    (hc : CondsOk env l.conds) (hg : ∀ u, g' u = gOf σ env u)
    (hw : g' 1193 ≠ 0 → (g' 1158).toNat + 128 * (g' 1193).toNat ≤ 2 ^ 64) : ZI n g' := by
  have e : ∀ {u s}, σ.lookup u = some s → g' u = s.eval env := fun h => by rw [hg]; unfold gOf Cfg.sv; rw [h]; rfl
  have ek : ∀ {u}, σ.lookup u = none → g' u = env.vars u := fun h => by rw [hg]; unfold gOf Cfg.sv; rw [h]; rfl
  rcases hn with rfl | rfl
  · obtain ⟨hcs, hls⟩ := hlk _ _ (List.mem_cons_self ..)
    simp only [List.forall_mem_cons] at hcs hls
    obtain ⟨c1, c2, c3, -⟩ := hcs
    obtain ⟨l65, l93, l64, l63, l62, l58, -⟩ := hls
    have k1 := cz3_true (mem_of_allOf hc c1)
    have k2 := cT0_false (mem_of_allOf hc c2)
    have k3 := cP0_false (mem_of_allOf hc c3)
    have e93 : g' 1193 = thr.eval env := e l93
    have e58 : g' 1158 = env.vars 1158 := ek l58
    have hp0 := pos_of_ne0 k3
    have hw' := hw (by rw [e93]; exact k2)
    rw [e93, e58] at hw'
    exact zi_6744.mpr (pa_z4 (g := env.vars) k1 k2 (by omega) e93 (by rw [e l63]; rfl) (by rw [e l64]; rfl)
      (by rw [e l62]; rfl) (by rw [e l65]; rfl) e58)
  · obtain ⟨hcs, hls⟩ := hlk _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [List.forall_mem_cons] at hcs hls
    obtain ⟨c1, c2, -, -⟩ := hcs
    obtain ⟨l65, l93, l64, l67, l66, l58, -⟩ := hls
    have k1 := cz3_false (mem_of_allOf hc c1)
    have k2 := cT0_false (mem_of_allOf hc c2)
    exact zi_6760.mpr (pa_z1 (g := env.vars) k1 k2 (e l93) (by rw [e l64]; rfl) (by rw [e l67]; rfl) (e l66)
      (by rw [e l65]; rfl) (ek l58))

/-- **6658 to 6765, the tags' loops, or a stop**: no slot, four or more (`z4`), one to three (`z1`);
the stop `posix_memalign`'s failure (9309: its status or its block `0`). -/
theorem pa_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6658) st) :
    Eventually (step1 Host.exe) (fun s => AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765 s ∨
      AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6744 s ∨ AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6760 s ∨
      AtStop s) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hw, hwin, hlk⟩ := pa_ok t ht
  cases hr : run code jumpTargets (stops t) (cutAt t 6658).i (cutAt t 6658).S with
  | none => rw [hr] at hw; cases hw
  | some lv =>
  rw [hr] at hw hwin hlk
  have wA := winOk_src hwin
  refine b_walk hp hpre hS wA.std hA hr hw (fun _ h => .inr (.inr (.inr h)))
    (fun l hl n B hs hB st' hm hc hpc => ?_) (fun l hl lb n B hs _ _ _ _ _ => (winOk_call hwin hl hs).elim)
  obtain ⟨hn, hBw, -, -⟩ := winOk_leaf hwin hl hs hB
  have hn' : n = 6765 ∨ n = 6744 ∨ n = 6760 := by simpa using hn
  have hnz : n ∈ [6658, 6744, 6760, 6765] := by rcases hn' with rfl | rfl | rfl <;> decide
  obtain rfl : B = cutAt t n := Option.some.inj (hB.symm.trans (tgts_z t ht n hnz))
  have hBi : (cutAt t n).i = n := cutAt_z ht hnz
  have htB : tB t (cutAt t n).i = t := by rw [hBi]; exact tB_ne (by rcases hn' with rfl | rfl | rfl <;> decide)
  have hlkn : ∀ cs ls, (n, cs, ls) ∈ paSp → (∀ c ∈ cs, c ∈ l.conds) ∧
      ∀ q ∈ ls, (σOf [] (cutAt t 6658) (cutAt t n) l.S).lookup q.1 = q.2 := fun cs ls hm =>
    let h := lkOk_leaf hlk hl (leafσ_at hs hB) (by rw [hBi]; exact hm)
    ⟨h.1, fun q hq => (h.2 q hq).1⟩
  /- the tags' facts at the target, its block not wrapping around -/
  have hzi : ∀ σr (d : MachineData), (∀ b ∈ σr.live, NoWrap b.1 b.2) →
      XB t T sc (Blk σ0 m0 T pool wp cell sc a) n σr
        (gOf (σOf [] (cutAt t 6658) (cutAt t n) l.S) ((cutAt t 6658).envAt k g st.data)) d →
      ZI n (gOf (σOf [] (cutAt t 6658) (cutAt t n) l.S) ((cutAt t 6658).envAt k g st.data)) := by
    intro σr d hnw hx
    rcases hn' with rfl | hn2
    · exact zi_6765
    · have hzz : ZZ ∈ bsS t n := by
        rcases hn2 with rfl | rfl
        · exact (bs_z t ht).2.2
        · rw [(bs_z t ht).1.1]; exact (bs_z t ht).2.2
      exact pa_zi hn2 hlkn hc (fun _ => rfl) fun h0 => hnw _ (hx.1.live _ (zz_mem hzz h0)).1
  have h := b_win hpre hS wA.std wA.rs' wA.born wA.dirty hBw.std hBw.rs' hBw.rs hBw.al hBw.bounds hA hw hwin hl
    hs hB hm hc hpc (fun _ _ _ _ => winIn_none (rs_z t ht).2.2.2) fun σr d hnw hx _ => by
      rw [htB, hBi] at hx
      exact win_zj ht hn' hx hnw (hzi σr d hnw hx)
  rw [htB, hBi] at h
  obtain ⟨σ', hrt', -, -, hx'⟩ := h.p.2.rt
  have hz := hzi σ' st'.data (fun b hb => (hrt'.2.1.1.2.2 b hb).2.1) hx'
  have h' : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t n)
      (PZb rt σ0 m0 T pool wp cell dtpoff sc a t n)
      (gOf (σOf [] (cutAt t 6658) (cutAt t n) l.S) ((cutAt t 6658).envAt k g st.data)) st' :=
    h.mapP fun h => ⟨h.1, h.2.imp fun _ hx => ⟨hx, hz⟩⟩
  rcases hn' with rfl | rfl | rfl
  · exact .done _ (.inl ⟨_, h'⟩)
  · exact .done _ (.inr (.inl ⟨_, h'⟩))
  · exact .done _ (.inr (.inr (.inl ⟨_, h'⟩)))

/-! ### From `TOPOLOGY` ready (6632) -/

omit [Host] in
theorem ti_ok : ∀ t < 3,
    walkOk t (cutAt t 6632) (tgts t) (run code jumpTargets (stops t) (cutAt t 6632).i (cutAt t 6632).S) = true ∧
    tiOk t (cutAt t 6632) (run code jumpTargets (stops t) (cutAt t 6632).i (cutAt t 6632).S) = true
  | 0, _ => ⟨e6632_0, ti6632_0⟩
  | 1, _ => ⟨e6632_1, ti6632_1⟩
  | 2, _ => ⟨e6632_2, ti6632_2⟩
  | _ + 3, h => absurd h (by omega)

/-- **6632 to 6765 or 6658**: no slot to 6765 (the stack written, part b's facts carried), else
`posix_memalign(1472(%rsp), 128, thr << 7)` (`b_posix`). The overflow branch (8829) is not taken: the
threads are the workers' count (`RL.E.sN_T`), below `2^32` (`hT`, `ovfP_small`); with no thread and
no byte (`cT`, `cS`) the loops are not reached. -/
theorem ti_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) (hT : T < 2 ^ 32)
    {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6632) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6765) s ∨
      BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6658) s) st := by
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hw, hti⟩ := ti_ok t ht
  cases hr : run code jumpTargets (stops t) (cutAt t 6632).i (cutAt t 6632).S with
  | none => rw [hr] at hw; cases hw
  | some lv =>
  rw [hr] at hw hti
  obtain ⟨hAp, hAb, hlf⟩ := tiOk_parts hti
  have hsT : (sT.eval ((cutAt t 6632).envAt k g st.data)).toNat < 2 ^ 32 := by
    have h := RL.E.sN_T hAp.std hA
    rw [show sT = RL.E.sN from rfl, h]
    exact hT
  refine At2.walk hp hA hr (allOf_of_forall fun l hl => ?_) (allOf_of_forall fun l hl st' ⟨hm, hc, hpc⟩ => ?_)
  · rcases walkOk_stops hw hl with ⟨n, hs⟩ | ⟨lb, n, -, hs, -⟩
    · rw [hs]; trivial
    · rw [hs, walkOk_ret hw hl hs]; rfl
  · have h := hlf l hl
    unfold tiLeaf at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hst, h⟩ := h
    have hlim : ∀ q ∈ limOf l.S, StackLim q = true := fun q hq => List.all_eq_true.mp hst q hq
    cases hs : l.stop with
    | «at» n =>
      rw [hs] at h
      dsimp only at h
      cases hB : (tgts t).find? (·.i == n) with
      | none =>
        rw [hB] at h
        simp only [Bool.and_eq_true, List.contains_iff_mem] at h
        have h1 : (ovfP sT).eval ((cutAt t 6632).envAt k g st.data) = true := mem_of_allOf hc h.2
        rw [ovfP_small hsT] at h1
        cases h1
      | some B =>
        rw [hB] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
        rcases h with ⟨⟨⟨rfl, hBp⟩, h26⟩, hprg⟩ | ⟨⟨-, hcT⟩, hcS⟩
        · have hBp := isPlain_plain hBp
          obtain rfl : B = cutAt t 6765 := Option.some.inj (hB.symm.trans (tgts_z t ht 6765 (by decide)))
          have htB : tB t (cutAt t 6765).i = t := by rw [cutAt_z ht (by decide)]; rfl
          have h := b_stack hpre hS hAp.std hBp.std hA hw hl hs hB hm
            (by rw [hs] at hpc; rw [cutAt_z ht (by decide)]; exact hpc) hlim
            (fun j hj => prgFree_lookup hprg hj)
            (fun q hq hh => by
              rw [hAp.dirty] at hq
              simp only [List.tail_cons, List.mem_singleton] at hq
              subst hq
              exact absurd hh (by decide))
            (fresh2_none (by rw [hBp.length]; exact of_decide_eq_true h26)) (hBp.alias _ _)
            (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil)
            (X' := XB (tB t (cutAt t 6765).i) T sc (Blk σ0 m0 T pool wp cell sc a) (cutAt t 6765).i)
            fun σr _ hx hpf => xb_edge hw hl hs hB hc (CellsKept.of_pool hpf) hx
          rw [htB] at h
          exact .done _ (.inl ⟨_, h⟩)
        · exfalso
          have k1 := pos_of_ne0 (cT_false (mem_of_allOf hc hcT))
          have k2 := cS_true (mem_of_allOf hc hcS)
          have e : (sT.eval ((cutAt t 6632).envAt k g st.data) <<< 7).toNat =
              (sT.eval ((cutAt t 6632).envAt k g st.data)).toNat * 2 ^ 7 := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
          have e0 : (sT.eval ((cutAt t 6632).envAt k g st.data) <<< 7).toNat = 0 := by rw [k2]; rfl
          omega
    | call lb n =>
      rw [hs] at h
      dsimp only at h
      cases hB : (tgts t).find? (·.i == n) with
      | none => rw [hB] at h; cases h
      | some B =>
        rw [hB] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hlb, rfl⟩, hok⟩, h26⟩, hprg⟩, hex⟩ := h
        obtain rfl : B = cutAt t 6658 := Option.some.inj (hB.symm.trans (tgts_z t ht 6658 (by decide)))
        have htB : tB t (cutAt t 6658).i = t := by rw [cutAt_z ht (by decide)]; rfl
        refine (b_posix hpre hS hSr hpm ht hAp hAb (isPlain_plain (wc_z t ht).2.2.2.2) hA hw hl hs hB hlb hok hm hc
          (by rw [hs] at hpc; exact hpc) h26 (fun j hj => prgFree_lookup hprg hj)
          (fun j hj => by rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]; exact prgFree_not hex hj)
          hlim).mono fun s h => ?_
        rw [htB] at h
        exact .inr ⟨_, h⟩
    | _ => rw [hs] at h; cases h

/-- **The slots and their tags** of tree `t`: from `TOPOLOGY` ready (6632) to the tags cleared (6765)
with part b's facts, or `posix_memalign`'s failure (a stop). -/
theorem b_tags (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) (hT : T < 2 ^ 32)
    {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6632) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6765) s ∨
      AtStop s) st := by
  have drop : ∀ {s}, AtZ t k rt S σ0 T pool wp cell dtpoff sc a m0 6765 s →
      BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6765) s := fun ⟨g, h⟩ =>
    ⟨g, by rw [cutAt_z ht (by decide)]; exact h.mapP fun h => ⟨h.1, h.2.imp fun _ hx => hx.1⟩⟩
  refine (ti_next hp hpre hS hSr hpm hT ht hA).bind fun s h => ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  · refine (pa_next hp hpre hS ht h).bind fun s h => ?_
    rcases h with h | h | h | h
    · exact .done _ (.inl (drop h))
    · exact (z4_out hp hpre hS ht h).bind fun s h =>
        h.elim (fun h => .done _ (.inl (drop h))) fun h => (z1_out hp hpre hS ht h).mono fun _ h => .inl (drop h)
    · exact (z1_out hp hpre hS ht h).mono fun _ h => .inl (drop h)
    · exact .done _ (.inr h)

end

end

end ProverAsm.Bus.X64.Products.RL.B
