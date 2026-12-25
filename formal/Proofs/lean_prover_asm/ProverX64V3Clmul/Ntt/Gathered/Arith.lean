module

public import ProverX64V3Clmul.Ntt.Gathered.Kit
public import ProverAsm.Commit.X64.Absorb.ALoop
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.LinSound

/-!
# `GatheredPass::run`'s task closure: the operations on numbers, a division, the sizes

- The executor's operations on numbers given as words (`w64 n`): `add_n`, `mul_n`, `sub_n`, `shl_n`, `shr_n`; the tests
  of the walks' branches: `eq0_n` (a zero test), `ltU` (`b ≤ a`, of two words), `ja_n` (a remaining count below a
  chunk), `jbe_n`, `both32` (both operands of a division below `2^32`), `lines32` (the same of line counts).
- `div_then`: **a walk goes on past a `div`**: from a walk's leaf at a division of `a` by `b` (`32` or `64` bits, one
  theorem for both), the quotient and the remainder two ghosts, to the leaves of the walk from the next directive.
  `div_thenM`: the divisor in memory.
- The sizes: `Ok.B_eq`, `Ok.B_le`, `Ok.grp_le`, `Ok.n_lt`, ...: every count the code computes is below `2^64`.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Commit.X64.Absorb (eq_apply and_self_apply shr_or_eq_zero trunc32_apply low32_ne ofNat_ne div64_apply
  chunkTest_apply shr_apply_toNat)

set_option Elab.async false

public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-! ## Operations -/

theorem toNat_n {n : Nat} (h : n < 2 ^ 64) : (w64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem add_w (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by simp [BinOp.apply]
theorem sub_w (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by simp [BinOp.apply]
theorem mul_w (a b : BitVec 64) : BinOp.apply .mul .W64 a b = a * b := by simp [BinOp.apply]

theorem add_n (a b : Nat) : BinOp.apply .add .W64 (w64 a) (w64 b) = w64 (a + b) := by
  rw [add_w, BitVec.ofNat_add]

theorem mul_n (a b : Nat) : BinOp.apply .mul .W64 (w64 a) (w64 b) = w64 (a * b) := by
  rw [mul_w, BitVec.ofNat_mul]

theorem sub_n {a b : Nat} (h : b ≤ a) : BinOp.apply .sub .W64 (w64 a) (w64 b) = w64 (a - b) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  rw [sub_w, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem sub_0 (a : BitVec 64) : BinOp.apply .sub .W64 a (w64 0) = a := by
  rw [sub_w]; exact BitVec.sub_zero a

/-- `x - 1` as `x + (2^64 - 1)`, the assembly's `lea -1(x)`. -/
theorem pred_n {a : Nat} (h : 0 < a) : BinOp.apply .add .W64 (w64 a) (w64 18446744073709551615) = w64 (a - 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  rw [add_w, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

theorem shl3_n (a : Nat) : BinOp.apply .shl .W64 (w64 a) (w64 3) = w64 (8 * a) := by
  rw [NativeRustcX64.Sym.Lin.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
  rfl

theorem shl6_n (a : Nat) : BinOp.apply .shl .W64 (w64 a) (w64 6) = w64 (64 * a) := by
  rw [NativeRustcX64.Sym.Lin.shl_apply _ (by decide), BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.mul_comm]
  rfl

theorem shr3_n {a : Nat} (h : a < 2 ^ 64) : BinOp.apply .shr .W64 (w64 a) (w64 3) = w64 (a / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [shr_apply_toNat _ (by decide), toNat_n h, toNat_n (by omega), Nat.shiftRight_eq_div_pow]

/-! ## Tests -/

theorem eq_n {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (w64 a) (w64 b) = decide (a = b) := by
  rw [eq_apply, toNat_n ha, toNat_n hb]

/-- `test x, x`: a number is zero. -/
theorem test0_n {a : Nat} (ha : a < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (w64 a) (w64 a)) (w64 0) = decide (a = 0) := by
  rw [and_self_apply, eq_n ha (by decide)]

theorem ult_n {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (w64 a) (w64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, toNat_n ha, toNat_n hb]

/-- `cmp`, then `ja`: what is left is less than a chunk. -/
theorem ja_n {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((!CmpOp.apply .ult .W64 (w64 b) (w64 a)) && !CmpOp.apply .eq .W64 (w64 b) (w64 a)) = decide (a < b) := by
  rw [chunkTest_apply, toNat_n ha, toNat_n hb]

/-- `cmp`, then `jbe`: a chunk is left. -/
theorem jbe_n {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (w64 b) (w64 a) || CmpOp.apply .eq .W64 (w64 b) (w64 a)) = decide (b ≤ a) := by
  rw [ult_n hb ha, eq_n hb ha, ← Bool.decide_or]
  exact decide_eq_decide.mpr (by omega)

/-- **Line counts below `2^32`**: the test of the bits `32` to `60` of two numbers below `2^61`. -/
theorem lines32 {a b : Nat} (ha : a < 2 ^ 61) (hb : b < 2 ^ 61)
    (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .or .W64 (w64 a) (w64 b)) (w64 2305843004918726656))
      (w64 0) = true) : a < 2 ^ 32 ∧ b < 2 ^ 32 := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq] at h
  have key : ∀ c, c < 2 ^ 61 → (∀ i, (w64 c).getLsbD i = true → (w64 2305843004918726656).getLsbD i = false) →
      c < 2 ^ 32 := by
    intro c hc hb
    by_contra hn
    obtain ⟨i, hi, hci⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_lt hn)
    have h61 : i < 61 := by
      by_contra h'
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h')))]
        at hci
      cases hci
    have h1 : (w64 c).getLsbD i = true := by
      rw [BitVec.getLsbD_ofNat, hci]; simp; omega
    have h2 : ∀ i < 61, 32 ≤ i → (w64 2305843004918726656).getLsbD i = true := by decide +kernel
    have := hb i h1
    rw [h2 i h61 hi] at this
    cases this
  have bit : ∀ i, ((w64 a).getLsbD i = true ∨ (w64 b).getLsbD i = true) →
    (w64 2305843004918726656).getLsbD i = false := by
    intro i hi
    have := congrArg (fun v : BitVec 64 ↦ v.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at this
    rw [show (w64 0).getLsbD i = false by simp] at this
    rcases hi with hi | hi <;> simpa [hi] using this
  exact ⟨key a ha fun i hi ↦ bit i (.inl hi), key b hb fun i hi ↦ bit i (.inr hi)⟩

/-! ## A division -/

section
variable [Host] {code : List Directive} {k : Nat} {env : Env} {S : SState} {i : Nat} {st : MachineState}

/-- **A walk goes on past `div r`**: `a` by `b`, `64` bits, or `32` with both below `2^32`. -/
theorem div_then (hp : Placed code k) (hwf : env.WFRo) (hm : Match env S st.data)
    (hpc : Stop.Ok env k st (.stuck i)) {w : Width} {r : Reg64} {a b j1 j2 : Nat}
    (hw : w = .W64 ∨ w = .W32 ∧ a < 2 ^ 32 ∧ b < 2 ^ 32) (hd : code[i]? = some (divDir w r)) {ra rb : Sym}
    (hrax : S.reg .rax = some ra) (hrdx : S.reg .rdx = some (.lit 0)) (hr : S.reg r = some rb)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb0 : 0 < b) (era : ra.eval env = w64 a) (erb : rb.eval env = w64 b)
    (hq : env.vars j1 = w64 (a / b)) (hrm : env.vars j2 = w64 (a % b)) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hwk : run code jt cuts (i + 1) (afterDiv j1 j2 S) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  change pc = Host.addrOf (k + i) at hpc
  subst hpc
  have h1 : d.regs.get64 .rax = w64 a := (hm.regs .rax _ hrax).trans era
  have h2 : d.regs.get64 r = w64 b := (hm.regs r _ hr).trans erb
  have h3 : d.regs.get64 .rdx = 0 := hm.regs .rdx _ hrdx
  have key : (w = .W32 ∨ w = .W64) ∧ low w (w64 b) ≠ 0 ∧ udivW w (w64 a) (w64 b) = w64 (a / b) ∧
      umodW w (w64 a) (w64 b) = w64 (a % b) := by
    rcases hw with rfl | ⟨rfl, ha', hb'⟩
    · exact ⟨.inr rfl, ofNat_ne hb hb0, div64_apply _ _ ha hb⟩
    · have := ProverAsm.Commit.X64.Absorb.div32_apply a b ha' hb'
      rw [trunc32_apply ha'] at this
      exact ⟨.inl rfl, low32_ne hb' hb0, this⟩
  refine Eventually.bind (step_div key.1 (r := r) (i := j1) (j := j2) (placed_infix hp hd) hm (by rw [h3]; simp)
    (by rw [h2]; exact key.2.1) (by rw [h1, h2, key.2.2.1]; exact hq) (by rw [h1, h2, key.2.2.2]; exact hrm))
    fun s' ⟨hps, hms⟩ ↦ ?_
  exact walk_then hp hwk hwf hret (by rw [hps, Nat.add_assoc]) hms cont

/-- **A walk goes on past `div` of a word of memory.** -/
theorem div_thenM (hp : Placed code k) (hwf : env.WFRo) (hm : Match env S st.data)
    (hpc : Stop.Ok env k st (.stuck i)) {w : Width} {o : RegOrMem w} {a b j1 j2 : Nat}
    (hw : w = .W64 ∨ w = .W32 ∧ a < 2 ^ 32 ∧ b < 2 ^ 32)
    (hd : code[i]? = some (.instr (.regular .W64 w (.div o)))) {ra rb : Sym}
    (hrax : S.reg .rax = some ra) (hrdx : S.reg .rdx = some (.lit 0)) (hr : S.readRM o = some rb)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hb0 : 0 < b) (era : ra.eval env = w64 a)
    (erb : low w (rb.eval env) = low w (w64 b))
    (hq : env.vars j1 = w64 (a / b)) (hrm : env.vars j2 = w64 (a % b)) {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hwk : run code jt cuts (i + 1) (afterDiv j1 j2 S) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  change pc = Host.addrOf (k + i) at hpc
  subst hpc
  have h1 : d.regs.get64 .rax = w64 a := (hm.regs .rax _ hrax).trans era
  have h3 : d.regs.get64 .rdx = 0 := hm.regs .rdx _ hrdx
  have key : (w = .W32 ∨ w = .W64) ∧ low w (w64 b) ≠ 0 ∧ udivW w (w64 a) (w64 b) = w64 (a / b) ∧
      umodW w (w64 a) (w64 b) = w64 (a % b) := by
    rcases hw with rfl | ⟨rfl, ha', hb'⟩
    · exact ⟨.inr rfl, ofNat_ne hb hb0, div64_apply _ _ ha hb⟩
    · have := ProverAsm.Commit.X64.Absorb.div32_apply a b ha' hb'
      rw [trunc32_apply ha'] at this
      exact ⟨.inl rfl, low32_ne hb' hb0, this⟩
  have e1 : ∀ x, udivW w x (rb.eval env) = udivW w x (w64 b) := fun x ↦ by unfold udivW; rw [erb]
  have e2 : ∀ x, umodW w x (rb.eval env) = umodW w x (w64 b) := fun x ↦ by unfold umodW; rw [erb]
  refine Eventually.bind (step_divRM key.1 (i := j1) (j := j2) (placed_infix hp hd) hm hwf hr (by rw [h3]; simp)
    (by rw [erb]; exact key.2.1) (by rw [h1, e1, key.2.2.1]; exact hq) (by rw [h1, e2, key.2.2.2]; exact hrm))
    fun s' ⟨hps, hms⟩ ↦ ?_
  exact walk_then hp hwk hwf hret (by rw [hps, Nat.add_assoc]) hms cont

end

/-! ## The sizes -/

namespace GCtx

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

theorem Ok.B_eq : x.gp.B = 2 ^ x.gp.g * x.gp.step := x.gp.B_eq hx.gpOk.layer_g

omit [Host] hx in
theorem B_pos : 0 < x.gp.B := Nat.two_pow_pos _

theorem Ok.held_eq : x.gp.held = x.nB * x.gp.B := (Nat.div_mul_cancel hx.gpOk.held).symm

theorem Ok.first_eq : x.gp.firstRow = x.gp.firstBlock * x.gp.B := (Nat.div_mul_cancel hx.gpOk.first).symm

theorem Ok.nB_pos : 0 < x.nB := by
  have h := hx.held_eq
  have := hx.geo.held
  rcases Nat.eq_zero_or_pos x.nB with h0 | h0
  · rw [h0, Nat.zero_mul] at h; omega
  · exact h0

theorem Ok.B_le : x.gp.B ≤ x.gp.held := Nat.le_of_dvd hx.geo.held hx.gpOk.held

theorem Ok.len_lt : x.len < 2 ^ 61 ∨ x.len = 2 ^ 61 := by
  have := hx.win_nw; omega

theorem Ok.len_le : 8 * x.len ≤ 2 ^ 64 := by have := hx.win_nw; omega

theorem Ok.two_n (h : x.src.staged = true) : 8 ∣ x.n ∧ 8 ≤ x.n ∧ 8 ∣ x.gp.step ∧ 8 ≤ x.gp.step := by
  obtain ⟨h1, h2⟩ := hx.staged h
  have hs : 8 ∣ x.gp.step := Nat.pow_dvd_pow 2 h2
  exact ⟨h1, Nat.le_of_dvd hx.nPos h1, hs, Nat.le_of_dvd x.gp.step_pos hs⟩

/-- **A group is no larger than the window.** -/
theorem Ok.group_le : x.group ≤ x.len := by
  have hB := hx.B_le
  have key : x.width ≤ x.gp.step * x.n := by
    unfold GArgs.width
    split
    · rename_i h
      obtain ⟨-, h1, -, h2⟩ := hx.two_n h
      exact (Nat.mul_le_mul h2 h1 : 8 * 8 ≤ _)
    · exact Nat.le_mul_of_pos_left _ x.gp.step_pos
  calc x.group ≤ 2 ^ x.gp.g * (x.gp.step * x.n) := Nat.mul_le_mul_left _ key
    _ = x.gp.B * x.n := by rw [hx.B_eq, Nat.mul_assoc]
    _ ≤ x.len := Nat.mul_le_mul_right _ hB

theorem Ok.width_pos : 0 < x.width := by
  unfold GArgs.width; split
  · decide
  · exact hx.nPos

theorem Ok.group_pos : 0 < x.group := Nat.mul_pos (Nat.two_pow_pos _) hx.width_pos

omit [Host] hx in
theorem width_le : x.width ≤ x.group := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- A streamed pass's rows are whole lines. -/
theorem Ok.width8 (h : x.stream = true) : 8 ∣ x.width := by
  unfold GArgs.width; split
  · decide
  · exact hx.geo.lines h

theorem Ok.group8 (h : x.stream = true) : 8 ∣ x.group := (hx.width8 h).mul_left _

omit [Host] hx in
theorem stage_cases : x.stageLen = 0 ∨ x.stageLen = x.group := by
  unfold GArgs.stageLen; split <;> simp

omit [Host] hx in
theorem scratch_cases : x.scratchLen = 0 ∨ x.scratchLen = x.group := by
  unfold GArgs.scratchLen; split <;> simp

theorem Ok.n_le : x.n ≤ x.len := Nat.le_mul_of_pos_left _ hx.geo.held

/-- **A row of the window**, of block `b` at residue `t`: in the window, its number in the domain. -/
theorem Ok.row {b t i : Nat} (hb : x.gp.firstBlock ≤ b) (hb' : b < x.hiB) (ht : t < x.gp.step) (hi : i < 2 ^ x.gp.g) :
    x.gp.firstRow ≤ x.rowU b t i ∧ x.rowU b t i < x.gp.firstRow + x.gp.held ∧ x.rowU b t i / x.gp.B = b ∧
      x.rowU b t i % x.gp.step = t := by
  obtain ⟨h1, h2, -, -⟩ := x.gp.group_row hx.gpOk.layer_g b t i ht hi
  have hB := hx.B_eq
  have hlt : t + i * x.gp.step < x.gp.B := by
    rw [hB]
    have := Nat.mul_le_mul_right x.gp.step (show i + 1 ≤ 2 ^ x.gp.g from hi)
    rw [Nat.succ_mul] at this
    omega
  have e1 := hx.first_eq; have e2 := hx.held_eq
  have l1 := Nat.mul_le_mul_right x.gp.B hb
  have l2 := Nat.mul_le_mul_right x.gp.B (show b + 1 ≤ x.gp.firstBlock + x.nB from hb')
  rw [Nat.succ_mul, Nat.add_mul] at l2
  refine ⟨?_, ?_, h1, h2⟩ <;> unfold rowU <;> omega

theorem Ok.dom64 : x.gp.firstRow + x.gp.held < 2 ^ 64 := by
  have h1 := hx.geo.dom
  have h2 : 2 ^ x.gp.D ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hx.geo.dim.2
  have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  omega

/-- A block's sub-index is one of `run_layers`'. -/
theorem Ok.blk_lt {b : Nat} (hb : b < x.hiB) : b < 2 ^ x.gp.layer := by
  have h1 := hx.geo.dom
  have e1 := hx.first_eq; have e2 := hx.held_eq
  have hD : 2 ^ x.gp.D = 2 ^ x.gp.layer * x.gp.B := by
    unfold ProverAsm.Model.Ntt.Gathered.B
    rw [← Nat.pow_add]; congr 1; have := hx.gpOk.layer_g; omega
  have : x.hiB * x.gp.B ≤ 2 ^ x.gp.layer * x.gp.B := by
    unfold GArgs.hiB; rw [Nat.add_mul, ← hD]; omega
  exact Nat.lt_of_lt_of_le hb (Nat.le_of_mul_le_mul_right this B_pos)

theorem Ok.blk64 {b : Nat} (hb : b ≤ x.hiB) : b < 2 ^ 64 := by
  have hp := hx.blk_lt (b := x.hiB - 1) (by have := hx.nB_pos; unfold GArgs.hiB; omega)
  have h1 : 2 ^ x.gp.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide)
    (by have := hx.gpOk.layer_g; have := hx.geo.dim.2; omega)
  have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  omega

/-- The claim's tasks are the job's. -/
theorem Ok.stop_le : x.c.stop ≤ x.gp.step / (if x.src.staged then 8 else 1) := hx.claim.2.1

omit [Host] hx in
/-- **A group's first word's address**, as the code computes it: `w + 8 · (row · num_ntts + o)`. -/
theorem dst {b t o : Nat} :
    winAddr x.w x.n x.gp.firstRow (x.rowU b t 0) o =
      x.w + w64 (((t + x.gp.B * b - x.gp.firstRow) * x.n + o) * 8) := by
  unfold winAddr rowU Commit.off
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm 8, Nat.mul_comm b, Nat.add_comm (x.gp.B * b)]

theorem Ok.first_le {b t : Nat} (hb : x.gp.firstBlock ≤ b) : x.gp.firstRow ≤ t + x.gp.B * b := by
  have := Nat.mul_le_mul_right x.gp.B hb
  rw [← hx.first_eq, Nat.mul_comm] at this
  omega

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
