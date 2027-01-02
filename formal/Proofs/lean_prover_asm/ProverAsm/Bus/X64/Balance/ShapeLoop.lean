module

public import ProverAsm.Bus.X64.Balance.ShapeRun

/-!
# `leaf::prove_balance`: `check_bus_shape`'s scalar loops

At a scalar loop's head (`cS1 l`, `ES`) region 9 is block `i0`'s count, `N - i0` blocks are left (ghost 134) and RSI
(ghost 138) bounds the blocks before. A round (`sc_round`) takes RSI over block `i0`; the loop (`sc_loop`, on ghost
134) leaves at the pull side (271) or the check (429).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- The blocks a side's loops have taken: `i0` of side `l`, the push side's all when `l = 1`. -/
def doneP (a : BalanceArgs) (l i0 : Nat) : Nat × Nat := if l = 0 then (i0, 0) else ((sideBs a 0).length, i0)

/-- **At a scalar loop's head** (`cS1 l`): region 9 block `i0`'s count, `N - i0` blocks left (ghost 134), RSI no
narrower than the blocks before it. -/
def ES (m0 : MachineData) (a : BalanceArgs) (l : Nat) (g : Nat → BitVec 64) : Prop :=
  ∃ i0, i0 < (sideBs a l).length ∧ g 133 = sideP m0 l + BitVec.ofNat 64 (40 * i0 + 16) ∧
    (g 134).toNat = (sideBs a l).length - i0 ∧ Wide a [138] (doneP a l i0).1 (doneP a l i0).2 g

/-- `c` more blocks taken. -/
theorem doneP_add {a : BalanceArgs} {l i0 c : Nat} (hl : l < 2) {l' i : Nat}
    (h : l' = 0 ∧ i < (doneP a l (i0 + c)).1 ∨ l' = 1 ∧ i < (doneP a l (i0 + c)).2) :
    (l' = 0 ∧ i < (doneP a l i0).1 ∨ l' = 1 ∧ i < (doneP a l i0).2) ∨ (l' = l ∧ i0 ≤ i ∧ i < i0 + c) := by
  unfold doneP at h ⊢
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> simp at h ⊢ <;> omega

theorem cS1_i {l : Nat} (hl : l < 2) : jOf (cS1 l).i = [138] ∧ flOf (cS1 l).i = false ∧ tabOf (cS1 l).i = true := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> decide

/-- **Before the pull side's loops** (271): its block `j0` the next (ghost 139), its end (135), RSI no narrower than
the push blocks and the pull blocks before `j0`. -/
def E271 (m0 : MachineData) (a : BalanceArgs) (g : Nat → BitVec 64) : Prop :=
  ∃ j0, j0 < (sideBs a 1).length ∧ g 139 = sideP m0 1 + BitVec.ofNat 64 (40 * j0) ∧
    g 135 = sideP m0 1 + BitVec.ofNat 64 (40 * (sideBs a 1).length) ∧ Wide a [138] (sideBs a 0).length j0 g

/-- **Before the check** (429): RSI no narrower than any block. -/
abbrev E429 (a : BalanceArgs) : (Nat → BitVec 64) → Prop := Wide a [138] (sideBs a 0).length (sideBs a 1).length

theorem mul_apply (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]

theorem endS_eval [Kraken.Labels] (env : Env) :
    endS.eval env = env.vars 2 + (env.vars 8 + env.vars 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 := by
  simp only [endS, mul40S, addS, mulS, Sym.eval, add_apply, mul_apply]

/-- `40 L`, a side's blocks' bytes, does not wrap: below `2^64`. -/
theorem bytes40_lt {L x : Nat} (h : x + 40 * L ≤ 2 ^ 64) : 40 * L < 2 ^ 64 := by
  refine Nat.lt_of_le_of_ne (Nat.le_trans (Nat.le_add_left _ _) h) fun he => ?_
  have h1 : (40 * L) % 40 = 0 := Nat.mul_mod_right 40 L
  rw [he] at h1
  exact absurd h1 (by decide)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **The pull side's end** at any cut: R15 and RBP (ghosts 2, 8) its blocks and their count. -/
theorem pull_end (h : BalanceInputs rt S σ0 a m0) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own)) :
    g 2 = sideP m0 1 ∧
      g 2 + (g 8 + g 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 =
        sideP m0 1 + BitVec.ofNat 64 (40 * (sideBs a 1).length) ∧
      (g 2 + (g 8 + g 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = g 2 ↔ (sideBs a 1).length = 0) := by
  have hin := h.inputsAt
  obtain ⟨-, -, -, h1, -⟩ := hin
  have g2 : g 2 = sideP m0 1 := hA.fixed.regs .rcx
  have g8 : (g 8).toNat = (sideBs a 1).length := by
    rw [show (8 : Nat) = Reg64.r8.idx from rfl, hA.fixed.regs .r8]; exact h1
  have hnw := side_nw h (show 1 < 3 by decide)
  unfold NoWrap at hnw
  have hlt := bytes40_lt hnw
  have e8 : g 8 = BitVec.ofNat 64 (sideBs a 1).length := by
    rw [← g8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : (g 8 + g 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (40 * (sideBs a 1).length) := by
    rw [e8, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
    congr 1
    omega
  refine ⟨g2, by rw [e, g2], ?_⟩
  rw [e]
  constructor
  · intro he
    have h0 : BitVec.ofNat 64 (40 * (sideBs a 1).length) = 0#64 := by
      rw [g2] at he
      have := congrArg (· - sideP m0 1) he
      simpa only [BitVec.add_comm (sideP m0 1), BitVec.add_sub_cancel, BitVec.sub_self] using this
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_zero] at this
    omega
  · intro h0
    rw [h0, Nat.mul_zero]
    exact BitVec.add_zero _

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {n : Nat}

/-- **A loop's widest over `c` more blocks**: an edge from `A` that `maxOk` checks, whose region 9 lies `b9` bytes
into side `l`'s blocks and whose counts at `os` are blocks `i0` to `i0 + c`'s, takes them. -/
theorem wide_take (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2) {A B : Cut2}
    {E : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (PSh rt σ0 m0 a n E) g st (rtRel σ0.own))
    {rest : List (Nat × Nat)} (hrs : A.rs = rsF ++ rest) (hlab : A.labels = labsF) (hd : A.dirty = dirtyE)
    {b9 w : Nat} (h9 : (A.regions g)[9]? = some (sideP m0 l + BitVec.ofNat 64 b9, w)) {i0 c : Nat}
    (hc : i0 + c ≤ (sideBs a l).length) {os : List Nat} (hos : ∀ m < c, ∃ o ∈ os, b9 + o = 40 * (i0 + m) + 16)
    (hos' : ∀ o ∈ os, ∃ m < c, b9 + o = 40 * (i0 + m) + 16)
    {σ : List (Nat × Sym)} (hok : maxOk A B σ os = true) (hB : (jOf B.i).isEmpty = false)
    (hfl : flOf A.i = true → ∀ t ∈ flipT, t.eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ 63))
    (hW : Wide a (jOf A.i) (doneP a l i0).1 (doneP a l i0).2 g) :
    Wide a (jOf B.i) (doneP a l (i0 + c)).1 (doneP a l (i0 + c)).2 (gOf σ (A.envAt k g st.data)) := by
  refine wide_step hok hB hfl hW (fun l' i hi => (doneP_add hl hi).imp id fun ⟨e1, e2, e3⟩ => ?_) fun o ho => ?_
  swap
  · subst e1
    obtain ⟨o, ho, he⟩ := hos (i - i0) (by omega)
    exact ⟨o, ho, Nat.le_of_eq (cnt_load h hS hA hrs hlab hd hl h9 (by rw [he, Nat.add_sub_cancel' e2]) (by omega))⟩
  · obtain ⟨m, hm, he⟩ := hos' o ho
    have hit : i0 + m < (sideBs a l).length := by omega
    rw [← cnt_load h hS hA hrs hlab hd hl h9 he hit]
    unfold cntOf
    rw [List.getElem?_eq_getElem hit]
    exact coords_le h.bounded hl _ (List.getElem_mem hit)

/-- **A scalar round's widest**: an edge from `cS1 l` that `maxOk` checks with the count at 0 takes block `i0`. -/
theorem sc_wide (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g st (rtRel σ0.own))
    {B : Cut2} {p : Nat} {gs : List (Nat × Sym)} {lf : Leaf} (hok : edgeSh (cS1 l) B p gs [0] lf = true)
    (hjB : jOf B.i = [138]) {i0 : Nat} (hi0 : i0 < (sideBs a l).length)
    (h133 : g 133 = sideP m0 l + BitVec.ofNat 64 (40 * i0 + 16))
    (hW : Wide a [138] (doneP a l i0).1 (doneP a l i0).2 g) :
    Wide a [138] (doneP a l (i0 + 1)).1 (doneP a l (i0 + 1)).2
      (gOf (sigmaOf (cS1 l) B lf.S) ((cS1 l).envAt k g st.data)) := by
  have h9 : ((cS1 l).regions g)[9]? = some (g 133, 8) := by rw [Cut.regions_get]; rfl
  obtain ⟨hj, hf, -⟩ := cS1_i hl
  rw [← hjB]
  exact wide_take h hS hl hA (rest := [(131, 8), (132, 16), (133, 8)]) rfl rfl rfl (by rw [h9, h133]) (c := 1)
    (by omega) (fun m hm => ⟨0, List.mem_singleton_self _, by omega⟩)
    (fun o ho => by obtain rfl := List.mem_singleton.mp ho; exact ⟨0, by omega, by omega⟩) (edgeSh_max hok) (by rw [hjB]; rfl)
    (fun h => by rw [hf] at h; cases h) (by rw [hj]; exact hW)

/-- **A scalar round**: from `cS1 l` with `i0 + 1` blocks not the last, back at `cS1 l` with block `i0` taken. -/
theorem sc_round (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {l : Nat} (hl : l < 2)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : edgeSh (cS1 l) (cS1 l) 9 gsSS [0] lf = true)
    (hl' : lf.Holds ((cS1 l).envAt k g st.data) k st') (hc : (g 134).toNat ≠ 1) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 l) (PSh rt σ0 m0 a n (ES m0 a l))
      (gOf (sigmaOf (cS1 l) (cS1 l) lf.S) ((cS1 l).envAt k g st.data)) st' (rtRel σ0.own) ∧
      (gOf (sigmaOf (cS1 l) (cS1 l) lf.S) ((cS1 l).envAt k g st.data) 134).toNat < (g 134).toNat := by
  set env := (cS1 l).envAt k g st.data
  set g' := gOf (sigmaOf (cS1 l) (cS1 l) lf.S) env
  obtain ⟨-, -, i0, hi0, h133, h134, hW⟩ := hA.p
  have hlt : i0 + 1 < (sideBs a l).length := by omega
  have h9 : ((cS1 l).regions g)[9]? = some (g 133, 8) := by rw [Cut.regions_get]; rfl
  have hb9 : env.base 9 = g 133 := Env.base_eq h9
  have e133 : g' 133 = sideP m0 l + BitVec.ofNat 64 (40 * (i0 + 1) + 16) := by
    rw [show g' 133 = _ from edgeSh_g (v := .ptr 9 40) hok (by simp [gsSS]) env]
    show env.base 9 + BitVec.ofInt 64 40 = _
    rw [hb9, h133, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have e134 : g' 134 = g 134 - BitVec.ofNat 64 1 := by
    rw [show g' 134 = _ from edgeSh_g (v := subS (.var 134) (.lit 1)) hok (by simp [gsSS]) env]
    exact sub_apply _ _
  have h1 : 1 ≤ (g 134).toNat := by omega
  have t134 : (g' 134).toNat = (sideBs a l).length - (i0 + 1) := by
    rw [e134, toNat_sub_ofNat h1, h134]; omega
  obtain ⟨-, -, ht⟩ := cS1_i hl
  have hW' := sc_wide h hS hl hA hok (cS1_i hl).1 hi0 h133 hW
  refine ⟨sh_edge h hS hA (fun _ => lab_ghosts hA.m rfl rfl rfl) hok hl' (by decide) ht rfl rfl rfl rfl rfl
    (.inr ⟨133, 8, l, _, rfl, by decide, hl, e133, by omega, fun q hq => by cases hq⟩) ⟨i0 + 1, hlt, e133, t134, hW'⟩,
      ?_⟩
  rw [t134, h134]
  omega

omit [Host] in
/-- `x - 1` is zero exactly when `x` is one. -/
theorem dec_zero {x : BitVec 64} (h1 : 1 ≤ x.toNat) : x - BitVec.ofNat 64 1 = 0#64 ↔ x.toNat = 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [toNat_sub_ofNat h1, BitVec.toNat_zero] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [toNat_sub_ofNat h1, BitVec.toNat_zero]
    omega

omit [Host] in
/-- A scalar round's test, `x - 1 ≠ 0`. -/
theorem dec_cond [Kraken.Labels] {env : Env} {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (subS (.var 134) (.lit 1)) (.lit 0))).eval env = b) :
    (env.vars 134 - BitVec.ofNat 64 1 = 0#64) = (b = false) := by
  simp only [subS, SBool.eval, Sym.eval, CmpOp.apply, sub_apply, low, Width.bits, BitVec.setWidth_eq] at h
  subst h
  simp

omit [Host] in
/-- The pull side's test, `R15 = end`. -/
theorem end_cond [Kraken.Labels] {env : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.var 2) endS).eval env = b) :
    (env.vars 2 + (env.vars 8 + env.vars 8 * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = env.vars 2) = (b = true) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, endS_eval] at h
  subst h
  simp only [Sym.eval]
  rw [beq_iff_eq]
  exact propext eq_comm

/-- **The push side's scalar loop, one step**: a round, or out to the pull side (271) or the check (429). -/
theorem sc_step0 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 0) (PSh rt σ0 m0 a n (ES m0 a 0)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 0) (PSh rt σ0 m0 a n (ES m0 a 0)) g' st' (rtRel σ0.own) ∧
        (g' 134).toNat < (g 134).toNat) ∨
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g' st' (rtRel σ0.own)) st :=
          by
  have hw := wSc0_ok
  rw [wSc0] at hw
  simp only [Option.all] at hw
  obtain ⟨e0, hw⟩ := walkSh_some hw
  obtain ⟨e1, hw⟩ := walkSh_some hw
  obtain ⟨e2, -⟩ := walkSh_some hw
  obtain ⟨-, -, i0, hi0, h133, h134, hW⟩ := hA.p
  have h1 : 1 ≤ (g 134).toNat := by omega
  obtain ⟨g2, gend, hend⟩ := pull_end h hA
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) wSc0 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => ?_, fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · have hc := dec_cond hl.2.1.1
    simp only [Bool.true_eq_false, eq_iff_iff, iff_false] at hc
    exact .done _ (.inl ⟨_, sc_round h hS (by decide) hA e0 hl fun he => hc ((dec_zero h1).mpr he)⟩)
  · have hc := (dec_zero h1).mp (by simpa using (dec_cond hl.2.1.2.1))
    have he : (sideBs a 1).length = 0 := hend.mp (by simpa using end_cond hl.2.1.1)
    have hW' := sc_wide h hS (by decide) hA e1 (by decide) hi0 h133 hW
    refine .done _ (.inr (.inl ⟨_, shape_edge hA e1 hl (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ?_⟩))
    simp only [doneP, ite_true] at hW'
    show Wide a [138] _ _ _
    rw [show (sideBs a 0).length = i0 + 1 by omega, he]
    exact hW'
  · have hc := (dec_zero h1).mp (by simpa using (dec_cond hl.2.1.2.1))
    have he : (sideBs a 1).length ≠ 0 := fun he => by simpa [hend.mpr he] using end_cond hl.2.1.1
    have hW' := sc_wide h hS (by decide) hA e2 (by decide) hi0 h133 hW
    set g' := gOf (sigmaOf (cS1 0) c271 _) ((cS1 0).envAt k g st.data)
    have g139 : g' 139 = sideP m0 1 + BitVec.ofNat 64 (40 * 0) := by
      rw [show g' 139 = _ from edgeSh_g (v := .var 2) e2 (by simp [gsP]) _]
      rw [Nat.mul_zero, BitVec.add_zero]
      exact g2
    have g135 : g' 135 = sideP m0 1 + BitVec.ofNat 64 (40 * (sideBs a 1).length) := by
      rw [show g' 135 = _ from edgeSh_g (v := endS) e2 (by simp [gsP]) _, endS_eval]
      exact gend
    refine .done _ (.inr (.inr ⟨_, sh_edge h hS hA (fun _ => lab_ghosts hA.m rfl rfl rfl) e2 hl (le_refl _)
      (by decide) rfl rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) ⟨0, by omega, g139, g135, ?_⟩⟩))
    simp only [doneP, ite_true] at hW'
    show Wide a [138] _ _ _
    rw [show (sideBs a 0).length = i0 + 1 by omega]
    exact hW'

/-- **The pull side's scalar loop, one step**: a round, or out to the check (429). -/
theorem sc_step1 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 1) (PSh rt σ0 m0 a n (ES m0 a 1)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 1) (PSh rt σ0 m0 a n (ES m0 a 1)) g' st' (rtRel σ0.own) ∧
        (g' 134).toNat < (g 134).toNat) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) st := by
  have hw := wSc1_ok
  rw [wSc1] at hw
  simp only [Option.all] at hw
  obtain ⟨e0, hw⟩ := walkSh_some hw
  obtain ⟨e1, -⟩ := walkSh_some hw
  obtain ⟨-, -, i0, hi0, h133, h134, hW⟩ := hA.p
  have h1 : 1 ≤ (g 134).toNat := by omega
  refine At2.walk hp hA (cuts := cutsSh) (jt := jumpTargets) wSc1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => ?_, fun st' hl => ?_, trivial⟩
  · have hc := dec_cond hl.2.1.1
    simp only [Bool.true_eq_false, eq_iff_iff, iff_false] at hc
    exact .done _ (.inl ⟨_, sc_round h hS (by decide) hA e0 hl fun he => hc ((dec_zero h1).mpr he)⟩)
  · have hc := (dec_zero h1).mp (by simpa using (dec_cond hl.2.1.1))
    have hW' := sc_wide h hS (by decide) hA e1 (by decide) hi0 h133 hW
    refine .done _ (.inr ⟨_, shape_edge hA e1 hl (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) ?_⟩)
    simp only [doneP, Nat.one_ne_zero, ite_false] at hW'
    show Wide a [138] _ _ _
    rw [show (sideBs a 1).length = i0 + 1 by omega]
    exact hW'

/-- **The pull side's scalar loop**: from its head, at the check. -/
theorem sc_loop1 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) :
    ∀ j g st, (g 134).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 1) (PSh rt σ0 m0 a n (ES m0 a 1)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g',
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (sc_step1 hp h hS hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

/-- **The push side's scalar loop**: from its head, at the pull side's loops or the check. -/
theorem sc_loop0 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) :
    ∀ j g st, (g 134).toNat = j →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cS1 0) (PSh rt σ0 m0 a n (ES m0 a 0)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' =>
        (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c429 (PSh rt σ0 m0 a n (E429 a)) g' st' (rtRel σ0.own)) ∨
        ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c271 (PSh rt σ0 m0 a n (E271 m0 a)) g' st' (rtRel σ0.own)) st
            := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro g st hj hA
    refine Eventually.bind (sc_step0 hp h hS hA) fun st1 h1 => ?_
    rcases h1 with ⟨g1, hA1, hlt⟩ | h1
    · exact ih _ (hj ▸ hlt) g1 st1 rfl hA1
    · exact .done _ h1

end

end

end ProverAsm.Bus.X64.Balance
