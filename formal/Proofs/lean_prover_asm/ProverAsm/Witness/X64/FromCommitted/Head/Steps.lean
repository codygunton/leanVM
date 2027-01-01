module

public import ProverAsm.Witness.X64.FromCommitted.Head.Calls
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.FromCommitted.Head.Walks

/-!
# `from_committed` up to the tasks: to the slots' buffer

- `h0_step`: the entry's `assert!`s hold; `h22_step`: `written`; `h29_step`: the extent's size and its `malloc`, or no
  extent; `h58_step`: its buffer in place;
- `h66_step`: the slots' `malloc`, or no slots.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Head

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Witness.X64.FromCommitted.Tail (jt LF Clean RtNow Rc ult_eval eq_eval ja_false)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {y : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- At the entry. -/
def P0 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := BaseG y g ∧ RtNow y.x [] d.dmem ∧ d.df = false

def P22 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := P0 y g d ∧ g 36 = BitVec.ofNat 64 (2 ^ y.x.nLog)

/-- What holds once `written` is known. -/
def PW (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG y g ∧ g 36 = BitVec.ofNat 64 (2 ^ y.x.nLog) ∧ g 30 = BitVec.ofNat 64 y.w ∧ d.df = false

/-- `written` in two parts. -/
def W2 (y : Ctx) (g : Nat → BitVec 64) : Prop := g 37 + g 38 = BitVec.ofNat 64 y.w

def P29 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := PW y g d ∧ W2 y g ∧ RtNow y.x [] d.dmem

/-- What holds once the extent is in place. -/
def PE (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW y g d ∧ g 31 = BitVec.ofNat 64 (320000 * y.w) ∧ g 33 ≠ 0 ∧ (g 33).toNat % 8 = 0

/-- The extent's block, and the slots'. -/
def extBs (y : Ctx) (b : BitVec 64) : List (BitVec 64 × Nat) := if 0 < y.w then [(b, 2560000 * y.w)] else []

def slotBs (y : Ctx) (b : BitVec 64) : List (BitVec 64 × Nat) := if 0 < y.w then [(b, 16 * y.w)] else []

/-- After the extent's `malloc`. -/
def P58 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW y g d ∧ W2 y g ∧ g 31 = BitVec.ofNat 64 (320000 * y.w) ∧ 0 < y.w ∧
    (g 33 ≠ 0 → (g 33).toNat % 8 = 0 ∧ RtNow y.x (extBs y (g 33)) d.dmem)

def P66 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE y g d ∧ W2 y g ∧ RtNow y.x (extBs y (g 33)) d.dmem

/-- After the slots' `malloc`. -/
def P76 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE y g d ∧ W2 y g ∧ 0 < y.w ∧ (g 34 ≠ 0 → RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) d.dmem)

/-- The slots are filled. -/
def P181 (y : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PE y g d ∧ g 40 = BitVec.ofNat 64 y.w ∧ (0 < y.w → g 34 ≠ 0) ∧
    RtNow y.x (slotBs y (g 34) ++ extBs y (g 33)) d.dmem ∧ Slots d.dmem (g 34) (g 33) y.w y.w

theorem Ok.w_lt (hy : Ok y) : 2560000 * y.w < 2 ^ 63 := hy.sizeLt

/-- The arguments' ghosts. -/
theorem Ok.args (hy : Ok y) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) A P g st (rtRel y.x.own)) :
    g 2 = BitVec.ofNat 64 y.inst ∧ g 3 = BitVec.ofNat 64 y.x.depth ∧ g 4 = BitVec.ofNat 64 y.x.nLog ∧
      g 5 = y.x.res ∧ g 8 = y.col ∧ g 9 = BitVec.ofNat 64 y.len :=
  ⟨(hA.fixed.regs .rcx).trans hy.rcx, (hA.fixed.regs .rdx).trans hy.rdx, (hA.fixed.regs .rsi).trans hy.rsi,
    hA.fixed.regs .rdi, (hA.fixed.regs .r8).trans hy.r8, (hA.fixed.regs .r9).trans hy.r9⟩

theorem Ok.inst_lt (hy : Ok y) : y.inst < 2 ^ 63 ∧ 2 ^ y.x.nLog < 2 ^ 60 := by
  have h1 := hy.instLe
  have h2 : 2 ^ y.x.nLog < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) hy.x.nLog60
  omega

/-- **The entry's `assert!`s hold.** -/
theorem h0_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h0 (P0 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h22 (P22 y) g' st' (rtRel y.x.own))
      st := by
  obtain ⟨hB, hrt, hdf⟩ := hA.p
  obtain ⟨a2, a3, a4, a5, a8, a9⟩ := hy.args hA
  obtain ⟨hi, hn⟩ := hy.inst_lt
  have hlen := hy.lenGe
  have hlt := hy.lenLt
  have hsh := shlx_eval (env := h0.envAt k g st.data) (n := y.x.nLog) a4 hy.x.nLog60
  have hja := ja_false (env := h0.envAt k g st.data) (a := .var 2) a2 hsh.1 (by omega) hy.instLe
  have hb := ult_eval (env := h0.envAt k g st.data) (a := .var 9) a9 hsh.2 hy.lenLt (by omega)
  rw [decide_eq_false (by omega)] at hb
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w0 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (hc.2.1.symm.trans hja) (by decide)
  · exact absurd (hc.2.1.symm.trans hja) (by decide)
  · have h : (!(SBool.cmp .eq .W8 _ (.lit 0)).eval (h0.envAt k g st.data)) = true := hc.1
    rw [andb_eval, hb] at h
    exact absurd h (by decide)
  · refine .done _ ⟨_, hy.edge hA (B := h22) (t := []) (t' := []) rfl rfl hB hm hpc chk_0.1 (by decide) rfl (by decide)
      (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq) ⟨⟨hB.next (by decide), ?_, hm.df.trans hdf⟩, ?_⟩⟩
    · exact hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) chk_0.2)
    · exact hsh.1

/-- **`written`.** -/
theorem h22_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h22 (P22 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h29 (P29 y) g' st' (rtRel y.x.own))
      st := by
  obtain ⟨⟨hB, hrt, hdf⟩, h36⟩ := hA.p
  have hw := rem_quo (env := h22.envAt k g st.data) (hy.args hA).1 hy.inst_lt.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w22 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, hy.edge hA (B := h29) (t := []) (t' := []) rfl rfl hB hm hpc chk_22 (by decide) rfl (by decide)
    (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
    ⟨⟨hB.next (by decide), h36, add_eval.trans hw, hm.df.trans hdf⟩, hw, ?_⟩⟩
  exact hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := []) (by decide) (edge_within chk_22))

omit [Host] in
/-- The extent's words and bytes. -/
theorem ext_eval [Kraken.Labels] {env : Env} (h : env.vars 30 = BitVec.ofNat 64 y.w) :
    extS.eval env = BitVec.ofNat 64 (320000 * y.w) ∧
      (Sym.bin .mul .W64 extS (.lit 8)).eval env = BitVec.ofNat 64 (2560000 * y.w) := by
  have e : extS.eval env = BitVec.ofNat 64 (320000 * y.w) := by
    unfold extS
    rw [mul_eval, lit_eval, show (Sym.var 30).eval env = _ from h, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine ⟨e, ?_⟩
  rw [mul_eval, lit_eval, e, ← BitVec.ofNat_mul]
  congr 1
  omega

omit [Host] in
theorem aligned8 {n : Nat} {p : BitVec 64} (h : MallocAligned n p) (hn : 8 ≤ n) : p.toNat % 8 = 0 := h 3 (by decide) hn

/-- **The extent's `malloc`**, or no extent. -/
theorem h29_step (hp : Placed code k) (hy : Ok y) (hms : MallocSpec y.x.rt y.x.S')
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h29 (P29 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h66 (P66 y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h58 (P58 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨hB, h36, h30, hdf⟩, hw2, hrt⟩ := hA.p
  have hw := hy.w_lt
  obtain ⟨e1, e2⟩ := ext_eval (y := y) (env := h29.envAt k g st.data) h30
  have ht := test_eval (env := h29.envAt k g st.data) (a := .bin .mul .W64 extS (.lit 8))
  rw [e2] at ht
  have hz : BitVec.ofNat 64 (2560000 * y.w) = 0 ↔ y.w = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl]; omega
  have hmc := mulC_eval (env := h29.envAt k g st.data) (a := .var 30) (b := .lit 320000) h30 (lit_eval _)
    (by omega) (by decide) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w29 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · exact absurd (hc.1.symm.trans hmc) (by decide)
  · -- no block holds an input
    have h0 : y.w = 0 := hz.mp (of_decide_eq_true (ht.symm.trans hc.1))
    have hbs : ∀ b, extBs y b = [] := fun b ↦ ite_eq_right (by omega)
    refine .done _ (.inl ⟨_, hy.edge hA (B := h66) (t := []) (t' := []) rfl rfl hB hm hpc chk_29.1 (by decide) rfl (by decide)
      (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
      ⟨⟨⟨hB.next (by decide), h36, h30, hm.df.trans hdf⟩, e1,
        show BitVec.ofNat 64 8 ≠ 0 ∧ (BitVec.ofNat 64 8).toNat % 8 = 0 by decide⟩, hw2, ?_⟩⟩)
    rw [hbs]
    exact hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) (edge_within chk_29.1))
  · obtain ⟨-, hrsp, hrdi, hwr, hok⟩ := chk_29
    have h0 : 0 < y.w := Nat.pos_of_ne_zero fun h ↦ by
      have := ht.symm.trans hc.1
      rw [decide_eq_true (hz.mpr h)] at this; cases this
    have hl := hy.leaf0 hA rfl hB hm (lim := LF) (by decide) hwr
    have hr := rsp_call rfl hB hm hrsp
    have hd : (reg st1.data .rdi).toNat = 2560000 * y.w := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨σ, hpre, -, hpost⟩ := hy.mallocEff hA rfl hB hm hr (hrt.leaf (hm.kept_ro hA.wf) hl)
    refine (At2.call hA hm hpc (B := h58) (hms σ) ⟨hpre, by rw [hd]; omega,
      .of_sub hy.x.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := σ58)
      (res := [(.rax, 33)]) (resM := []) (p := 11) (lim := LF) (clim := []) (cp := [])
      (Rc := Rc y.x σ (fun _ ↦ False) st1.data) hok fun st2 ⟨hal, hdf2⟩ ↦ ?_).mono fun st2 h ↦ .inr ⟨_, h⟩
    obtain ⟨heff, hres⟩ := hpost st2 hal
    have hB' : BaseG y (gC σ58 [(.rax, 33)] [] (h29.envAt k g st.data) st2.data) := hB.call (by decide)
    refine ⟨heff, (fun c hc ↦ by cases hc), fresh0 rfl, (fun q hq ↦ by cases hq), hy.bounds (t := []) rfl rfl hB',
      fun a h ↦ (hy.cov' (B := h58) (t := []) (t' := []) rfl rfl hB hB' (by decide) (by decide) (by decide) noWin h).imp_right .inl,
      ⟨hB', h36, h30, hdf2⟩, hw2, e1, h0, fun hne ↦ ?_⟩
    obtain ⟨-, hal8, h⟩ := hres.resolve_left fun h ↦ hne h.1
    rw [hd] at hal8 h
    refine ⟨aligned8 hal8 (by omega), ?_⟩
    unfold extBs
    rw [ite_eq_left h0]
    exact h
  · -- the size is in range
    have h : (!(SBool.cmp .eq .W8 _ (.lit 0)).eval (h29.envAt k g st.data)) = false := hc.1
    have h1 : (SBool.cmp .eq .W64 (.bin .shr .W64 extS (.lit 61)) (.lit 0)).eval (h29.envAt k g st.data) = true := by
      have := eq_eval (env := h29.envAt k g st.data) (a := .bin .shr .W64 extS (.lit 61)) (b := .lit 0)
        (w := 320000 * y.w / 2 ^ 61) (B := 0) (by
          rw [shr_eval (by decide), e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) rfl (by omega) (by decide)
      rw [this, decide_eq_true_eq]; omega
    have h2 : (SBool.cmp .ult .W64 (.bin .mul .W64 extS (.lit 8)) (.lit 9223372036854775800)).eval
        (h29.envAt k g st.data) = decide (2560000 * y.w < 9223372036854775800) :=
      ult_eval e2 rfl (by omega) (by decide)
    have h3 : (SBool.cmp .eq .W64 (.bin .mul .W64 extS (.lit 8)) (.lit 9223372036854775800)).eval
        (h29.envAt k g st.data) = decide (2560000 * y.w = 9223372036854775800) :=
      eq_eval e2 rfl (by omega) (by decide)
    have h4 : (SBool.or (.cmp .ult .W64 (.bin .mul .W64 extS (.lit 8)) (.lit 9223372036854775800))
        (.cmp .eq .W64 (.bin .mul .W64 extS (.lit 8)) (.lit 9223372036854775800))).eval (h29.envAt k g st.data) = true := by
      show (_ || _) = true
      rw [h2, h3, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
    rw [andb_eval] at h
    unfold extS at h1 h4
    rw [h1, h4] at h
    exact absurd h (by decide)

/-- **The extent's failed allocation.** -/
theorem stop_604 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 604))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  stop_call hp wS604 (fun lf h ↦ by
    rw [List.mem_singleton.mp h]; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- **The slots' failed allocation.** -/
theorem stop_608 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 608))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  stop_call hp wS608 (fun lf h ↦ by
    rw [List.mem_singleton.mp h]; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- A register's test for `0`. -/
theorem var_test {env : Env} {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = decide (env.vars j = 0) := test_eval

/-- **The extent's buffer in place.** -/
theorem h58_step (hp : Placed code k) (hy : Ok y)
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h58 (P58 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h66 (P66 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨hB, h36, h30, hdf⟩, hw2, h31, h0, h⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w58 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hA rfl hm chk_58.1 (stop_604 hp) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hal, hrt⟩ := h (of_decide_eq_false (var_test.symm.trans hc.1))
  refine .done _ (.inr ⟨_, hy.edge hA (B := h66) (t := []) (t' := []) rfl rfl hB hm hpc chk_58.2 (by decide) rfl (by decide)
    (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
    ⟨⟨⟨hB.next (by decide), h36, h30, hm.df.trans hdf⟩, h31,
      of_decide_eq_false (var_test.symm.trans hc.1), hal⟩, hw2, ?_⟩⟩)
  exact hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) (edge_within chk_58.2))

/-- **The slots' `malloc`**, or no slots. -/
theorem h66_step (hp : Placed code k) (hy : Ok y) (hms : MallocSpec y.x.rt y.x.S')
    (hA : At2 k y.x.m0 224 y.x.Out (Hx y) h66 (P66 y) g st (rtRel y.x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h181 (P181 y) g' st' (rtRel y.x.own)) ∨
        ∃ g', At2 k y.x.m0 224 y.x.Out (Hx y) h76 (P76 y) g' st' (rtRel y.x.own)) st := by
  obtain ⟨⟨⟨hB, h36, h30, hdf⟩, h31, hext⟩, hw2, hrt⟩ := hA.p
  have hw := hy.w_lt
  have hi := hy.inst_lt.1
  have h2 : g 2 = 0 ↔ y.w = 0 := by
    rw [(hy.args hA).1, ← BitVec.toNat_inj, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl]
    unfold Ctx.w; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w66 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : y.w = 0 := h2.mp (of_decide_eq_true (var_test.symm.trans hc.1))
    refine .done _ (.inl ⟨_, hy.edge hA (B := h181) (t := []) (t' := []) rfl rfl hB hm hpc chk_66.1 (by decide) rfl (by decide)
      (by decide) (by decide) noWin (fresh0 rfl) (fun q hq ↦ by cases hq)
      ⟨⟨⟨hB.next (by decide), h36, h30, hm.df.trans hdf⟩, h31, hext⟩, by rw [h0]; rfl, fun h ↦ by omega, ?_,
        fun j hj ↦ by omega⟩⟩)
    unfold slotBs
    rw [ite_eq_right (by omega), List.nil_append]
    exact hrt.leaf (hm.kept_ro hA.wf) (hy.leaf0 hA rfl hB hm (lim := LF) (by decide) (edge_within chk_66.1))
  · obtain ⟨-, hrsp, hrdi, hwr, hok⟩ := chk_66
    have h0 : 0 < y.w := Nat.pos_of_ne_zero fun h ↦ of_decide_eq_false (var_test.symm.trans hc.1) (h2.mpr h)
    have hl := hy.leaf0 hA rfl hB hm (lim := LF) (by decide) hwr
    have hr := rsp_call rfl hB hm hrsp
    have hd : (reg st1.data .rdi).toNat = 16 * y.w := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, shl_eval (by decide),
        show (Sym.var 30).eval (h66.envAt k g st.data) = _ from h30, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    obtain ⟨σ, hpre, -, hpost⟩ := hy.mallocEff hA rfl hB hm hr (hrt.leaf (hm.kept_ro hA.wf) hl)
    refine (At2.call hA hm hpc (B := h76) (hms σ) ⟨hpre, by rw [hd]; omega,
      .of_sub hy.x.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := [])
      (res := [(.rax, 34)]) (resM := []) (p := 11) (lim := LF) (clim := []) (cp := [])
      (Rc := Rc y.x σ (fun _ ↦ False) st1.data) hok fun st2 ⟨hal, hdf2⟩ ↦ ?_).mono fun st2 h ↦ .inr ⟨_, h⟩
    obtain ⟨heff, hres⟩ := hpost st2 hal
    have hB' : BaseG y (gC [] [(.rax, 34)] [] (h66.envAt k g st.data) st2.data) := hB.call (by decide)
    refine ⟨heff, (fun c hc ↦ by cases hc), fresh0 rfl, (fun q hq ↦ by cases hq), hy.bounds (t := []) rfl rfl hB',
      fun a h ↦ (hy.cov' (B := h76) (t := []) (t' := []) rfl rfl hB hB' (by decide) (by decide) (by decide) noWin h).imp_right .inl,
      ⟨⟨hB', h36, h30, hdf2⟩, h31, hext⟩, hw2, h0, fun hne ↦ ?_⟩
    obtain ⟨-, -, h⟩ := hres.resolve_left fun h ↦ hne h.1
    rw [hd] at h
    unfold slotBs
    rw [ite_eq_left h0]
    exact h

end

end

end ProverAsm.Witness.X64.FromCommitted.Head
