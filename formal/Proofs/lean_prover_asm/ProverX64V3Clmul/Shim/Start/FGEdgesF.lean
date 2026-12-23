module

public import ProverX64V3Clmul.Shim.Start.FGKit
public import ProverX64V3Clmul.Shim.Start.FGChecks

/-!
# `start`'s phase F: the edges between its cuts

- `dropt_head4`, `dropt_l91`: after `insert`'s `None` dropped, the next run's records, or none;
- `pushed_hint`: a hint pushed, the run's next record;
- `l91_errMap`: arm sizes left over, `BAD_INPUT`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- A ghost tested against `0` through `x & x`. -/
theorem and_self_eq0 [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    env.vars j = BitVec.ofNat 64 0 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq]

theorem and_self_ne0 [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).not.eval env = b) :
    env.vars j = BitVec.ofNat 64 0 ↔ b = false := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq, Bool.not_eq_false']

/-- **After `insert`'s `None` dropped, a record left**: the lists' loop's head. -/
theorem dropt_head4 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c dropt (PDropt c) g s) {s1 : MachineState}
    (hm : Match (dropt.envAt c.k g s.data) wDropt.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 60) (.var 60)) (.lit 0)).not).eval
      (dropt.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + head4.i)) :
    AtS c head4 (PHead4 c) (gOf σDropt0_head4 (dropt.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hR, h60, hlead, hF⟩ := hA.p
  have henv : (dropt.envAt c.k g s.data).vars = g := rfl
  have hg : ∀ j, gOf σDropt0_head4 (dropt.envAt c.k g s.data) j = g j := fun j ↦ by
    show (sv σDropt0_head4 j).eval _ = g j
    unfold sv σDropt0_head4
    by_cases h60' : j = 60
    · subst h60'; rfl
    by_cases h61 : j = 61
    · subst h61; rfl
    by_cases h31 : j = 31
    · subst h31; rfl
    rw [lookup_none (by simp; omega)]
    rfl
  have hne60 : g 60 ≠ BitVec.ofNat 64 0 := fun he ↦ by
    have := (and_self_ne0 hc).mp he
    cases this
  have hne : rest ≠ [] := fun he ↦ hne60 (by
    apply BitVec.eq_of_toNat_eq
    rw [h60, he]
    rfl)
  obtain ⟨i, hrest, h61⟩ := hR.1
  have hi : i < c.A.hints.length := by
    by_contra hc'
    exact hne (by rw [hrest]; exact List.drop_eq_nil_of_le (by omega))
  have hk1 : Kept c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hok, hlim, hcv⟩ := ckDropt0_head4
  refine edge_step h rfl hA hF.base hm hpc (B := head4) (P' := PHead4 c)
    (σs := σDropt0_head4) (p := 6) hok hlim hcv
    (rec_fresh6 h rfl rfl rfl (by rw [hg]; exact hA.fixed.base_eq) (by rw [hg]; exact hA.fixed.regs .rdi)
      (by rw [hg]; exact hA.fixed.regs .rdx) hk1 hi (by rw [hg]; exact h61))
    (fun q hq ↦ ?_) (fun q hq ↦ by simp [head4, mk] at hq) fun hb1 hsame ↦ ?_
  · simp only [head4, mk, List.mem_singleton] at hq
    subst hq
    show gOf σDropt0_head4 (dropt.envAt c.k g s.data) 61 =
      (head4.envAt c.k (gOf σDropt0_head4 (dropt.envAt c.k g s.data)) s1.data).base 6 +
        BitVec.ofInt 64 0
    rw [Env.base_eq (n := 88) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · have hg' : gOf σDropt0_head4 (dropt.envAt c.k g s.data) = g := funext hg
    rw [hg']
    exact ⟨o, names, prog, m, lists, arms, rest, hlead, hF.of_dmem (dmem_nil hsame) hb1, hR, hne, h60⟩

/-- **After `insert`'s `None` dropped, no record left**: `l91`. -/
theorem dropt_l91 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c dropt (PDropt c) g s) {s1 : MachineState}
    (hm : Match (dropt.envAt c.k g s.data) wDropt.S1 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 60) (.var 60)) (.lit 0)).not).eval
      (dropt.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + l91.i)) :
    AtS c l91 (PL91 c) (gOf σDropt1_l91 (dropt.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hR, h60, hlead, hF⟩ := hA.p
  have henv : (dropt.envAt c.k g s.data).vars = g := rfl
  have h0 : g 60 = BitVec.ofNat 64 0 := (and_self_ne0 hc).mpr rfl
  have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by rw [← h60, h0]; rfl)
  subst hnil
  rw [hintsAt_nil, pure_bind] at hlead
  obtain ⟨hok, hlim, hcv⟩ := ckDropt1_l91
  refine edge_step h rfl hA hF.base hm hpc (B := l91) (P' := PL91 c) (σs := σDropt1_l91)
    (p := 6) hok hlim hcv (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_
  refine ⟨o, names, prog, m, lists, arms, hlead, ?_⟩
  rw [gOf_lo' (by decide) henv]
  exact hF.of_dmem (dmem_nil hsame) hb1

/-- **A hint pushed, the run's next record**: back at `hint`. -/
theorem pushed_hint (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c pushed (PPushed c) g s) {s1 : MachineState}
    (hm : Match (pushed.envAt c.k g s.data) wPushed.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551528) (.var 73)) (.lit 0)).not).eval
      (pushed.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + hint.i)) :
    AtS c hint (PHint c) (gOf σPushed0_hint (pushed.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, acc, hR, hne, h60, h62, h77, hpos, hle, h72, h73,
    hlead, h74, h76, h75, h75a, hcap, hbody, hF⟩ := hA.p
  have henv : (pushed.envAt c.k g s.data).vars = g := rfl
  obtain ⟨i, hrest, h61⟩ := hR.1
  have h32 : c.A.hints.length < 2 ^ 32 := (area_ok h (j := 1) (by decide)).1
  have hlen : i + rest.length = c.A.hints.length := (rest_facts h hrest hne).1
  have hrl := runLen_le rest
  -- `acc.length < runLen rest`: RBP is not `88`.
  obtain ⟨a, ha⟩ : ∃ a, acc.length = a + 1 := ⟨acc.length - 1, by omega⟩
  have hlt : a + 1 < runLen rest := by
    have hne88 := cond_ne hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at hne88
    refine Nat.lt_of_le_of_ne (by omega) fun he ↦ hne88 ?_
    rw [h73, ha, show runLen rest - (a + 1 - 1) = 0 + 1 by omega]
    have := addNeg88 (k := 0) (by decide)
    simp only [BinOp.apply, low_W64, ext_W64] at this
    rw [this]
  have g72 : gOf σPushed0_hint (pushed.envAt c.k g s.data) 72 =
      g 61 + BitVec.ofNat 64 (88 * acc.length) := by
    rw [gOf_some rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (g 72) = _
    rw [h72, ha, show a + 1 - 1 = a by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have g73 : gOf σPushed0_hint (pushed.envAt c.k g s.data) 73 =
      BitVec.ofNat 64 (88 * (runLen rest - acc.length)) := by
    rw [gOf_some rfl]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (g 73) = _
    rw [h73, ha, show a + 1 - 1 = a by omega,
      show runLen rest - a = (runLen rest - (a + 1)) + 1 by omega]
    exact addNeg88 (lt64_88 (by omega))
  have hg : ∀ j, j ≠ 72 → j ≠ 73 → gOf σPushed0_hint (pushed.envAt c.k g s.data) j = g j :=
    fun j h1 h2 ↦ by
      show (sv σPushed0_hint j).eval _ = g j
      unfold sv σPushed0_hint
      by_cases h60' : j = 60
      · subst h60'; rfl
      by_cases h61' : j = 61
      · subst h61'; rfl
      by_cases h31 : j = 31
      · subst h31; rfl
      by_cases h62' : j = 62
      · subst h62'; rfl
      rw [lookup_none (by simp; omega)]
      rfl
  have hk1 : Kept c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hi : i + acc.length < c.A.hints.length := by omega
  obtain ⟨hok, hlim, hcv⟩ := ckPushed0_hint
  refine edge_step h rfl hA hF.base hm hpc (B := hint) (P' := PHint c) (σs := σPushed0_hint)
    (p := 6) hok hlim hcv
    (rec_fresh6 h rfl rfl rfl (by rw [hg 17 (by decide) (by decide)]; exact hA.fixed.base_eq)
      (by rw [hg 5 (by decide) (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hg 3 (by decide) (by decide)]; exact hA.fixed.regs .rdx) hk1 hi
      (by rw [g72, h61, ← BitVec.ofNat_add]; congr 1; ring))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hlo : lo (gOf σPushed0_hint (pushed.envAt c.k g s.data)) = lo g := gOf_lo' (by decide) henv
  refine ⟨o, names, prog, m, lists, arms, rest, acc, ?_, hne, ?_, ?_, ?_, by omega, g72.trans ?_,
    g73, hlead, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
  · rw [hg 61 (by decide) (by decide)]; exact hR
  · rw [hg 60 (by decide) (by decide)]; exact h60
  · rw [hg 62 (by decide) (by decide)]; exact h62
  · rw [hg 77 (by decide) (by decide)]; exact h77
  · rw [hg 61 (by decide) (by decide)]
  · rw [hg 74 (by decide) (by decide)]; exact h74
  · rw [hg 76 (by decide) (by decide)]; exact h76
  · rw [hg 75 (by decide) (by decide)]; exact h75
  · rw [hg 75 (by decide) (by decide)]; exact h75a
  · rw [hg 74 (by decide) (by decide), hg 75 (by decide) (by decide), dmem_nil hsame]; exact hbody
  · rw [hlo, hg 74 (by decide) (by decide), hg 75 (by decide) (by decide), dmem_nil hsame]
    exact hF.of_dmem (dmem_nil hsame) hb1

/-- **Arm sizes left over** at `l91`: `BAD_INPUT`, to `errMap`. -/
theorem l91_errMap (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c l91 (PL91 c) g s) {s1 : MachineState}
    (hm : Match (l91.envAt c.k g s.data) wL91.S0 s1.data)
    (hc : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)).not).eval
      (l91.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errMap.i)) :
    AtS c errMap (PErrMap c) (gOf σL910_errMap (l91.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, hlead, hF⟩ := hA.p
  have henv : (l91.envAt c.k g s.data).vars = g := rfl
  have hne43 : g 43 ≠ BitVec.ofNat 64 0 := fun he ↦ by
    have := (and_self_ne0 hc).mp he
    cases this
  have harms : arms ≠ [] := fun he ↦ hne43 (by
    apply BitVec.eq_of_toNat_eq
    have := hF.arms.1
    rw [lo_lt (by decide)] at this
    rw [this, he]
    rfl)
  have hfail : restF c.hd c.ct names prog (m, arms) = fail badInput := by
    unfold restF
    simp only [ne_eq, harms, not_false_eq_true, ↓reduceIte]
    rfl
  rw [hfail] at hlead
  obtain ⟨hok, hlim, hcv⟩ := ckL910_errMap
  refine edge_step h rfl hA hF.base hm hpc (B := errMap) (P' := PErrMap c) (σs := σL910_errMap)
    (p := 6) hok hlim hcv (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_
  have hdm := dmem_nil hsame
  refine ⟨o, badInput, hlead, by rw [gOf_some rfl]; rfl, by decide, ?_, ?_⟩
  · rw [nameOpBlocks_gOf henv rfl rfl rfl rfl, hdm]
    simpa only [List.append_nil] using hb1
  · rw [hdm]
    exact hF.map.tableOk

end

end

end ProverX64V3Clmul.Shim.Start
