module

public import ProverX64V3Clmul.Shim.Start.Insert.S116

/-!
# The hint map's `insert`: the step at a group's end

`step116`, `S116`'s lemmas applied to the five leaves of `w116`.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt)

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **A group's end**: the slot, or the next group. -/
theorem step116 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c116 (P116 c) g st) : Goal k c 3 g st := by
  obtain ⟨hgb, n, ⟨h23, hnM, hnoE, hslot⟩, h22, hgrp⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c116.envAt k g st.data with henv
  have hv : env.vars = g := rfl
  set pos := c.t.probeAt c.hs n with hposd
  have hpl : pos ≤ c.M := probeAt_le c.t c.hs n
  have hgrpE : Grp c pos env.vars := hgrp
  have h21E : env.vars 21 = BitVec.ofNat 64 c.M := h21
  have h22E : (env.vars 22).toNat = pos := h22
  have h23E : (env.vars 23).toNat = 16 * n := h23
  have hemlt : (emMsk.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
  have hsplt : (spMsk.eval env).toNat < 2 ^ 16 := msk_lt _
  have ec2 : c2.eval env = !decide ((emMsk.eval env).toNat = 0) := by
    show (!(SBool.cmp .eq .W32 (.bin .and .W32 emMsk emMsk) (.lit 0)).eval env) = _
    rw [eval_zero16 hemlt]
  have ec3 : c3.eval env = decide ((spMsk.eval env).toNat = 0) := eval_zero16 hsplt
  have ec1 : c1.eval env = decide ((g 24).toNat = 1) := by
    show CmpOp.apply .eq .W64 (env.vars 24) (BitVec.ofNat 64 1) = _
    simp only [CmpOp.apply, low_W64, hv]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have hS1 : (g 24).toNat = 1 →
      c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some (g 25).toNat := fun h1 ↦ by
    rcases hslot with ⟨h0, -⟩ | ⟨-, hs⟩
    · omega
    · exact hs
  have hS0 : (g 24).toNat ≠ 1 → ∀ n' < n, c.t.firstSpecial (c.t.probeAt c.hs n') = none :=
    fun h1 ↦ by
      rcases hslot with ⟨-, hs⟩ | ⟨h0, -⟩
      · exact hs
      · exact absurd h0 h1
  -- The group's first special byte, when it has one, is the search's slot.
  have hfound : (spMsk.eval env).toNat ≠ 0 → (g 24).toNat ≠ 1 →
      c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some (slotS.eval env).toNat := fun hne h1 ↦ by
    obtain ⟨hfs, hb16⟩ := firstSpecial_ctz hgrpE hne
    have := slotFrom_at c.t c.hs hfs (c.M + 1) 0 (Nat.zero_le _) (by omega)
      (fun n' _ h' ↦ hS0 h1 n' h')
    rw [eval_slotS he h22E hpl h21E hb16]
    simpa only [Nat.mul_zero] using this
  have hslotle : (spMsk.eval env).toNat ≠ 0 → (slotS.eval env).toNat ≤ c.M := fun hne ↦ by
    obtain ⟨-, hb16⟩ := firstSpecial_ctz hgrpE hne
    rw [eval_slotS he h22E hpl h21E hb16]
    exact Nat.and_le_right
  have hlvl : 10 ≤ lvl c g := by unfold lvl; omega
  refine At2.walk hp hA w116_eq ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- A slot found before, an `EMPTY` byte here: the slot.
    have hc1 : c1.eval env = true := hc.2.1
    rw [ec1, decide_eq_true_iff] at hc1
    set g' := gOf σ116a env with hg'
    have hk : ∀ j, σ116a.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e34 : g' 34 = g 20 + g 25 := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 (g 20) (g 25) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok116a)
    refine .done _ (.inr ⟨4, g', ?_, by simp only [μ]; omega⟩)
    refine At2.edge' he cutOk116 cutOk149 rfl hA hm hpc ok116a rfl hg'.symm (fun q hq ↦ by cases hq)
      (win_none rfl) (win_one rfl ?_) (app_one (Or.inl rfl))
      (al149 (by rw [e34, hk 20 rfl, hk 25 rfl])) (fun q hq ↦ by simp [c149] at hq)
      ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl),
        by rw [hk 25 rfl]; exact hS1 hc1⟩
    rw [e34, h20]
    exact he.win_slot (Pos.slot_le (hS1 hc1))
  · -- A slot found before, no `EMPTY` byte: the next group.
    have hc1 : c1.eval env = true := hc.2.1
    rw [ec1, decide_eq_true_iff] at hc1
    have hc2 : c2.eval env = false := hc.1
    rw [ec2] at hc2
    have hnE := noEmpty hgrpE (by simpa using hc2)
    have hn1 := he.next_le hnoE hnE
    set g' := gOf σ116b env with hg'
    have hk : ∀ j, σ116b.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e22 : g' 22 = r8n.eval env := by rw [hg', gOf_given rfl]
    have e23 : (g' 23).toNat = 16 * (n + 1) := by rw [hg', gOf_given rfl]; exact eval_r9n he h23E hn1
    have e30 : g' 30 = g 20 + (r8n.eval env &&& g 21) := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 (g 20) (BinOp.apply .and .W64 (r8n.eval env) (g 21)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok116b)
    refine .done _ (.inr ⟨1, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk116 cutOk95 rfl hA hm hpc ok116b rfl hg'.symm (fun q hq ↦ by cases hq)
        (win_none rfl) (win_one rfl ?_) (app_one (Or.inl rfl))
        (al95 (by rw [e30, hk 20 rfl, hk 21 rfl, e22])) (fun q hq ↦ by simp [c95] at hq)
        (P95_next (hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl)) e23 hn1
          (noE_succ hnoE hnE) (.inr ⟨by rw [hg', gOf_given rfl]; rfl, by rw [hk 25 rfl]; exact hS1 hc1⟩)
          (by rw [e22]; exact eval_r8n he h23E h22E hn1))
      rw [e30, h20, h21]
      exact he.win_and _
    · simp only [μ, lvl, grpN]
      rw [e23, h23]
      omega
  · -- No slot before, no special byte: the next group, still no slot.
    have hc1 : c1.eval env = false := hc.2.1
    rw [ec1, decide_eq_false_iff_not] at hc1
    have hc3 : c3.eval env = true := hc.1
    rw [ec3, decide_eq_true_iff] at hc3
    have hnS := noSpecial hgrpE hc3
    have hnE : ∀ j < 16, c.t.ctrl (pos + j) ≠ ctrlEmpty := fun j hj he' ↦ by
      have := hnS j hj
      rw [he'] at this
      exact absurd this (by decide)
    have hn1 := he.next_le hnoE hnE
    set g' := gOf σ116c env with hg'
    have hk : ∀ j, σ116c.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e22 : g' 22 = r8n.eval env := by rw [hg', gOf_given rfl]
    have e23 : (g' 23).toNat = 16 * (n + 1) := by rw [hg', gOf_given rfl]; exact eval_r9n he h23E hn1
    have e30 : g' 30 = g 20 + (r8n.eval env &&& g 21) := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 (g 20) (BinOp.apply .and .W64 (r8n.eval env) (g 21)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok116c)
    have hslot' : SlotSt c (n + 1) g' := .inl ⟨by rw [hg', gOf_given rfl]; rfl, fun n' h' ↦ by
      rcases Nat.lt_or_ge n' n with h'' | h''
      · exact hS0 hc1 n' h''
      · rw [show n' = n by omega]; exact firstSpecial_none_of hnS⟩
    refine .done _ (.inr ⟨1, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk116 cutOk95 rfl hA hm hpc ok116c rfl hg'.symm (fun q hq ↦ by cases hq)
        (win_none rfl) (win_one rfl ?_) (app_one (Or.inl rfl))
        (al95 (by rw [e30, hk 20 rfl, hk 21 rfl, e22])) (fun q hq ↦ by simp [c95] at hq)
        (P95_next (hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl)) e23 hn1
          (noE_succ hnoE hnE) hslot' (by rw [e22]; exact eval_r8n he h23E h22E hn1))
      rw [e30, h20, h21]
      exact he.win_and _
    · simp only [μ, lvl, grpN]
      rw [e23, h23]
      omega
  · -- No slot before, a special byte and an `EMPTY` byte: the group's slot.
    have hc1 : c1.eval env = false := hc.2.2.1
    rw [ec1, decide_eq_false_iff_not] at hc1
    have hc3 : c3.eval env = false := hc.2.1
    rw [ec3, decide_eq_false_iff_not] at hc3
    set g' := gOf σ116d env with hg'
    have hk : ∀ j, σ116d.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e25 : g' 25 = slotS.eval env := by rw [hg', gOf_given rfl]
    have e34 : g' 34 = g 20 + slotS.eval env := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 (g 20) (slotS.eval env) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok116d)
    refine .done _ (.inr ⟨4, g', ?_, by simp only [μ]; omega⟩)
    refine At2.edge' he cutOk116 cutOk149 rfl hA hm hpc ok116d rfl hg'.symm (fun q hq ↦ by cases hq)
      (win_none rfl) (win_one rfl ?_) (app_one (Or.inl rfl))
      (al149 (by rw [e34, hk 20 rfl, e25])) (fun q hq ↦ by simp [c149] at hq)
      ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl),
        by rw [e25]; exact hfound hc3 hc1⟩
    rw [e34, h20]
    exact he.win_slot (hslotle hc3)
  · -- No slot before, a special byte, no `EMPTY` byte: the next group, the slot found.
    have hc1 : c1.eval env = false := hc.2.2.1
    rw [ec1, decide_eq_false_iff_not] at hc1
    have hc3 : c3.eval env = false := hc.2.1
    rw [ec3, decide_eq_false_iff_not] at hc3
    have hc2 : c2.eval env = false := hc.1
    rw [ec2] at hc2
    have hnE := noEmpty hgrpE (by simpa using hc2)
    have hn1 := he.next_le hnoE hnE
    set g' := gOf σ116e env with hg'
    have hk : ∀ j, σ116e.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e22 : g' 22 = r8n.eval env := by rw [hg', gOf_given rfl]
    have e23 : (g' 23).toNat = 16 * (n + 1) := by rw [hg', gOf_given rfl]; exact eval_r9n he h23E hn1
    have e25 : g' 25 = slotS.eval env := by rw [hg', gOf_given rfl]
    have e30 : g' 30 = g 20 + (r8n.eval env &&& g 21) := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .add .W64 (g 20) (BinOp.apply .and .W64 (r8n.eval env) (g 21)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok116e)
    refine .done _ (.inr ⟨1, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk116 cutOk95 rfl hA hm hpc ok116e rfl hg'.symm (fun q hq ↦ by cases hq)
        (win_none rfl) (win_one rfl ?_) (app_one (Or.inl rfl))
        (al95 (by rw [e30, hk 20 rfl, hk 21 rfl, e22])) (fun q hq ↦ by simp [c95] at hq)
        (P95_next (hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl)) e23 hn1
          (noE_succ hnoE hnE) (.inr ⟨by rw [hg', gOf_given rfl]; rfl, by rw [e25]; exact hfound hc3 hc1⟩)
          (by rw [e22]; exact eval_r8n he h23E h22E hn1))
      rw [e30, h20, h21]
      exact he.win_and _
    · simp only [μ, lvl, grpN]
      rw [e23, h23]
      omega

end

end ProverX64V3Clmul.Shim.Start.Insert
