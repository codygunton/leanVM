module

public import ProverX64V3Clmul.Shim.StartK.FGKit
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase F: after `vec_with::<RHint>` (`vw4`)

`vw4`'s three leaves: `ALLOC_FAILED` to `errMap`; the run's count `0` calling `insert` at once,
dead (the run has a record); the run's `Vec` copied to `328(%rsp)`, the run's loop's head `hint`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

section
variable [Host] {c : SC}

/-- **`vw4`'s `ALLOC_FAILED`**: the status `4` from the result's bytes, to `errMap`. -/
theorem vw4_errMap (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vw4 (PVw4 c) g s) {s1 : MachineState}
    (hm : Match (vw4.envAt c.k g s.data) wVw4.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vw4.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errMap.i)) :
    AtS c errMap (PErrMap c) (gOf σVw40_errMap (vw4.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hR, hne, h68, h60, h62, hres⟩ := hA.p
  have henv : (vw4.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 = BitVec.ofNat 64 18446744073709551615 := cond_eqT hc
  -- The `Vec` branch has the count in `69`, fewer than `2 ^ 32`.
  obtain ⟨hby, hlead, hF⟩ : BytesAt s.data.dmem (c.base + BitVec.ofNat 64 24 + 8#64) [4, 0, 0, 0] ∧
      Leads (start c.hd c.ct) o (fail allocFailed) ∧ FCore c (lo g) s.data names prog m lists arms [] := by
    rcases hres with ⟨-, hby, hlead, hF⟩ | ⟨he, -⟩
    · exact ⟨hby, hlead, hF⟩
    · exfalso
      obtain ⟨i, hrest, -⟩ := hR.1
      have h32 : c.A.hints.length < 2 ^ 32 := (area_ok h (j := 1) (by decide)).1
      have hlen : rest.length ≤ c.A.hints.length := by rw [hrest, List.length_drop]; omega
      have hrl := runLen_le rest
      have hx : (g 68).toNat = 18446744073709551615 := by
        rw [← he, h69, BitVec.toNat_ofNat]
      have : (18446744073709551615 : Nat) < 2 ^ 32 := by
        rw [← hx, h68]
        exact Nat.lt_of_le_of_lt hrl (Nat.lt_of_le_of_lt hlen h32)
      exact absurd this (by decide)
  obtain ⟨hok, hlim, hcv⟩ := ckVw40_errMap
  refine edge_step h rfl hA hF.base hm hpc (B := errMap) (P' := PErrMap c) (σs := σVw40_errMap)
    (p := 6) (lim := []) hok hlim hcv (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  have hdm := dmem_nil hsame
  have h70 : (g 70).toNat = ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 :=
    (frame_word (A := vw4) rfl hA (X := 24) (j := 70) (by decide)).symm
  have hst : ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 32) 8 % 2 ^ 32 = 4 := by
    refine status_alloc ?_
    rw [show c.base + BitVec.ofNat 64 32 = c.base + BitVec.ofNat 64 24 + 8#64 by
      simp only [ProverAsm.Model.End.Repr.addr_add]]
    exact hby
  refine ⟨o, allocFailed, hlead, ?_, by decide, ?_, ?_⟩
  · rw [gOf_some rfl]
    show (Sym.bytesOf (g 70) 0 4).toNat = 4
    rw [bytesOf04, h70, hst]
  · rw [nameOpBlocks_gOf henv rfl rfl rfl rfl, hdm]
    simpa only [List.append_nil] using hb1
  · rw [hdm]
    exact hF.map.tableOk

/-- **`vw4`'s call of `insert` with no hint decoded**: dead, the run has a record. -/
theorem vw4_dead {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c vw4 (PVw4 c) g s)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 68) (.var 68)) (.lit 0)).eval
      (vw4.envAt c.k g s.data) = true) : False := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hR, hne, h68, -⟩ := hA.p
  have henv : (vw4.envAt c.k g s.data).vars = g := rfl
  have h0 : g 68 = BitVec.ofNat 64 0 := by
    have := cond_eqT hc
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, henv] at this
    exact this
  obtain ⟨first, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := runLen_pos (first := first) (tl := tl)
  rw [h0] at h68
  simp at h68
  omega

/-- The words `hint4` lacks: the list's pointer and length. -/
theorem hint_copyWords : ∀ w ∈ hint.words, w ∉ hint4.words →
    w = slotW 336 (.var 75) ∨ w = slotW 344 (.var 76) := by
  decide

/-- **`vw4`'s run's `Vec`**: copied to `328(%rsp)`, the run's loop's head `hint` with no hint
decoded. -/
theorem vw4_hint (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c vw4 (PVw4 c) g s) {s1 : MachineState}
    (hm : Match (vw4.envAt c.k g s.data) wVw4.S2 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vw4.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + hint.i)) :
    AtS c hint (PHint c) (gOf σVw42_hint (vw4.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hR, hne, h68, h60, h62, hres⟩ := hA.p
  have henv : (vw4.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 ≠ BitVec.ofNat 64 18446744073709551615 := cond_neF hc
  obtain ⟨he69, h71, h70, h70a, hcap, hlead, hF⟩ : g 69 = g 68 ∧ g 71 = 0#64 ∧ g 70 ≠ 0#64 ∧
      (g 70).toNat % 8 = 0 ∧ 40 * (g 68).toNat + 8 ≤ 2 ^ 63 ∧
      Leads (start c.hd c.ct) o (listAt names m (pcOf (rest.getD 0 [])) []
        (rest.take (runLen rest)) (rest.drop (runLen rest)) arms >>= restF c.hd c.ct names prog) ∧
      FCore c (lo g) s.data names prog m lists arms [(g 70, 40 * (g 68).toNat)] := by
    rcases hres with ⟨he, -⟩ | hr
    · exact absurd he h69
    · exact hr
  obtain ⟨i, hrest, h61⟩ := hR.1
  have h32 : c.A.hints.length < 2 ^ 32 := (area_ok h (j := 1) (by decide)).1
  have hlen : rest.length ≤ c.A.hints.length := by rw [hrest, List.length_drop]; omega
  have hrl := runLen_le rest
  have hpos : 0 < runLen rest := by
    obtain ⟨first, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact runLen_pos
  have hi : i < c.A.hints.length := by
    by_contra hc'
    exact hne (by rw [hrest]; exact List.drop_eq_nil_of_le (by omega))
  -- The ghosts after the edge.
  have g88 : gOf σVw42_hint (vw4.envAt c.k g s.data) 77 = BitVec.ofNat 64 (88 * runLen rest) ∧
      gOf σVw42_hint (vw4.envAt c.k g s.data) 73 = BitVec.ofNat 64 (88 * runLen rest) := by
    have e : (Sym.bin .mul .W64 (.var 68) (.lit 88)).eval (vw4.envAt c.k g s.data) =
        BitVec.ofNat 64 (88 * runLen rest) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, h68, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 88 < 2 ^ 64 by decide), Nat.mul_comm]
    exact ⟨by rw [gOf_some rfl]; exact e, by rw [gOf_some rfl]; exact e⟩
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h72 : gOf σVw42_hint (vw4.envAt c.k g s.data) 72 = BitVec.ofNat 64 (c.pH + 88 * i) := by
    show g 61 = _
    exact h61
  obtain ⟨hok, hlim, hcv⟩ := ckVw42_hint
  have hA4 := edge_step h rfl hA hF.base hm hpc (B := hint4) (P' := PHint c) (σs := σVw42_hint)
    (p := 6) hok hlim hcv
    (rec_fresh6 h rfl rfl rfl (by rw [gOf_none rfl, henv]; exact hA.fixed.base_eq)
      (by rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdi)
      (by rw [gOf_none rfl, henv]; exact hA.fixed.regs .rdx) hk1 hi h72)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    fun hb1 hsame ↦ ?_
  · -- The two words of the copy, from its bytes.
    have hb0 : (hint4.envAt c.k (gOf σVw42_hint (vw4.envAt c.k g s.data)) s1.data).base 0 = c.base :=
      Env.base_eq (base0 rfl hA4.fixed s1.data _)
    obtain ⟨hlo, hhi⟩ := copy12_of_match hm (base0 rfl hA.fixed s.data _) (by decide) cpVw42
    refine hA4.reshape (ws := hint.words) (al := hint.aliases) (fun w hw j hj ↦ ?_)
      (fun _ hq ↦ (List.not_mem_nil hq).elim) hA4.p
    by_cases hw4 : w ∈ hint4.words
    · exact hA4.m.known w hw4 j hj
    · rcases hint_copyWords w hw hw4 with rfl | rfl
      · show s1.data.dmem.get? ((hint4.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (344 + j)) = _
        rw [hb0]
        exact hlo j hj
      · show s1.data.dmem.get? ((hint4.envAt c.k _ s1.data).base 0 + BitVec.ofNat 64 (352 + j)) = _
        rw [hb0]
        exact hhi j hj
  · -- `hint`'s facts.
    have hlo' : lo (gOf σVw42_hint (vw4.envAt c.k g s.data)) = lo g := gOf_lo' (by decide) henv
    obtain ⟨hF1, -⟩ := FCore.edge h rfl hA.fixed hlim (by decide) (by decide) hF
      (hR.lists_pos hne) hsame hb1
    have hcap' : (g 68).toNat ≠ 0 := by omega
    have hblk : listBlocks s1.data.dmem (g 69).toNat (g 70).toNat 0 = [(g 70, 40 * (g 68).toNat)] := by
      unfold listBlocks ProverAsm.Model.End.arrayBlocks vecBlock
      rw [he69, ite_eq_right hcap']
      simp
    refine ⟨o, names, prog, m, lists, arms, rest, [], ?_, hne, ?_, ?_, g88.1, hpos, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · show RecsAt c prog m (g 61) rest lists
      exact hR
    · show (g 60).toNat = _
      exact h60
    · show g 62 = _
      exact h62
    · show g 61 = g 61 + BitVec.ofNat 64 (88 * 0)
      simp
    · rw [g88.2]
      simp
    · simpa only [List.length_nil, List.drop_zero] using hlead
    · show (g 69).toNat = _
      rw [he69, h68]
    · show (g 71).toNat = _
      rw [h71]
      rfl
    · show g 70 ≠ 0#64
      exact h70
    · show (g 70).toNat % 8 = 0
      exact h70a
    · rw [← h68]; exact hcap
    · show ProverAsm.Model.End.Repr.VecBody s1.data.dmem 40 8 (ProverAsm.Model.End.Repr.RHintAt s1.data.dmem) (g 69).toNat (g 70).toNat []
      refine ⟨Nat.zero_le _, ?_, fun h0 ↦ h70 (BitVec.eq_of_toNat_eq (by simpa using h0)), h70a,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      rw [he69]
      generalize hN : (2 : Nat) ^ 63 = N at hcap
      omega
    · rw [hlo']
      show FCore c (lo g) s1.data names prog m lists arms
        (listBlocks s1.data.dmem (g 69).toNat (g 70).toNat [].length)
      rw [List.length_nil, hblk]
      exact hF1

end

end

end ProverX64V3Clmul.Shim.StartK
