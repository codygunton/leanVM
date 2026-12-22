module

public import ProverX64V3Clmul.Hash.Step
public import ProverX64V3Clmul.Hash.WalksCopy

/-!
# The links' `reserve_rehash`, x86v3clmul: the scan of the old table's groups

- `step54`: at the scan's next group (`.LBB275_6`), the group all special bytes: the group after;
  else its lowest full bucket (61).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteFoldClosure02 (code)

public section

variable [Kraken.Labels] {c : Ctx}

/-- The scan's group base from R10: `R10 + 16` is the next group's. -/
theorem base_next {b g30 g27 ctrl : BitVec 64} (h : g30 = b + BitVec.ofInt 64 (-16))
    (h30 : g30 = ctrl + g27) : b = ctrl + BitVec.ofNat 64 (g27.toNat + 16) := by
  rw [← addr_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h30, h,
    show BitVec.ofInt 64 (-16) = BitVec.ofNat 64 18446744073709551600 from rfl]
  generalize b = x
  bv_omega

/-- The old table is not the empty one while entries are left. -/
theorem mask_ne_of_left (he : Entry c) {r p : Nat} (h : r + (done c.t p).length = c.t.items)
    (h0 : 0 < r) : c.t.mask ≠ 0 := fun hm => by
  have := (he.rep.empty hm).1
  omega

/-- The old table's control bytes do not wrap. -/
theorem ctrl_noWrap (he : Entry c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem) (hm0 : c.t.mask ≠ 0) :
    c.ctrl.toNat + c.t.mask + 17 ≤ 2 ^ 64 :=
  (blkOf_toNat (win_oldBlk he hk hm0).noWrap).2.2

/-- **The facts at the scan's group**, at R8 + 16 (`P54` and the group's mask's bits). -/
theorem scan_group (he : Entry c) {g : Nat → BitVec 64} {d : MachineData} (hP : P54 c g d)
    (hk : Kept c.m0.dmem d.dmem) {env : Env} (hmem : env.mem0 = d.dmem)
    (hb : env.base 5 = c.ctrl + BitVec.ofNat 64 (gn g 27 + 16)) :
    c.t.mask ≠ 0 ∧ gn g 27 + 16 ≤ c.t.mask ∧ c.ctrl.toNat + c.t.mask + 17 ≤ 2 ^ 64 ∧
      ∀ q, ((msk 5).eval env).toNat.testBit q =
        (decide (q < 16) && decide (0x80 ≤ (c.t.ctrl (gn g 27 + 16 + q)).toNat)) := by
  have hm0 := mask_ne_of_left he hP.scan.r11 hP.left
  have hr8 := left_le he.rep hP.scan.r11 hP.left
  have hold := (hP.cp.newt.old hm0).1
  rw [← hmem] at hold
  exact ⟨hm0, hr8, ctrl_noWrap he hk hm0, msk_ctrl hb hold (by omega)⟩

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **The scan's next group** (`.LBB275_6`, 54). -/
theorem step54 (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 3) c54 (P54 c) g st) : Goal k c 3 g st := by
  have hP := hA.p
  have hs := he.rep.shape
  have h30 : g 30 = g 31 + BitVec.ofInt 64 (-16) := hA.m.aliases (.var 30) 5 (-16) rfl
  have hb5 := base_next h30 hP.scan.g30
  obtain ⟨hm0, hr8, hnw, hbits⟩ := scan_group he hP hA.kept (env := c54.envAt k g st.data) rfl hb5
  have hr8' : (BitVec.ofNat 64 16 + g 27).toNat = gn g 27 + 16 := by
    rw [toNat_add_of (by rw [BitVec.toNat_ofNat]; unfold gn at hr8; omega), BitVec.toNat_ofNat]
    unfold gn; omega
  have hspec : ∀ q < 16, (0x80 ≤ (c.t.ctrl (gn g 27 + 16 + q)).toNat ↔ ¬ c.t.Full (gn g 27 + 16 + q)) :=
    fun q _ => by unfold RawTable.Full; omega
  refine At2.walk hp hA w54 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the group all special: the group after
    have hall : ∀ q < 16, ¬ c.t.Full (gn g 27 + 16 + q) := fun q hq => by
      have := (eval_not16_zero (env := c54.envAt k g st.data) 5).1 hc.1 q hq
      have hb := hbits q
      rw [msk_testBit, testBit7_iff] at hb
      simp only [hq, decide_true, Bool.true_and] at hb
      exact (hspec q hq).1 (of_decide_eq_true (hb.symm.trans (decide_eq_true this)))
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf w54_mem
    have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hkeep : ∀ j, j ∉ [27, 30, 31] → gOf σ54_0 (c54.envAt k g st.data) j = g j :=
      fun j hj => gOf_keys rfl hj
    have hkn : ∀ j, j ∉ [27, 30, 31] → gn (gOf σ54_0 (c54.envAt k g st.data)) j = gn g j :=
      fun j hj => by unfold gn; rw [hkeep j hj]
    have g27 : gOf σ54_0 (c54.envAt k g st.data) 27 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27) := rfl
    have g30 : gOf σ54_0 (c54.envAt k g st.data) 30 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 30) := rfl
    have g31 : gOf σ54_0 (c54.envAt k g st.data) 31 =
        BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 30)) (BitVec.ofNat 64 16) := rfl
    have n27 : gn (gOf σ54_0 (c54.envAt k g st.data)) 27 = gn g 27 + 16 := by
      unfold gn; rw [g27]; simp only [BinOp.apply, low_W64, ext_W64]; exact hr8'
    have hcur := cur_gap c.t (mk g) hall
    have hdone := done_gap' c.t hall
    have hP' : P54 c (gOf σ54_0 (c54.envAt k g st.data)) st'.data := by
      refine ⟨⟨hP.cp.base.keep (hkeep 21 (by decide))
          (hkeep 22 (by decide)) (hkeep 23 (by decide))
          hm.df, hP.cp.newt.keep (hkeep 24 (by decide))
          (hkeep 25 (by decide)) (hkeep 26 (by decide))
          hdm, ?_⟩, ⟨?_, ?_, le_rfl, ?_, fun q hq => ?_, ?_⟩, ?_⟩
      · rw [hdm, hkeep 24 (by decide), n27]
        simp only [Hash.mk, gn, hkeep 25 (by decide)]
        rw [hcur]; exact hP.cp.tab
      · rw [n27]; have := hP.scan.r8al; omega
      · rw [n27]; exact hr8
      · rw [g30, g27, hP.scan.g30]
        simp only [BinOp.apply, low_W64, ext_W64]
        ac_rfl
      · rw [hkn 28 (by decide), hP.scan.bits q hq]
        simp [show ¬ 16 ≤ q by omega]
      · rw [hkn 29 (by decide), n27, hdone]; exact hP.scan.r11
      · rw [hkn 29 (by decide)]; exact hP.left
    have hr8n := left_le he.rep hP'.scan.r11 hP'.left
    rw [n27] at hr8n
    have h31 : gOf σ54_0 (c54.envAt k g st.data) 31 = c.ctrl + BitVec.ofNat 64 (gn g 27 + 32) := by
      rw [g31, hP.scan.g30, ← ofNat_gn g 27]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← addr_add c.ctrl (gn g 27) 32]
      generalize BitVec.ofNat 64 (gn g 27) = x
      rw [BitVec.add_comm (BitVec.ofNat 64 16) (c.ctrl + x), BitVec.add_assoc (c.ctrl + x)]
      rfl
    refine .done _ (.inr ⟨3, _, At2.edge (A := c54) (B := c54) rfl rfl rfl hA hm hpc ok54_0
      (fun q hq => by cases hq) (fun a ha => ?_) (winB_of rfl fun q hq => ?_) (app1 rfl)
      (fun q hq => ?_) (fun q hq => ?_) hP', ?_⟩)
    · show InRange (nblk _).1 (nblk _).2 a
      rw [nblk_keep (hkeep 24 (by decide))
        (hkeep 25 (by decide))]
      exact ha
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [h31]
      exact Win.ctrl (win_oldBlk he hk hm0) (by decide) (by omega)
    · simp only [c54, List.mem_singleton] at hq
      subst hq
      exact alias_lit rfl rfl
    · simp only [c54, alignFact, List.mem_singleton] at hq
      subst hq
      refine align16 ?_
      show (gOf σ54_0 (c54.envAt k g st.data) 31).toNat % 16 = 0
      rw [h31, toNat_add_ofNat _ _ (by omega)]
      have := he.tab.align
      have := hP.scan.r8al
      omega
    · show gn (gOf σ54_0 (c54.envAt k g st.data)) 29 * 2 ^ 70 + 2 ^ 66 +
        (2 ^ 64 - gn (gOf σ54_0 (c54.envAt k g st.data)) 27) < gn g 29 * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - gn g 27)
      rw [n27, hkn 29 (by decide)]
      have : gn g 27 + 16 < 2 ^ 64 := by omega
      unfold gn at this
      generalize (2 : Nat) ^ 70 = X at *
      generalize (2 : Nat) ^ 66 = Y at *
      generalize (2 : Nat) ^ 64 = Z at *
      omega
  · -- a full bucket in the group: its lowest
    have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf w54_mem
    have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hkeep : ∀ j, j ∉ [27, 30, 28, 31] → gOf σ54_1 (c54.envAt k g st.data) j = g j :=
      fun j hj => gOf_keys rfl hj
    have hkn : ∀ j, j ∉ [27, 30, 28, 31] → gn (gOf σ54_1 (c54.envAt k g st.data)) j = gn g j :=
      fun j hj => by unfold gn; rw [hkeep j hj]
    have g27 : gOf σ54_1 (c54.envAt k g st.data) 27 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27) := rfl
    have n27 : gn (gOf σ54_1 (c54.envAt k g st.data)) 27 = gn g 27 + 16 := by
      unfold gn; rw [g27]; simp only [BinOp.apply, low_W64, ext_W64]; exact hr8'
    have hML := msk_lt (env := c54.envAt k g st.data) 5
    have hVb : ∀ q, (gn (gOf σ54_1 (c54.envAt k g st.data)) 28).testBit q =
        (decide (q < 16) && decide (c.t.Full (gn g 27 + 16 + q))) := fun q => by
      show (BinOp.apply .merge .W16 ((msk 5).eval _) (BinOp.apply .xor .W16 ((msk 5).eval _)
        (BitVec.ofNat 64 18446744073709551615))).toNat.testBit q = _
      rw [merge_not_testBit hML, hbits]
      by_cases hq : q < 16
      · simp only [hq, decide_true, Bool.true_and]
        by_cases hf : c.t.Full (gn g 27 + 16 + q)
        · simp [hf, show ¬ 128 ≤ (c.t.ctrl (gn g 27 + 16 + q)).toNat from fun h => (hspec q hq).1 h hf]
        · simp [hf, show 128 ≤ (c.t.ctrl (gn g 27 + 16 + q)).toNat from (hspec q hq).2 hf]
      · simp [hq]
    have hex : ∃ q < 16, c.t.Full (gn g 27 + 16 + q) := by
      refine Classical.byContradiction fun hno => ?_
      have := (eval_not16_zero (env := c54.envAt k g st.data) 5).2 fun q hq => by
        have hb := hbits q
        rw [msk_testBit, testBit7_iff] at hb
        simp only [hq, decide_true, Bool.true_and] at hb
        exact of_decide_eq_true (hb.trans (decide_eq_true ((hspec q hq).2 fun hf => hno ⟨q, hq, hf⟩)))
      exact absurd (this.symm.trans hc.1) (by decide)
    have hnz : gn (gOf σ54_1 (c54.envAt k g st.data)) 28 % 2 ^ 16 ≠ 0 := by
      obtain ⟨q, hq, hf⟩ := hex
      intro h0
      have h2 := Nat.testBit_mod_two_pow (gn (gOf σ54_1 (c54.envAt k g st.data)) 28) 16 q
      rw [h0, Nat.zero_testBit, hVb q] at h2
      simp [hq, hf] at h2
    obtain ⟨hb1, hb0, hb16⟩ := ctz16 hnz
    rw [hVb] at hb1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1
    set b := ((gOf σ54_1 (c54.envAt k g st.data) 28).setWidth 32).ctz.toNat with hbdef
    have hgap : ∀ q < b, ¬ c.t.Full (gn g 27 + 16 + q) := fun q hq hf => by
      have := hb0 q hq
      rw [hVb] at this
      simp [show q < 16 by omega, hf] at this
    have hnx : nxOf (gOf σ54_1 (c54.envAt k g st.data)) = gn g 27 + 16 + b := by
      unfold nxOf; rw [n27]
    have hnxle : gn g 27 + 16 + b ≤ c.t.mask :=
      full_le_mask hs (by have := hP.scan.r8al; omega) hr8 hb16 hb1.2
    have hP' : P61 c (gOf σ54_1 (c54.envAt k g st.data)) st'.data := by
      refine ⟨⟨hP.cp.base.keep (hkeep 21 (by decide)) (hkeep 22 (by decide)) (hkeep 23 (by decide))
          hm.df, hP.cp.newt.keep (hkeep 24 (by decide)) (hkeep 25 (by decide)) (hkeep 26 (by decide))
          hdm, ?_⟩, ⟨0, ?_, ?_, by decide, ?_, fun q hq => ?_, ?_⟩, hnz, ?_⟩
      · rw [hdm, hkeep 24 (by decide), hnx]
        simp only [Hash.mk, gn, hkeep 25 (by decide)]
        rw [cur_gap c.t _ hgap]; exact hP.cp.tab
      · rw [n27]; have := hP.scan.r8al; omega
      · rw [n27]; exact hr8
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 30) = c.ctrl + gOf σ54_1 _ 27
        rw [g27, hP.scan.g30]
        simp only [BinOp.apply, low_W64, ext_W64]
        ac_rfl
      · rw [hVb, n27]; simp [hq]
      · rw [hkn 29 (by decide), n27, Nat.add_zero]; exact hP.scan.r11
      · rw [hkn 29 (by decide)]; exact hP.left
    have h31 : gOf σ54_1 (c54.envAt k g st.data) 31 =
        c.ctrl - BitVec.ofNat 64 (32 * (gn g 27 + 16 + b + 1)) := by
      refine (bucket_of_shl (n := gn g 27 + 16 + b) ?_).trans ?_
      · show (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27))
          (UnOp.apply .ctz .W32 (gOf σ54_1 (c54.envAt k g st.data) 28))).toNat = _
        have hctz : (UnOp.apply .ctz .W32 (gOf σ54_1 (c54.envAt k g st.data) 28)).toNat = b := by
          show (((gOf σ54_1 (c54.envAt k g st.data) 28).setWidth 32).ctz.setWidth 64).toNat = b
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [toNat_add_of (by rw [hctz]; omega), hctz, hr8']
      · show g 21 - _ = _
        rw [hP.cp.base.g21]
    refine .done _ (.inr ⟨4, _, At2.edge (A := c54) (B := c61) rfl rfl rfl hA hm hpc ok54_1
      (fun q hq => by cases hq) (fun a ha => ?_) (winB_of rfl fun q hq => ?_) (app1 rfl)
      (fun q hq => ?_) (fun q hq => by cases hq) hP', ?_⟩)
    · show InRange (nblk _).1 (nblk _).2 a
      rw [nblk_keep (hkeep 24 (by decide)) (hkeep 25 (by decide))]
      exact ha
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [h31]
      have := Win.bucket (win_oldBlk he hk hm0) hnxle (o := 0) (n := 4) (by decide) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · simp only [c61, List.mem_singleton] at hq
      subst hq
      exact alias_lit rfl rfl
    · show gn (gOf σ54_1 (c54.envAt k g st.data)) 29 * 2 ^ 70 + 2 ^ 65 + 1 <
        gn g 29 * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - gn g 27)
      rw [hkn 29 (by decide)]
      have : gn g 27 < 2 ^ 64 := (g 27).isLt
      generalize gn g 29 * 2 ^ 70 = X at *
      rw [show (2 : Nat) ^ 66 = 2 ^ 65 + 2 ^ 65 from by rw [Nat.pow_succ]; omega]
      generalize (2 : Nat) ^ 65 = Y at *
      omega

end

end ProverX64V3Clmul.Hash
