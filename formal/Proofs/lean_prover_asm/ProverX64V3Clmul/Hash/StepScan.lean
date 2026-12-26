module

public import ProverX64V3Clmul.Hash.Leave

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the resize's scan

The steps from links' 33 (after the allocation), 42 (the scan's start), 54 (the scan's next
group) and 61 (a full bucket: its key's hash).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The steps -/

variable (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hp W he

omit hp W in
/-- The new table is not null. -/
theorem step33_null (hA : AtC k c 1 g st) (h24 : (g 24).toNat = 0) : False := by
  have hP : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) st.data 0 := hA.p
  have hN := hP.newt.blkN he
  have h1 := hN.le
  have h2 := Nat.mul_le_mul hN.e16 (Nat.le_add_left 1 (g 25).toNat)
  omega

omit hp W in
/-- No entry to copy. -/
theorem step33_done (hA : AtC k c 1 g st) {S1 : SState}
    (hm : Match ((node C 1).envAt k g st.data) S1 st'.data) (hpc : st'.pc = Host.addrOf (k + C.c131.i))
    (hok1 : eOk [] C.c33 C.c131 S1 [(0, (24, 32))] = true) (h23 : (g 23).toNat = 0) : End k c 1 g st st' := by
  have hP : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) st.data 0 := hA.p
  have hT := TT_pos
  have L : Leave k c 1 g st S1 st' [] _ [] 10 :=
    ⟨cut33, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
  have hcp := (hP.frame he hA.kept (L.fr he.ok rfl)).all he (by
    rw [done_zero, ← hP.base.items, h23]; rfl)
  refine L.go he.ok cut131 trivial trivial trivial trivial hcp ?_
  show 2 < 9 * TT
  omega

omit hp W in
/-- The scan. -/
theorem step33_scan (hA : AtC k c 1 g st) {S1 : SState}
    (hm : Match ((node C 1).envAt k g st.data) S1 st'.data) (hpc : st'.pc = Host.addrOf (k + C.c42.i))
    (hok2 : eOk [(21, v 21)] C.c33 C.c42 S1 [(0, (24, 32))] = true) (h23 : ¬(g 23).toNat = 0) : End k c 1 g st st' := by
  have hP : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) st.data 0 := hA.p
  have hT := TT_pos
  have L : Leave k c 1 g st S1 st' [(21, v 21)] _ [] 2 :=
    ⟨cut33, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
  have hit : c.t.items ≠ 0 := by rw [← hP.base.items]; exact h23
  have h0 := mask_ne_of_items he hit
  have hcp := hP.frame he hA.kept (L.fr he.ok rfl)
  refine L.go he.ok cut42 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero rfl, trivial⟩
    ⟨align16 ?_, trivial⟩ (show P42 c _ _ from ⟨hcp, hit⟩) ?_
  · show Win c st'.data (g 21) 16
    rw [hP.base.ctrl]
    exact win_ctrl0 (win_oldBlk he (L.kept he.ok) h0) (old_blkN he h0)
  · show (g 21).toNat % 16 = 0
    rw [hP.base.ctrl]; exact he.tab.align
  · show 8 * TT < 9 * TT
    omega

/-- **After `fallible_with_capacity`** (links' 33): the new table is not null; no entry to copy, or
the scan. -/
theorem step33 (hA : AtC k c 1 g st) : Goal k c 1 g st := by
  obtain ⟨S0, S1, hw, hok1, hok2⟩ := W.w33
  exact At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ =>
      (step33_null he hA (of_decide_eq_true (tst64.symm.trans hc.1))).elim,
    fun st' ⟨hm, hc, hpc⟩ => step33_done he hA hm hpc hok1 (of_decide_eq_true (tst64.symm.trans hc.1)),
    fun st' ⟨hm, hc, hpc⟩ => step33_scan he hA hm hpc hok2 (of_decide_eq_false (tst64.symm.trans hc.1)), trivial⟩

/-- **The scan's start** (links' 42). -/
theorem step42 (hA : AtC k c 2 g st) : Goal k c 2 g st := by
  have hP : P42 c g st.data := hA.p
  have h0 := mask_ne_of_items he hP.items
  have hT := TT_ge (g 23)
  have hold := (hP.cp.newt.old h0).1
  have hb5 : ((node C 2).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 0 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hP.cp.base.ctrl
  have hbits := msk_ctrl (env := (node C 2).envAt k g st.data) hb5 hold (by omega)
  have hb : ∀ q < 16, (UnOp.apply .not .W32 ((msk 5).eval ((node C 2).envAt k g st.data))).toNat.testBit q =
      decide (c.t.Full (0 + q)) := fun q hq => by
    rw [not32_testBit hq, hbits q]
    unfold RawTable.Full
    simp only [hq, decide_true, Bool.true_and]
    by_cases h : (c.t.ctrl (0 + q)).toNat < 0x80
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  have hsc := Scan.start (c := c) (r11' := g 23) (r10' := g 21) hP.cp.base.items hP.cp.base.ctrl hb
  obtain ⟨S0, hw, hok1, hok2⟩ := W.w42
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hnz : ¬_ := of_decide_eq_false (tst16.symm.trans (not_cond hc.1))
    have L : Leave k c 2 g st S0 st' C.σ42_61 _ [(21, 16)] 4 :=
      ⟨cut42, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    obtain ⟨hL, hcp⟩ := hsc.toL hnz (hP.cp.frame he hA.kept (L.fr he.ok rfl))
    refine to61 he L rfl rfl rfl rfl ⟨hcp, hL⟩ ?_
    show (g 23).toNat * 2 ^ 70 + 2 ^ 65 + 1 < 8 * TT
    omega
  · have hz : _ = _ := of_decide_eq_true (tst16.symm.trans (not_cond hc.1))
    have L : Leave k c 2 g st S0 st' Copy.σ42_54 _ [(21, 16)] 3 :=
      ⟨cut42, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    obtain ⟨hg, hs⟩ := hsc.fin hz
    have hcp := (hP.cp.frame he hA.kept (L.fr he.ok rfl)).gap (nx' := (BitVec.ofNat 64 0).toNat + 16)
      (Nat.zero_le _) hg
    refine to54 he L rfl ⟨hcp, hs, ?_⟩ ?_
    · show 0 < (g 23).toNat
      rw [hP.cp.base.items]; exact Nat.pos_of_ne_zero hP.items
    · show (g 23).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (BitVec.ofNat 64 0).toNat) < 8 * TT
      omega

/-- **The scan's next group** (links' 54). -/
theorem step54 (hA : AtC k c 3 g st) : Goal k c 3 g st := by
  have hP : P54 c g st.data := hA.p
  have h0 := mask_ne_of_items he (hP.scan.items hP.left)
  have hle := left_le he.rep hP.scan.left hP.left
  have hsz := (old_blkN he h0).sz
  have hold := (hP.cp.newt.old h0).1
  have hb5 : ((node C 3).envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 ((g 27).toNat + 16) := by
    rw [base16 (hA.m.aliases (v 30) 5 (-16) rfl)]
    show g 30 + _ = _
    rw [hP.scan.r10, ← addr_add, ofNat_self]
  have hbits := msk_ctrl (env := (node C 3).envAt k g st.data) hb5 hold (by omega)
  have hM := msk_lt (env := (node C 3).envAt k g st.data) 5
  have h27 : (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27)).toNat = (g 27).toNat + 16 := by
    rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide)]; omega), toNat_lt64 (by decide), Nat.add_comm]
  have h30 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 30) =
      c.ctrl + BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27) := by
    rw [add64, add64, hP.scan.r10, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm c.ctrl]
  obtain ⟨S0, hw, hok1, hok2⟩ := W.w54
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the group all special
    have hall : ∀ q < 16, ¬c.t.Full ((g 27).toNat + 16 + q) := fun q hq hf => by
      have h1 := (eval_not16_zero (env := (node C 3).envAt k g st.data) 5).1 hc.1 q hq
      have h2 := hbits q
      rw [msk_testBit, testBit7_iff, decide_eq_true h1] at h2
      unfold RawTable.Full at hf
      simp only [hq, decide_true, Bool.true_and, Bool.true_eq, decide_eq_true_eq] at h2
      omega
    have L : Leave k c 3 g st S0 st' Copy.σ54_54 _ [(31, 16)] 3 :=
      ⟨cut54, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
    have hbz : ∀ q < 16, (g 28).toNat.testBit q = false := fun q hq => by
      rw [hP.scan.bits q hq]; simp [show ¬16 ≤ q by omega]
    have hsc := hP.scan.next (bp' := g 28) hle h27 h30 fun q hq => by rw [hbz q hq]; simp [hall q hq]
    obtain ⟨hg, hs⟩ := hsc.fin (low_zero hbz)
    have hcp := (hP.cp.frame he hA.kept (L.fr he.ok rfl)).gap
      (nx' := (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27)).toNat + 16) (by rw [h27]; omega)
      fun i h1 h2 => hg i (by rw [h27]; exact h1) h2
    refine to54 he L rfl ⟨hcp, hs, hP.left⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 27)).toNat) <
      (g 29).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (g 27).toNat)
    rw [h27]
    omega
  · -- a full bucket in the group
    have hb : ∀ q < 16, (BinOp.apply .merge .W16 ((msk 5).eval ((node C 3).envAt k g st.data))
        (BinOp.apply .xor .W16 ((msk 5).eval ((node C 3).envAt k g st.data))
          (BitVec.ofNat 64 18446744073709551615))).toNat.testBit q =
        decide (c.t.Full ((g 27).toNat + 16 + q)) := fun q hq => by
      rw [merge_not_testBit hM, hbits q]
      unfold RawTable.Full
      by_cases h : (c.t.ctrl ((g 27).toNat + 16 + q)).toNat < 0x80 <;> simp [hq, h]
      omega
    have hex : ∃ q < 16, c.t.Full ((g 27).toNat + 16 + q) := by
      refine Classical.byContradiction fun hno => ?_
      have := (eval_not16_zero (env := (node C 3).envAt k g st.data) 5).2 fun q hq => by
        have h2 := hbits q
        rw [msk_testBit, testBit7_iff] at h2
        simp only [hq, decide_true, Bool.true_and] at h2
        refine of_decide_eq_true (h2.trans (decide_eq_true ?_))
        refine Classical.byContradiction fun hlt => hno ⟨q, hq, ?_⟩
        unfold RawTable.Full
        omega
      exact absurd (this.symm.trans hc.1) (by decide)
    obtain ⟨q, hq, hf⟩ := hex
    have hnz := low_ne hq (by rw [hb q hq]; exact decide_eq_true hf)
    have L : Leave k c 3 g st S0 st' C.σ54_61 _ [(31, 16)] 4 :=
      ⟨cut54, hA, hm, hpc, hok2, fun a h => no_win rfl h, fun a h => h⟩
    obtain ⟨hL, hcp⟩ := (hP.scan.next hle h27 h30 hb).toL hnz (by
      rw [h27]; exact hP.cp.frame he hA.kept (L.fr he.ok rfl))
    refine to61 he L rfl rfl rfl rfl ⟨hcp, hL⟩ ?_
    show (g 29).toNat * 2 ^ 70 + 2 ^ 65 + 1 < (g 29).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (g 27).toNat)
    omega

/-- **A full bucket left in the group** (links' 61): its key's hash and the new table's first group. -/
theorem step61 (hA : AtC k c 4 g st) : Goal k c 4 g st := by
  have hP : P61 c g st.data := hA.p
  obtain ⟨hf, hle, h16, -, h0, hl⟩ := hP.scan.bucket he
  have hsz := (old_blkN he h0).sz
  have hNn := hP.cp.newt.blkN he
  have hbk : (BinOp.apply .add .W64 (g 27) (UnOp.apply .ctz .W32 (g 28))).toNat = (g 27).toNat + low1 (g 28) := by
    rw [add64, ctz32]
    exact scanB_toNat (by omega)
  have hb5 : ((node C 4).envAt k g st.data).base 5 =
      HashTable.bucketAt c.ctrl C.esz ((g 27).toNat + low1 (g 28)) := by
    refine base_of_end (hA.m.aliases (C.keyA (v 27) (v 28)) 5 C.esz look_hd) ?_
    rw [keyA_eval he.ok (by show (g 27).toNat + low1 (g 28) < _; omega)]
    show HashTable.bucketAt (g 21) _ _ + _ = _
    rw [hP.cp.base.ctrl]
    rfl
  have hhash := he.ok.hashE ((node C 4).envAt k g st.data) _ _
    (by rw [hb5]; exact (hP.cp.newt.old h0).2 _ hle hf)
  obtain ⟨S0, hw, hok1⟩ := W.w61
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have L : Leave k c 4 g st S0 st' C.σ61_73 _ [(31, C.ksz)] 5 :=
    ⟨cut61, hA, hm, hpc, hok1, fun a h => no_win rfl h, fun a h => h⟩
  have hcp := hP.cp.frame he hA.kept (L.fr he.ok rfl)
  rw [← hbk] at hcp hf hle hhash
  have hP' : P73 c (gN k C 4 C.σ61_73 g st.data) st'.data := by
    refine ⟨hcp, hP.scan, ⟨hbk, hf, hle, hhash⟩, ?_⟩
    show (BinOp.apply .and .W64 (g 25) (C.hashS.eval ((node C 4).envAt k g st.data))).toNat = _
    rw [and64, BitVec.toNat_and, Nat.land_comm]
    rfl
  have hpm : (gN k C 4 C.σ61_73 g st.data 34).toNat ≤ (g 25).toNat := by
    rw [hP'.pos]; exact Nat.and_le_right
  refine L.go he.ok cut73 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨alias_zero rfl, trivial⟩ trivial hP' ?_
  · show Win c st'.data (BinOp.apply .add .W64 (g 24) (gN k C 4 C.σ61_73 g st.data 34)) 16
    rw [add64, ← ofNat_self (gN k C 4 C.σ61_73 g st.data 34)]
    exact win_ctrl (hcp.newt.win he) hNn (by decide) (by omega)
  · show (g 29).toNat * 2 ^ 70 + 2 ^ 65 < (g 29).toNat * 2 ^ 70 + 2 ^ 65 + 1
    omega

end

end ProverX64V3Clmul.Hash
