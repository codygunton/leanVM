module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.ProbeVals

/-!
# `next` (x86-64): the probe's groups

- `ProbeP.next`: into the next group. `at_absent`, `at_group`: the two edges out of a group whose matches are done.
- `s_group` (`8`), `s_group0` (`9`): a group, its matches or none.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty bucketAt)
open ProverX64V3Clmul.Pool.Fixups (byteV)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {g g' : Nat → BitVec 64} {s : String} {n : Nat}

omit [Kraken.Labels] in
theorem HitsP.hits (h : HitsP c g s n) : Hits c.h.t (c.h.t.probeAt (strFoldHash s) n) s (g 44).toNat := ⟨h.left, h.sub, h.done⟩

/-- The table is smaller than its block. -/
theorem St.small {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
    {tm : String → Option Nat} (h : St c cur d hn vn ctrl t tm) : t.mask < 2 ^ 60 := by
  by_cases h0 : t.mask = 0
  · omega
  · have := (h.blk h0).2.1.le
    have := ctrl.isLt
    omega

omit [Kraken.Labels] in
theorem ProbeP.keep (h : ProbeP c g s n) (hk : ∀ j < 42, g' j = g j) (h47 : g' 47 = g 47) : ProbeP c g' s n :=
  ⟨(hk _ (by decide)).trans h.g36, (hk _ (by decide)).trans h.g38, (hk _ (by decide)).trans h.g39, by rw [hk _ (by decide)]; exact h.pos,
    (hk _ (by decide)).trans h.g41, h47.trans h.g47, h.nlt, h.noEmpty, h.noKey⟩

omit [Kraken.Labels] in
/-- **Into the next group.** -/
theorem ProbeP.next (h : ProbeP c g s n) (hr : c.h.t.Rep strFoldHash (nameMap c.names)) (hd : NoDeleted c.h.t) (hlt : c.h.t.mask < 2 ^ 64)
    (hk : NoKey c.h.t (c.h.t.probeAt (strFoldHash s) n) s)
    (hE : ∀ q < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + q) ≠ ctrlEmpty) (e36 : g' 36 = g 36) (e38 : g' 38 = g 38)
    (e39 : g' 39 = g 39) (e47 : g' 47 = g 47)
    (e40 : g' 40 = BitVec.ofNat 64 16 + (g 41 + BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n)))
    (e41 : g' 41 = BitVec.ofNat 64 16 + g 41) : ProbeP c g' s (n + 1) := by
  have hE' : ∀ n' < n + 1, ∀ j < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n' + j) ≠ ctrlEmpty := fun n' hn' ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn' with h' | rfl
    · exact h.noEmpty n' h'
    · exact hE
  refine ⟨e36.trans h.g36, e38.trans h.g38, e39.trans h.g39, ?_, ?_, e47.trans h.g47, probe_more hr hd hE', hE', fun n' hn' ↦ ?_⟩
  · rw [e40, h.g41]
    exact pos_next hlt
  · rw [e41, h.g41, ← BitVec.ofNat_add, show 16 + 16 * n = 16 * (n + 1) by omega]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hn' with h' | rfl
    · exact h.noKey n' h'
    · exact hk

omit [Kraken.Labels] in
theorem grpW_next {n : Nat} (hn : n < 2 ^ 60) (h : g 41 = BitVec.ofNat 64 (16 * n)) (hn' : n + 1 < 2 ^ 60)
    (h' : g' 41 = BitVec.ofNat 64 (16 * (n + 1))) : grpW g' + 2 ^ 20 = grpW g := by
  unfold grpW
  rw [h, h', toNat_of_ofNat rfl (by omega), toNat_of_ofNat rfl (by omega), Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]
  omega

end

section
variable {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem μ_absent : μ 13 g' d' < μ 8 g d ∧ μ 13 g' d' < μ 9 g d ∧ μ 13 g' d' < μ 10 g d ∧ μ 13 g' d' < μ 11 g d := by
  unfold μ; simp only [T]; omega

theorem μ_group (h : grpW g' + 2 ^ 20 = grpW g) : μ 8 g' d' < μ 8 g d ∧ μ 8 g' d' < μ 10 g d ∧ μ 8 g' d' < μ 11 g d := by
  unfold μ; simp only [T]; omega

theorem μ_hits (h : grpW g' = grpW g) : μ 10 g' d' < μ 8 g d := by
  unfold μ; simp only [T]; omega

theorem μ_match (h : grpW g' = grpW g) (hl : (g' 44).toNat < (g 44).toNat) (hl' : (g 44).toNat < 2 ^ 16) :
    μ 10 g' d' < μ 10 g d ∧ μ 10 g' d' < μ 11 g d := by
  unfold μ; simp only [T]; omega

theorem μ_found : μ 12 g' d' < μ 11 g d := by
  unfold μ; simp only [T]; omega

theorem μ_cmp (h : grpW g' = grpW g) (hl : g' 44 = g 44) : μ 11 g' d' < μ 10 g d := by
  unfold μ; simp only [T, h, hl]; omega

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {s : String} {n : Nat}

/-- **The key is not in the table**: `absent`. -/
theorem at_absent (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + absent.i)) (hok : edgeOk2 [] A absent 7 S lim0 = true)
    (hn : HName c cur g st.data s) (hP : ProbeP c g s n) (hk : NoKey c.h.t (c.h.t.probeAt (strFoldHash s) n) s)
    (hE : ¬ ∀ q < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + q) ≠ ctrlEmpty) :
    ∃ g', c.x.At k cur (node 13) (fact c cur 13) g' st' := by
  have hn' := hn.leaf hA hrs hm (edgeOk2_within hok) (g' := gOf [] (A.envAt k g st.data)) fun j _ ↦ rfl
  have hr := (NC.st he).rep
  have hE : ∃ j < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + j) = ctrlEmpty := Classical.byContradiction fun h ↦
    hE fun q hq he ↦ h ⟨q, hq, he⟩
  exact ⟨_, step0 (B := absent) (P' := fact c cur 13) he rfl (by decide) rfl rfl hA hm hpc hok hn'.1.base.bg hn'.1.held.own
    ⟨s, hn', hP.g36, probe_absent hr hP.noKey hk hE⟩⟩

/-- **The next group**, the masked position of this one the value of `p`. -/
theorem at_group (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + group.i)) {p : Sym}
    (hok : edgeOk2 (σNextGroup p) A group 7 S lim0 = true) (h0 : c.h.t.mask ≠ 0)
    (hp : p.eval (A.envAt k g st.data) = BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n))
    (hn : HName c cur g st.data s) (hP : ProbeP c g s n) (hk : NoKey c.h.t (c.h.t.probeAt (strFoldHash s) n) s)
    (hE : ∀ q < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + q) ≠ ctrlEmpty) :
    ∃ g', c.x.At k cur (node 8) (fact c cur 8) g' st' ∧ grpW g' + 2 ^ 20 = grpW g := by
  have hσ : ∀ j < 40, gOf (σNextGroup p) (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_lt (m := 40) (by simp [σNextGroup]) hj _
  have hn' := hn.leaf hA hrs hm (edgeOk2_within hok) (g' := gOf (σNextGroup p) (A.envAt k g st.data)) fun j hj ↦ hσ j (by omega)
  have hst := NC.st he
  have hst' := hn'.1.st he
  have hlt := hst.maskLt
  have ep : (Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 41) p)).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 16 + (g 41 + BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n)) := by
    simp only [Sym.eval, hp, BinOp.apply, low_W64, ext_W64]
    rfl
  have e41 : gOf (σNextGroup p) (A.envAt k g st.data) 41 = BitVec.ofNat 64 16 + g 41 := by
    show BinOp.apply .add .W64 _ _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hP' := hP.next (g' := gOf (σNextGroup p) (A.envAt k g st.data)) hst.rep hst.noDel hlt hk hE (hσ _ (by decide)) (hσ _ (by decide))
    (hσ _ (by decide)) rfl ep e41
  have e60 : gOf (σNextGroup p) (A.envAt k g st.data) 60 = c.h.ctrl + BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) (n + 1)) := by
    show (groupAt (.var 38) (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 41) p)) (.var 39)).eval (A.envAt k g st.data) = _
    rw [group_eval (E := A.envAt k g st.data) (a := .var 38) (m := .var 39) hP.g38 ep hP.g39 hlt, hP.g41, pos_next hlt]
  obtain ⟨w1, w2, w3⟩ := grp_win hst' h0 (c.h.t.probeAt_le (strFoldHash s) (n + 1)) (B := group) (r := 7) (by decide)
  have hsm := hst.small
  refine ⟨_, step1 (B := group) (P' := fact c cur 8) he rfl (by decide) rfl (al := [(groupS, 7, 0)]) rfl hA hm hpc hok hn'.1.base.bg
    hn'.1.held.own (by decide) (e60 ▸ w1) (e60 ▸ w2) (e60 ▸ w3) (fun q hq ↦ ?_) ⟨s, n + 1, hn', hP', h0⟩,
    grpW_next (n := n) (by have := hP.nlt; omega) hP.g41 (by have := hP'.nlt; omega) hP'.g41⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [base7 (B := group) (gh := 60) (n := 16) (tl := []) rfl]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- **The group's bytes** at the cut's window. -/
theorem group_bytes [Kraken.Labels] {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
    {tm : String → Option Nat} (hst : St c cur d hn vn ctrl t tm) {E : Env} (hd : E.mem0 = d) {r pos : Nat}
    (hb : E.base r = ctrl + BitVec.ofNat 64 pos) (hpos : pos ≤ t.mask) :
    ∀ q < 16, byteV E [.load r 0 8, .load r 8 8] q = (t.ctrl (pos + q)).toNat := fun q hq ↦ by
  rw [byteV_grp hq, hb, hd, addr_add, hst.tbl.ctrlBytes _ (by unfold HashTable.ctrlLen; omega)]
  rfl

/-- The window's place, from the cut's alias. -/
theorem alias_of (hA : c.x.At k cur A P g st) {x : Sym} {o : Int} (h : A.S.aliases.lookup x = some (7, o)) :
    x.eval (A.envAt k g st.data) = (A.envAt k g st.data).base 7 + BitVec.ofInt 64 o := hA.at2.m.aliases x 7 o h

/-- **A group** (`8`). -/
theorem s_group (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 8) (fact c cur 8) g st) : Goal rt k c cur 8 g st := by
  replace hA : c.x.At k cur group (fact c cur 8) g st := hA
  obtain ⟨s, n, hn, hP, h0⟩ := hA.at2.p
  have hst := hn.1.st he
  have hlt := hst.maskLt
  have hpos := c.h.t.probeAt_le (strFoldHash s) n
  have h7 : (group.envAt k g st.data).base 7 = c.h.ctrl + BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n) := by
    have h1 := alias_of hA (x := groupS) (o := 0) (by decide)
    have h2 := group_eval (E := group.envAt k g st.data) (a := .var 38) (p := .var 40) (m := .var 39) hP.g38 rfl hP.g39 hlt
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at h1
    rw [← h1, show groupS.eval (group.envAt k g st.data) = _ from h2]
    exact congrArg (fun x ↦ c.h.ctrl + BitVec.ofNat 64 x) hP.pos
  have hby := group_bytes hst (E := group.envAt k g st.data) rfl h7 hpos
  have hH := hit_bits (s := s) hby hP.g47
  have hZ : (isZ32 (hitT (.load 7 0 8) (.load 7 8 8))).eval (group.envAt k g st.data) =
    decide (((hitT (.load 7 0 8) (.load 7 8 8)).eval (group.envAt k g st.data)).toNat = 0) := isZ32_eval hH.lt
  have hEm := empty_bits (E := group.envAt k g st.data) hby
  have hpv : (Sym.bin .and .W64 (.var 40) (.var 39)).eval (group.envAt k g st.data) = BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n) := by
    show BinOp.apply .and .W64 (g 40) (g 39) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hP.g39, and_mask_eq hlt, hP.pos]
  refine hA.walk hp vGroup ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz := of_decide_eq_true (hZ.symm.trans hc.2.1)
    rw [hz] at hH
    have hE := hc.1
    simp only at hE
    rw [eval_not, Bool.not_eq_true', ← Bool.not_eq_true, hEm] at hE
    obtain ⟨g', h⟩ := at_absent (mA := [(60, 16)]) he hA rfl hm hpc ok_group.1 hn hP (hH.noKey hst.rep hpos) hE
    exact Goal.to (j' := 13) h μ_absent.1
  · have hz := of_decide_eq_true (hZ.symm.trans hc.2.1)
    rw [hz] at hH
    have hE := hc.1
    simp only at hE
    rw [eval_not, Bool.not_eq_false', hEm] at hE
    obtain ⟨g', h, hw⟩ := at_group (mA := [(60, 16)]) he hA rfl hm hpc ok_group.2.1 h0 hpv hn hP (hH.noKey hst.rep hpos) hE
    exact Goal.to (j' := 8) h (μ_group hw).1
  · have hz := of_decide_eq_false (hZ.symm.trans hc.1)
    have hn' := hn.leaf hA (mA := [(60, 16)]) rfl hm (edgeOk2_within ok_group.2.2)
      (g' := gOf σHits (group.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 42) (by decide) (by omega) _
    have hst' := hn'.1.st he
    obtain ⟨-, hIm, hIf⟩ := hH.low hst.rep hpos hz
    have hme := match_eval (E := group.envAt k g st.data) (mask := c.h.t.mask) hpv
      (m := hitT (.load 7 0 8) (.load 7 8 8)) (R := ((hitT (.load 7 0 8) (.load 7 8 8)).eval (group.envAt k g st.data)).toNat)
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hP.g39 hlt
    have hbe := bucket_eval hme hP.g38
    obtain ⟨hbm, hN, -⟩ := hst'.blk h0
    have hw := hN.bk_in (k := 0) (n := 24) hIm (by decide)
    rw [BitVec.add_zero] at hw
    have e61 : gOf σHits (group.envAt k g st.data) 61 = bucketAt c.h.ctrl 24 _ := hbe.2
    have hpc : st'.pc = Host.addrOf (k + hits.i) := hpc
    refine Goal.to (j' := 10) (step1 (B := hits) (P' := fact c cur 10) he rfl (by decide) rfl (al := [(bucketEndS, 7, 24)]) rfl hA hm hpc
      ok_group.2.2 hn'.1.base.bg hn'.1.held.own (by decide) (e61 ▸ win_blk hbm hw (by decide))
      (e61 ▸ Within.mapped hw (hst'.held.own _ hbm).1) (e61 ▸ Within.noWrap hw (hst'.held.own _ hbm).2.1) (fun q hq ↦ ?_)
      ⟨s, n, hn', hP.keep (fun j hj ↦ gOf_lt (m := 42) (by decide) hj _) rfl, h0, hpv, fun j hj ↦ ?_, hH.lt, hz, hH.sub, hH.done⟩)
      (μ_hits rfl)
    · obtain rfl := List.mem_singleton.mp hq
      rw [base7 (B := hits) (gh := 61) (n := 24) (tl := []) rfl, e61]
      exact hbe.1
    · rw [← hby j hj, byteV_two hj]
      by_cases h8 : j < 8
      · rw [show j / 8 = 0 by omega, ite_eq_left h8]; rfl
      · rw [show j / 8 = 1 by omega, ite_eq_right h8]; rfl

/-- **The empty table's group** (`9`): all `EMPTY`. -/
theorem s_group0 (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 9) (fact c cur 9) g st) : Goal rt k c cur 9 g st := by
  replace hA : c.x.At k cur group0 (fact c cur 9) g st := hA
  obtain ⟨s, n, hn, hP, h0⟩ := hA.at2.p
  have hst := hn.1.st he
  have hlt := hst.maskLt
  have hpos := c.h.t.probeAt_le (strFoldHash s) n
  have hp0 : c.h.t.probeAt (strFoldHash s) n = 0 := by omega
  have hce := (hst.rep.empty h0).2.2
  have h7 : (group0.envAt k g st.data).base 7 = c.h.ctrl + BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n) := by
    have h1 := alias_of hA (x := groupS) (o := 0) (by decide)
    have h2 := group_eval (E := group0.envAt k g st.data) (a := .var 38) (p := .var 40) (m := .var 39) hP.g38 rfl hP.g39 hlt
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at h1
    rw [← h1, show groupS.eval (group0.envAt k g st.data) = _ from h2]
    exact congrArg (fun x ↦ c.h.ctrl + BitVec.ofNat 64 x) hP.pos
  have hby := group_bytes hst (E := group0.envAt k g st.data) rfl h7 hpos
  have hH := hit_bits (s := s) hby hP.g47
  have hz : ((hitT (.load 7 0 8) (.load 7 8 8)).eval (group0.envAt k g st.data)).toNat = 0 := Nat.eq_of_testBit_eq fun b ↦ by
    rw [Nat.zero_testBit]
    refine Bool.eq_false_iff.mpr fun h ↦ ?_
    obtain ⟨h1, h2⟩ := hH.sub b h
    rw [hp0, hce _ (by omega)] at h2
    have := h2_full s
    rw [← h2] at this
    exact absurd this (by decide)
  have hZ : (isZ32 (hitT (.load 7 0 8) (.load 7 8 8))).eval (group0.envAt k g st.data) = true := by
    rw [isZ32_eval hH.lt, hz]; rfl
  have hEm := empty_bits (E := group0.envAt k g st.data) hby
  have hEE : ¬ ∀ q < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + q) ≠ ctrlEmpty := fun h ↦
    h 0 (by decide) (hce _ (by omega))
  refine hA.walk hp vGroup0 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · rw [hz] at hH
    obtain ⟨g', h⟩ := at_absent (mA := [(60, 16)]) he hA rfl hm hpc ok_group0 hn hP (hH.noKey hst.rep hpos) hEE
    exact Goal.to (j' := 13) h μ_absent.2.1
  · have hE := hc.1
    simp only at hE
    rw [eval_not, Bool.not_eq_false', hEm] at hE
    exact absurd hE hEE
  · exact absurd (hZ.symm.trans hc.1) (by decide)

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
