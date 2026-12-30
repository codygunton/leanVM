module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Head

/-!
# `next` (x86-64): the iterator's steps

- `PhA.num`: the state before the insert, as the contract's `NumAt`.
- `s_front` (`1`): the current list's next hint, or its end. `s_outer` (`2`): the lists' end, where `next` returns `None`, or
  the next list. `s_list` (`3`): the next list's hints.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {g : Nat → BitVec 64} {m : MachineData}

/-- The state in memory as the contract's. -/
theorem St.num {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat}
    (h : St c cur d hn vn ctrl t (nameMap vn)) : NumAt c.N d c.a ⟨hn, ctrl, t⟩ vn c.printing :=
  ⟨h.vec.1, h.vec.2.1, h.vec.2.2, h.tbl, h.rep, h.flag, h.noDel⟩

theorem Held.blocksIn {d : DataMem} (h : Held c cur d) : BlocksIn d cur := fun b hb ↦
  ⟨(h.pos b hb).1, (h.pos b hb).2.1, (h.own b hb).1, (h.own b hb).2.1, (h.pos b hb).2.2⟩

/-- A list's facts. -/
theorem list_facts (he : c.Entry) {i : Nat} (hi : i < c.ls.length) : c.hp i ≠ 0#64 ∧ NoWrap (c.hp i) (40 * lenOf c.ls i) ∧
    WordAt c.m0.dmem (listAddr c.e i) 8 (c.hp i).toNat ∧ WordAt c.m0.dmem (listAddr c.e i + 8#64) 8 (lenOf c.ls i) ∧
    ReadsIn c.R (listAddr c.e i) 32 ∧ NoWrap (listAddr c.e i) 32 ∧ ReadsIn c.R (c.hp i) (40 * lenOf c.ls i) := by
  have h1 := he.lists.2.2.2 i hi
  have h2 := he.hints i hi
  have hl : lenOf c.ls i = c.ls[i].1.length := by
    unfold lenOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hl]
  refine ⟨h1.2.1, h1.2.2.2.1, h1.1, h1.2.2.1, h2.2, ?_, h2.1⟩
  have hn := he.lists.2.1
  rw [he.lists.1] at hn
  have h0 := he.lists.2.2.1
  unfold NoWrap at *
  unfold listAddr
  have hpos : 0 < c.e.lists.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st : MachineState}

/-- **The current list's hints** (`1`). -/
theorem s_front (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 1) (fact c cur 1) g st) : Goal rt k c cur 1 g st := by
  replace hA : c.x.At k cur front (fact c cur 1) g st := hA
  obtain ⟨hph, i, j, hf⟩ := hA.at2.p
  have hi : i - 1 < c.ls.length := by have := hf.i1; have := hf.ihi; have := hf.hi; omega
  obtain ⟨h0, hnw, -, -, -, -, hrd⟩ := list_facts he hi
  have hcmp : ((Sym.var 25).eval (front.envAt k g st.data) = (Sym.var 26).eval (front.envAt k g st.data)) ↔
      j = lenOf c.ls (i - 1) := by
    show g 25 = g 26 ↔ _
    rw [hf.g25, hf.g26]
    exact hintAddr_eq_iff hnw h0 hf.jle
  refine hA.walk hp wFront ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a hint
    have hc := hc.1
    simp only at hc
    rw [eval_not, eval_cmpEq, Bool.not_eq_true', decide_eq_false_iff_not, hcmp] at hc
    have hj : j < lenOf c.ls (i - 1) := Nat.lt_of_le_of_ne hf.jle hc
    have hb := hph.base.bg.gOf (σ := σHint) (by decide) (env := front.envAt k g st.data) rfl
    have hph' := hph.leaf hA (mA := []) rfl hm (edgeOk2_within ok_front.1) hb
    have e29 : gOf σHint (front.envAt k g st.data) 29 = hintAddr c.hp (i - 1) j := hf.g25
    have e30 : gOf σHint (front.envAt k g st.data) 30 = hintAddr c.hp (i - 1) (j + 1) := by
      show Sym.eval _ frontNextT = _
      unfold frontNextT
      simp only [Sym.eval]
      rw [eval_cmpEq, decide_eq_false (fun h ↦ hc (hcmp.mp h))]
      simp only [Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
      exact (congrArg (· + 40#64) hf.g25).trans hintAddr_succ
    have hrd' : ReadsIn c.R (hintAddr c.hp (i - 1) j) 40 := fun o ho ↦ by
      unfold hintAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hrd _ (by omega)
    have hnw' : NoWrap (hintAddr c.hp (i - 1) j) 40 := by
      unfold NoWrap at *
      rw [toNat_hintAddr hnw hj]
      omega
    obtain ⟨x, hx⟩ : ∃ x, (c.ls.getD (i - 1) ([], 0)).1[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    have hpc : st'.pc = Host.addrOf (k + hint.i) := hpc
    refine Goal.to (j' := 4) (step1 (B := hint) (P' := fact c cur 4) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_front.1 hb hph'.held.own (by decide)
      (e29 ▸ win_read he hrd' hnw' (by decide) (by decide) (by decide)) (e29 ▸ mapped_read he (hph'.reads he) hrd') (e29 ▸ hnw')
      (fun q hq ↦ by cases hq) ⟨hph', i, j, x, hf.i1, hf.ihi, hf.hi, hj, hx, hf.g26, hf.g27, hf.g28, e29, e30, ?_⟩) μ_hint
    rw [← hf.rem, rem_some hx]
  · -- no more
    have hc := hc.1
    simp only at hc
    rw [eval_not, eval_cmpEq, Bool.not_eq_false', decide_eq_true_eq] at hc
    have hb := hph.base.bg.gOf (σ := [(72, frontNextT)]) (by decide) (env := front.envAt k g st.data) rfl
    have hph' := hph.leaf hA (mA := []) rfl hm (edgeOk2_within ok_front.2) hb
    have e72 : gOf [(72, frontNextT)] (front.envAt k g st.data) 72 = 0#64 := by
      show Sym.eval _ frontNextT = _
      unfold frontNextT
      simp only [Sym.eval]
      rw [eval_cmpEq, decide_eq_true hc]
      rfl
    have hpc : st'.pc = Host.addrOf (k + outer.i) := hpc
    refine Goal.to (j' := 2) (step0 (B := outer) (P' := fact c cur 2) he rfl (by decide) rfl rfl hA hm hpc ok_front.2 hb hph'.held.own
      ⟨hph', i, hf.ihi, hf.hi, hf.g27, hf.g28, e72, ?_⟩) (μ_end rfl)
    rw [← rem_some_len, ← hcmp.mp hc]
    exact hf.rem

/-- **The lists** (`2`): `None` at their end. -/
theorem s_outer (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 2) (fact c cur 2) g st) : Goal rt k c cur 2 g st := by
  replace hA : c.x.At k cur outer (fact c cur 2) g st := hA
  obtain ⟨hph, i, hf⟩ := hA.at2.p
  have hn := he.lists.1
  have hi : i ≤ c.e.n := by have := hf.ihi; have := hf.hi; omega
  have hhi : c.p.hi ≤ c.e.n := by have := hf.hi; omega
  -- the lists' end
  have hret : ∀ st' : MachineState, i = c.p.hi → Match (outer.envAt k g st.data) wOuter.S0 st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval (outer.envAt k g st.data)) → Ret c cur st' := by
    intro st' hihi hm hpc
    obtain ⟨h1, h2, h3⟩ := hA.exit hm hpc (lim := lim0) ret_outer.1
    have hph' := hph.leaf hA (mA := []) rfl hm ret_outer.2.1 hph.base.bg
    have hrem : c.rem = [] := by rw [← hf.rem, hihi]; exact rem_none_hi
    have hw : ∀ {w : Write}, w ∈ outer.words → w.r = 1 → w.n = 8 →
        WordAt st'.data.dmem (c.it + BitVec.ofNat 64 w.off) 8 (w.v.eval (outer.envAt k g st.data)).toNat := fun {w} hw hr h8 ↦ by
      have := word_of hA hw h8
      rw [hr, Env.base_eq (base_at (B := outer) (more := []) rfl hph.base.bg k st.data (r := 1) (by decide) rfl)] at this
      rwa [hm.dmem_eq_ro hA.at2.wf ret_outer.2.2.1]
    have h0 := hw (w := ⟨1, 0, 8, .var 22⟩) (by decide) rfl rfl
    rw [BitVec.add_zero] at h0
    refine ⟨h1, h2, h3, hph'.base.df, ⟨i, c.p.hi, none⟩, c.h, .of_eq hph'.eq, hph'.held.blocksIn, hph'.held.apart, fun h ↦ ⟨rfl, h⟩,
      ⟨fun o ho ↦ ?_, ?_, ?_, ?_, ?_, ?_, hf.ihi, hf.hi, ?_, ?_⟩, ?_, ?_⟩
    · rw [hm.dmem_eq_ro hA.at2.wf ret_outer.2.2.1]
      exact hA.at2.wf.mapped 1 c.it 72 (base_at (B := outer) (more := []) rfl hph.base.bg k st.data (r := 1) (by decide) rfl) o ho
    · exact hph.base.bg.g22 ▸ h0
    · exact hph.base.bg.g23 ▸ hw (w := ⟨1, 8, 8, .var 23⟩) (by decide) rfl rfl
    · exact hph.base.bg.g24 ▸ hw (w := ⟨1, 16, 8, .var 24⟩) (by decide) rfl rfl
    · exact hf.g27 ▸ hw (w := ⟨1, 24, 8, .var 27⟩) (by decide) rfl rfl
    · exact hf.g28 ▸ hw (w := ⟨1, 32, 8, .var 28⟩) (by decide) rfl rfl
    · have := hw (w := ⟨1, 40, 8, .var 72⟩) (by decide) rfl rfl
      rw [show (Sym.var 72).eval (outer.envAt k g st.data) = 0#64 from hf.g72] at this
      exact this
    · exact hw (w := ⟨1, 56, 8, .lit 0⟩) (by decide) rfl rfl
    · rw [hf.rem, show c.toNextArgs.rem = [] from hrem, hrem]; rfl
    · have e : c.toNextArgs.rem = [] := hrem
      rw [e]
      exact ⟨by rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 0) ret_outer.2.2.2]; rfl, (hph'.st he).num⟩
  refine hA.walk hp wOuter ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hc := hc.1
    simp only at hc
    rw [eval_isZero, decide_eq_true_eq] at hc
    have := listAddr_zero he.lists.2.1 he.lists.2.2.1 hi (hf.g27.symm.trans hc)
    exact .done _ (.inl (hret st' (by have := hf.ihi; omega) hm hpc))
  · have hc := hc.1
    simp only at hc
    rw [eval_cmpEq, decide_eq_true_eq] at hc
    exact .done _ (.inl (hret st' ((listAddr_eq_iff he.lists.2.1 he.lists.2.2.1 hi hhi).mp
      (hf.g27.symm.trans (Eq.trans hc hf.g28))) hm hpc))
  · have hc := hc.1
    simp only at hc
    rw [eval_cmpEq, decide_eq_false_iff_not] at hc
    have hlt : i < c.p.hi := Nat.lt_of_le_of_ne hf.ihi fun h ↦ hc (hf.g27.trans (h ▸ hf.g28.symm))
    obtain ⟨-, -, -, -, h5, h6, -⟩ := list_facts he (Nat.lt_of_lt_of_le hlt hf.hi)
    have hb := hph.base.bg.gOf (σ := []) (by decide) (env := outer.envAt k g st.data) rfl
    have hph' := hph.leaf hA (mA := []) rfl hm (edgeOk2_within ok_outer) hb
    have e27 : gOf [] (outer.envAt k g st.data) 27 = listAddr c.e i := hf.g27
    have h5' : ReadsIn c.R (listAddr c.e i) 16 := fun o ho ↦ h5 o (by omega)
    have h6' : NoWrap (listAddr c.e i) 16 := by unfold NoWrap at *; omega
    have hpc : st'.pc = Host.addrOf (k + list.i) := hpc
    refine Goal.to (j' := 3) (step1 (B := list) (P' := fact c cur 3) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_outer hb hph'.held.own (by decide)
      (e27 ▸ win_read he h5' h6' (by decide) (by decide) (by decide)) (e27 ▸ mapped_read he (hph'.reads he) h5') (e27 ▸ h6')
      (fun q hq ↦ by cases hq) ⟨hph', i, ⟨hf.ihi, hf.hi, hf.g27, hf.g28, hf.g72, hf.rem⟩, hlt⟩) (μ_list rfl)

/-- **The next list** (`3`). -/
theorem s_list (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 3) (fact c cur 3) g st) : Goal rt k c cur 3 g st := by
  replace hA : c.x.At k cur list (fact c cur 3) g st := hA
  obtain ⟨hph, i, hf, hlt⟩ := hA.at2.p
  have hi : i < c.ls.length := Nat.lt_of_lt_of_le hlt hf.hi
  obtain ⟨h0, -, h3, h4, h5, h6, -⟩ := list_facts he hi
  have hrw : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt c.m0.dmem (listAddr c.e i + BitVec.ofNat 64 o) 8 v →
      (list.envAt k g st.data).load 7 o 8 = BitVec.ofNat 64 v := fun ho hw ↦ load_word (by
    rw [base7 (B := list) (gh := 27) (n := 16) (tl := []) rfl, hf.g27]
    refine hw.of_agree fun j hj ↦ hph.reads he _ ?_
    rw [addr_add]
    exact h5 _ (by omega))
  have l0 : (list.envAt k g st.data).load 7 0 8 = c.hp i := by
    rw [hrw (o := 0) (by decide) (by rwa [BitVec.add_zero]), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l8 : (list.envAt k g st.data).load 7 8 8 = BitVec.ofNat 64 (lenOf c.ls i) := hrw (o := 8) (by decide) h4
  refine hA.walk hp wList ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hb := hph.base.bg.gOf (σ := σList) (by decide) (env := list.envAt k g st.data) rfl
    have hph' := hph.leaf hA (mA := [(27, 16)]) rfl hm (edgeOk2_within ok_list) hb
    have e27 : gOf σList (list.envAt k g st.data) 27 = listAddr c.e (i + 1) := by
      show (list.envAt k g st.data).base 7 + BitVec.ofInt 64 32 = _
      rw [base7 (B := list) (gh := 27) (n := 16) (tl := []) rfl, hf.g27]
      exact listAddr_succ
    have e26 : gOf σList (list.envAt k g st.data) 26 = hintAddr c.hp i (lenOf c.ls i) := by
      show Sym.eval _ (.bin .add .W64 (.load 7 0 8) (.bin .mul .W64 (.bin .add .W64 (.load 7 8 8)
        (.bin .mul .W64 (.load 7 8 8) (.lit 4))) (.lit 8))) = _
      simp only [Sym.eval, l0, l8, BinOp.apply, low_W64, ext_W64]
      unfold hintAddr
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    have hll : listsLeft (gOf σList (list.envAt k g st.data)) < listsLeft g := by
      have e28 : gOf σList (list.envAt k g st.data) 28 = listAddr c.e c.p.hi := hf.g28
      unfold listsLeft
      rw [e27, e28, hf.g27, hf.g28]
      have hn := he.lists.2.1
      rw [he.lists.1] at hn
      have h0 := he.lists.2.2.1
      have hhi := hf.hi
      have hpos : 0 < c.e.lists.toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
      unfold NoWrap at hn
      unfold listAddr
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hpc : st'.pc = Host.addrOf (k + front.i) := hpc
    refine Goal.to (j' := 1) (step0 (B := front) (P' := fact c cur 1) he rfl (by decide) rfl rfl hA hm hpc ok_list hb hph'.held.own
      ⟨hph', i + 1, 0, by omega, hlt, hf.hi, Nat.zero_le _, ?_, e26, e27, hf.g28, ?_⟩) (μ_next hll)
    · show (list.envAt k g st.data).load 7 0 8 = _
      rw [l0]
      exact (BitVec.add_zero _).symm
    · rw [rem_next hlt hf.hi, hf.rem]
  · have hc := hc.1
    simp only at hc
    rw [eval_not, eval_isZero, Bool.not_eq_false', decide_eq_true_eq] at hc
    exact absurd (l0.symm.trans hc) h0

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
