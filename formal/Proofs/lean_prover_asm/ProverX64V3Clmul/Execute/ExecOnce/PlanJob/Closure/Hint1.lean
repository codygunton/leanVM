module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.One

/-!
# `Plan::new::{closure#0}` (x86-64): a task's first number

- `front_eval`: the count of the front's hints, as the size hint has it.
- `go_next1` (55): to the task's end, or the ids' first capacity. `go_hint1` (126): `malloc`. `go_mal` (134): its failure, or the first id.
- `run_first` (136): the first id stored, the second iterator the first's copy: the loop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecutePlanClosure0 (code jumpTargets)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (gOf_lt inRange_sub word_agree nameIn_agree load_word load_wordAt' toNat_of_ofNat
  wordAt_of_bytes bytes_of_wordAt iterAt_agree word_write eval_not eval_cmpEq eval_isZero edgeOk2_within callOk2_within)

public section

section
variable [Kraken.Labels] {c : CC} {t : Nat}

/-- **The size hint's terms** at the iterator `o`: `back` is null; `front` is null, or its count is at most the hints left. -/
theorem front_eval (he : c.Entry) {E : Env} {o : Nat} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} {p : IterPos}
    (hN : NumS c E.mem0 o h names pr p) (hb : E.base 0 = c.base) : (Sym.load 0 (o + 56) 8).eval E = 0#64 ∧
      ((Sym.load 0 (o + 40) 8).eval E ≠ 0#64 → ∃ r ≤ (p.rem c.ls).length, (cntT (o + 40)).eval E = BitVec.ofNat 64 r) := by
  obtain ⟨h1, h2⟩ := iter_loads hN hb
  obtain ⟨-, -, -, -, -, -, hi1, hi2, hf, -⟩ := hN.iter
  refine ⟨h1, fun hne ↦ ?_⟩
  obtain ⟨i, hi, front⟩ := p
  cases front with
  | none => exact absurd h2 hne
  | some j =>
    obtain ⟨n1, n2, n3⟩ := front_num he hf.1 hi1 hi2 hf.2.1
    refine ⟨_, n3, ?_⟩
    show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 ((Sym.load 0 (o + 40 + 8) 8).eval E) ((Sym.load 0 (o + 40) 8).eval E))
      (BitVec.ofNat 64 3)) (BitVec.ofNat 64 14757395258967641293) = _
    rw [h2.1, show (Sym.load 0 (o + 40 + 8) 8).eval E = _ from h2.2, sub64, n1]
    exact inv5 _ (by omega)

/-- A test for one: EAX is `0` or `1`. -/
theorem one_eval {E : Env} {x : BitVec 64} (h : E.vars 34 = x) : ((SBool.cmp .eq .W32 (.var 34) (.lit 1)).not).eval E = decide (x.setWidth 32 ≠ 1#32) := by
  rw [eval_not, decide_not]
  congr 1
  show CmpOp.apply .eq .W32 (E.vars 34) (BitVec.ofNat 64 1) = _
  rw [h]
  simp only [CmpOp.apply]
  exact Bool.eq_iff_iff.mpr (by simp [low])

end

section
variable [Host] {c : CC} {k : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region} {g : Nat → BitVec 64}
  {st st' : MachineState} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {t : Nat}

/-- **The numbering's state after a leaf** that writes in the frame, off it. -/
theorem NumS.leaf (he : c.Entry) {hs : Nat → PartHdr} {own : List Region} {o : Nat} {h : NumHeap} {names : List (String × Nat)} {pr : Bool} {p : IterPos}
    (hN : NumS c st.data.dmem o h names pr p) (hA : c.x.At k cur A P g st) (hrs : A.rs = baseRs ++ [])
    (hC : Cm c cur g st.data t hs (h.blocks ++ own)) {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (h328 : ∀ l ∈ lim, l.1 = 0 ∧ l.2.2 ≤ 328)
    (hl : ∀ q ∈ [(15, 1), (48, 24), (168, 32), (o, 72)], ∀ l ∈ lim, q.1 + q.2 ≤ 328 ∧ (l.2.2 ≤ q.1 ∨ q.1 + q.2 ≤ l.2.1)) : NumS c d'.dmem o h names pr p :=
  hN.agree he (fun b hb ↦ (hC.held.own b (hC.perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1)
    (fun a n ha q hq ↦ by
      rcases lim with _ | ⟨l0, ls⟩
      · exact hm.sameOutside_within hA.at2.wf hw q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
      · exact frame_obj he hA hrs hC.bg hm hw (hl (a, n) ha l0 List.mem_cons_self).1 (fun l h ↦ .inl ⟨(h328 l h).1, (hl (a, n) ha l h).2⟩) hq)
    (fun q hq ↦ frame_same hA hrs hC.bg hm hw h328 (off_frame he hC.held (.inl (.inl hq))))
    fun q hq ↦ frame_same hA hrs hC.bg hm hw h328 (off_frame he hC.held (.inr (.inr ((InWords.left (InWords.left hq)).perm hC.perm.symm))))

/-- **After the first `next`** (55). -/
theorem go_next1 (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code k) {H E : Nat} (hA : c.x.At k cur next1 (P_next1 c t H cur) g st)
    (hEnd : ∀ m, E ≤ m → ∀ cur' g' st2, c.x.At k cur' freed (P_end c t cur') g' st2 → GO rt tb stop c m cur' st2)
    (hHint : ∀ m r, 4 * r + 5 + E ≤ m → ∀ g' st2, c.x.At k cur hint1 (P_hint1 c t r cur) g' st2 → GO rt tb stop c m cur st2) {m : Nat}
    (hm' : 4 * H + 1 + E ≤ m) : GO rt tb stop c m cur st := by
  obtain ⟨r, ⟨hs, h, names, pr, p, hC, h29, hN, hrl, hR⟩, hH⟩ := hA.at2.p
  have b0 := base0 (B := next1) (more := []) rfl hC.bg k st.data
  have hnum := tbl_num hC hN
  have lm : (Sym.load 0 176 8).eval (next1.envAt k g st.data) = BitVec.ofNat 64 h.t.mask := load_word (by
    rw [b0, ← addr_add c.base 168 8]; exact hN.num.2.2.2.1.mask)
  have lc : (Sym.load 0 168 8).eval (next1.envAt k g st.data) = h.ctrl := load_wordAt' (by rw [b0]; exact hN.num.2.2.2.1.ptr)
  have hmask := mask_eval lm hnum.1
  have h1 := one_eval (E := next1.envAt k g st.data) (x := g 34) rfl
  have hfr := front_eval he hN b0
  have h152 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 152 8) (.load 0 152 8)) (.lit 0)).eval (next1.envAt k g st.data) = true := by
    rw [eval_isZero]; exact decide_eq_true hfr.1
  have h136 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 136 8) (.load 0 136 8)) (.lit 0)).eval (next1.envAt k g st.data) =
      decide ((Sym.load 0 136 8).eval (next1.envAt k g st.data) = 0#64) := eval_isZero
  have hfl : ∀ st' : MachineState, ∀ {S : SState}, Match (next1.envAt k g st.data) S st'.data → writesWithin S lim0 = true →
      Cm c cur g st'.data t hs (h.blocks ++ []) := fun st' S hm hw ↦ hC.frame he hm.df (hm.kept_ro hA.at2.wf) (fun _ _ ↦ rfl) rfl rfl rfl fun q hq ↦
    frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
  -- the task's end
  have endf : ∀ st' : MachineState, ∀ {S : SState}, S ∈ [wNext1.S0, wNext1.S2] → (g 34).setWidth 32 ≠ 1#32 →
      Match (next1.envAt k g st.data) S st'.data → writesWithin S lim0 = true →
      EndF c (gOf σEnd1 (next1.envAt k g st.data)) st'.data.dmem t h.hn ⟨0, 4⟩ := fun st' S hS hne hm hw ↦ by
    obtain ⟨-, hre, hPr⟩ := hR.resolve_right fun h ↦ hne h.1
    obtain ⟨m1, m2⟩ := mem_end.1 S hS
    have hb0 := base_at (B := next1) (more := []) rfl hC.bg k st.data (r := 0) (by decide) rfl
    exact end_facts (ids := []) he hA (hrs := rfl) hC.bg hm hw (by simpa [VecHdr.block] using hC) hN hre hPr m1
      (words_at hm hb0 m2 (i := 0) (by decide) (by decide) (x := 4#64) rfl) (words_at hm hb0 m2 (i := 1) (by decide) (by decide) (x := 0#64) rfl)
      (Nat.zero_le _) (by decide) (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) rfl rfl
  have hσ : ∀ j < 44, gOf σEnd1 (next1.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt (m := 44) (by decide) hj _
  -- a hint
  have hint : ∀ {st' : MachineState} {S : SState} {σ : List (Nat × Sym)}, (g 34).setWidth 32 = 1#32 → Match (next1.envAt k g st.data) S st'.data →
      st'.pc = Host.addrOf (k + hint1.i) → edgeOk2 σ next1 hint1 6 S limS = true → (∀ q ∈ σ, 52 ≤ q.1) →
      (gOf σ (next1.envAt k g st.data) 52).toNat + (gOf σ (next1.envAt k g st.data) 53).toNat ≤ (p.rem c.ls).length → GO rt tb stop c m cur st' :=
    fun {st' S σ} h1 hm hpc hok hσ hle ↦ by
    obtain ⟨-, hmore⟩ := hR.resolve_left fun h ↦ absurd (h.1.symm.trans h1) (by decide)
    have hw := edgeOk2_within hok
    have hg : ∀ j < 52, gOf σ (next1.envAt k g st.data) j = g j := fun j hj ↦ gOf_lt hσ hj _
    have hC' := hC.frame he (g' := gOf σ (next1.envAt k g st.data)) hm.df (hm.kept_ro hA.at2.wf) (fun j hj ↦ hg j (by omega)) (hg _ (by decide))
      (hg _ (by decide)) (hg _ (by decide)) fun q hq ↦ frame_same hA (mA := []) rfl hC.bg hm hw (by decide) hq
    have hN' := hN.leaf he hA rfl hC hm hw (by decide) (by decide)
    refine hHint m r (by rw [h1] at hH; simp at hH; omega) _ st' (step0 (B := hint1) he rfl (by decide) rfl rfl hA hm hpc hok hC'.bg hC'.held.own
      ⟨hs, h, names, pr, p, hC', (hg _ (by decide)).trans h29, hN', hrl, ?_, hle⟩)
    obtain ⟨v, v1, v2⟩ := hmore
    exact ⟨v, (congrArg (BitVec.setWidth 32) (hg 35 (by decide))).trans v1, v2⟩
  refine .runs (hA.walk hp wNext1 ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩)
  · have hne := of_decide_eq_true (h1.symm.trans hc.2.1)
    have h0 := of_decide_eq_true (hmask.symm.trans hc.1)
    have hw := edgeOk2_within ok_next1.1
    refine hEnd m (by omega) cur _ st' (at_freed (hs := hs) he hA hm hpc ok_next1.1 hσ (hn := h.hn) (ih := ⟨0, 4⟩) ?_ (endf st' (by simp) hne hm hw) h29)
    have := hfl st' hm hw
    simpa [NumHeap.blocks, HashTable.block, h0, VecHdr.block] using this
  · have h0 := of_decide_eq_false (hmask.symm.trans hc.2.1)
    obtain ⟨m1, m2, -⟩ := hnum.2 h0
    exact absurd ((size_eval lm m1 m2).symm.trans hc.1) (by decide)
  · have hne := of_decide_eq_true (h1.symm.trans hc.2.2.1)
    have h0 := of_decide_eq_false (hmask.symm.trans hc.2.1)
    obtain ⟨m1, m2, m3, m4, m5⟩ := hnum.2 h0
    have hw := callOk2_within ok_next1.2.1
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine go_free (hs := hs) (h := h) (ih := ⟨0, 4⟩) he hbud hA rfl hC.bg hm hpc.1 hpc.2 ok_next1.2.1 hσ (b := tblBlk h.ctrl h.t.mask) ?_ ?_ ?_
      (endf st' (by simp) hne hm hw) h29 fun cur' g' st2 h ↦ hEnd m (by omega) cur' g' st2 h
    · refine (hm.regs .rsp _ call_free.1.1).trans ?_
      show (next1.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [b0]
      exact BitVec.add_zero _
    · exact (hm.regs .rdi _ call_free.1.2).trans (block_eval lm lc m2 m3)
    · have := hfl st' hm hw
      simpa [NumHeap.blocks, m4, VecHdr.block] using this
  · have hc1 := hc.1
    simp only at hc1
    rw [eval_not, h152] at hc1
    exact absurd hc1 (by decide)
  · have h34 := of_decide_eq_false (h1.symm.trans hc.2.2.1)
    refine hint (Classical.not_not.mp h34) hm hpc ok_next1.2.2.1 (by decide) ?_
    exact Nat.zero_le _
  · have h34 := of_decide_eq_false (h1.symm.trans hc.2.2.1)
    obtain ⟨n, n1, n2⟩ := hfr.2 (of_decide_eq_false (h136.symm.trans hc.2.1))
    have hlt := (hN.iter)
    refine hint (Classical.not_not.mp h34) hm hpc ok_next1.2.2.2 (by decide) ?_
    have e52 : gOf σHint1b (next1.envAt k g st.data) 52 = BitVec.ofNat 64 n := n2
    have e53 : gOf σHint1b (next1.envAt k g st.data) 53 = 0#64 := rfl
    rw [e52, e53, BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) n1
  · exact absurd (h152.symm.trans hc.1) (by decide)

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
