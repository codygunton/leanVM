module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Merge

/-!
# `quicksort<(usize, usize)>`'s small sort: the merge's end

`od_step`: as `SmallP.End`'s over the key `keyUU`. After `h` steps from each end, for an odd length the fronts' next
pick (the left run's while it is not spent) is the output's middle; the ends meet (`SmallP.od_lists`), so the check
that they did passes and the panic is ruled out; the slice holds the merge's output, a sorted permutation of `cur`
(`SmallP.out_sorted_perm`), and the small sort returns (`Qs.ret_done`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR cpB put_elem ev_iteLoad ev_testc ev_test1 ev_odd od_lists
  out_sorted_perm out)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-- A run's step from a flag: `16` when it is set. -/
theorem ev_step [Kraken.Labels] {E : Env} (c : SBool) :
    (Sym.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From the merge's end**: for an odd length the middle element; the ends' check; the return with `cur` sorted. -/
theorem od_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 od (fact rt S σ xs m0 10) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st := by
  obtain ⟨σc, pre, cur, hb, ⟨g20, g21, h33⟩, h2, W, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hEn, g36, g35,
    g39, g38, g37⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  obtain ⟨hab, hpq, hev, hodd⟩ := od_lists keyUU hWl (by omega) (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := hEn
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩)
  obtain ⟨ha, hpp, hbb, hqq, -, -, hVl, -, -, hV⟩ := hEn
  obtain ⟨hop, hos⟩ := out_sorted_perm keyUU hWl hWlp hWls hWrp hWrs
  -- the output sorted by the lexicographic order: its elements are pairs of words
  have hWp : W.Perm cur := (List.Perm.of_eq (List.take_append_drop (hl cur) W).symm).trans
    ((hWlp.append hWrp).trans (List.Perm.of_eq (List.take_append_drop (hl cur) cur)))
  have bnd : ∀ x ∈ out keyUU W (hl cur), x.2 < 2 ^ 64 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hWp.symm.subset (hop.subset hx))
    exact (pair_lt (hW i hi)).2
  have hsort : (out keyUU W (hl cur)).Pairwise LexLe :=
    hos.imp_of_mem fun hx hy h => (lexLe_key (bnd _ hx) (bnd _ hy)).mpr h
  set E := od.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 36, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 35, 16) := by rw [reg_at]; rfl
  have r3 : E.regions[3]? = some (g 37, 16) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  -- numbers
  have nA := el_sp_nat hpre hS (j := a) (by omega)
  have nB := el_sp_nat hpre hS (j := hl cur + b) (by omega)
  have nP := el_sp_nat hpre hS (j := p) (by omega)
  have nQ := el_sp_nat hpre hS (j := hl cur + q) (by omega)
  have nH := el_v_nat hpre hb.2.2.2.1 (i := hl cur) (by omega)
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have hV0' : (SsF.vC m0 pre).toNat = _ := hV0
  have nH' : (el (SsF.vC m0 pre) (hl cur)).toNat = _ := nH
  have hpA : Parts 840 xs m0 pre od g := parts_of rfl fun q' hq' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact ⟨by decide, .inr (by show InScr 840 m0 (g 36) 16; unfold InScr; rw [g36, nA]; omega)⟩
    · exact ⟨by decide, .inr (by show InScr 840 m0 (g 35) 16; unfold InScr; rw [g35, nB]; omega)⟩
    · exact ⟨by decide, .inl (by show InCur xs m0 pre (g 37) 16; unfold InCur; rw [g37, nH]; omega)⟩
  -- the runs' fronts and ends
  have v36 : (Sym.var 36).eval E = el (sp m0) a := g36
  have v35 : (Sym.var 35).eval E = el (sp m0) (hl cur + b) := g35
  have lend : (Sym.bin .add .W64 (.lit 16) (.var 39)).eval E = el (sp m0) p := by
    rw [ev_add, ev_lit, BitVec.add_comm]; exact g39
  have rend : (Sym.bin .add .W64 (.lit 16) (.var 38)).eval E = el (sp m0) (hl cur + q) := by
    rw [ev_add, ev_lit, BitVec.add_comm]; exact g38
  have elq : ∀ {i j : Nat}, i ≤ 48 → j ≤ 48 → (el (sp m0) i = el (sp m0) j ↔ i = j) := fun hi hj => by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [el_sp_nat hpre hS (by omega), el_sp_nat hpre hS (by omega)] at this
      omega
    · rintro rfl; rfl
  have hcO : cOdd.eval E = decide (a < p) := by
    rw [ev_ult, lend, v36, nA, nP]; exact decide_eq_decide.mpr (by omega)
  have nl : (Sym.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite cOdd (.lit 1) (.lit 0))) (.lit 4))
      (.var 36)).eval E = el (sp m0) (if a < p then a + 1 else a) := by
    rw [ev_add, ev_step, hcO, v36]
    by_cases hap : a < p
    · simp only [hap, decide_true, ↓reduceIte]; rw [BitVec.add_comm]; exact el_succ _ _
    · simp only [hap, decide_false, Bool.false_eq_true, ↓reduceIte]; exact BitVec.zero_add _
  have nr : (Sym.bin .add .W64 (.bin .shl .W32 (.bin .merge .W8 (.lit 0) (.ite (.not cOdd) (.lit 1) (.lit 0)))
      (.lit 4)) (.var 35)).eval E = el (sp m0) (if a < p then hl cur + b else hl cur + b + 1) := by
    rw [ev_add, ev_step, ev_not, hcO, v35]
    by_cases hap : a < p
    · simp only [hap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact BitVec.zero_add _
    · simp only [hap, decide_false, Bool.not_false, ↓reduceIte]; rw [BitVec.add_comm]; exact el_succ _ _
  -- the ends meet
  have meetO : cur.length % 2 = 1 → el (sp m0) (if a < p then a + 1 else a) = el (sp m0) p ∧
      el (sp m0) (if a < p then hl cur + b else hl cur + b + 1) = el (sp m0) (hl cur + q) := fun ho => by
    have := (hodd ho).1
    by_cases hap : a < p <;> simp only [hap, ↓reduceIte] at this ⊢ <;> constructor <;> congr 1 <;> omega
  have meetE : cur.length % 2 = 0 → el (sp m0) a = el (sp m0) p ∧ el (sp m0) (hl cur + b) = el (sp m0) (hl cur + q) :=
    fun he => by obtain ⟨e1, e2, -⟩ := hev he; rw [e1, e2]; exact ⟨rfl, rfl⟩
  have e21 : E.vars 21 = BitVec.ofNat 64 cur.length := g21
  -- the return
  have ret : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval E) → exitOk F' od.toCut Sy (.var 16) (limOf od) = true →
      writesWithin Sy (limOf od) = true → EAt st'.data (vC m0 pre) (out keyUU W (hl cur)) →
      Next k S rt σ xs m0 10 g st.data st' := by
    intro st' Sy hm hpc hok hw hv'
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    exact .inl (ret_done hA hm hpc hok hb'.2.1 (ElemsAt.append.mpr ⟨hb'.2.2.1, hv'⟩) hb.2.2.2.1 hb.2.2.2.2 hop
      hsort hb'.1)
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wOd
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
  · -- odd, the right end missed: ruled out
    rw [ev_not, ev_odd e21, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, nr, rend, (meetO (by omega)).2] at c1
    simp at c1
  · -- odd: the middle element, the return
    rw [ev_not, ev_odd e21, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨-, hlt, hset⟩ := hodd (by omega)
    have hx : PairAt E.mem0 (E.base (if cOdd.eval E then 1 else 2) + BitVec.ofNat 64 0)
        (W.getD (if a < p then a else hl cur + b) default) := by
      rw [hcO]
      by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      · rw [Env.base_eq r1, BitVec.add_zero, g36]; exact run_get hW (by omega)
      · rw [Env.base_eq r2, BitVec.add_zero, g35]; exact run_get hW (by omega)
    have px := put_elem pairAt_moves pairAt_mapped hm r3 cOd (by decide)
      (fun w _ => ev_iteLoad cOdd 1 2 (0 + 8 * w)) hx
    rw [g37, BitVec.add_zero] at px
    have hso := hm.sameOutside_within hA.wf wOdW.1
    have hv' := run_set hV px (by rw [hVl]; omega) fun x h1 h2 h3 => hso x (not_lim fun q hq b n hb => by
      rw [hVl] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r3, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g37, nH]
        dsimp only; omega)
    rw [hset] at hv'
    exact .done _ (ret hm hpc okOdRet1 wOdW.2.2.1 hv')
  · -- odd, the left end missed: ruled out
    rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd e21, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_eq, nl, lend, (meetO (by omega)).1] at c2
    simp at c2
  · rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd e21, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_eq, v36, lend, (meetE c3).1] at c2
    simp at c2
  · rw [ev_not, ev_odd e21, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, v35, rend, (meetE c3).2] at c1
    simp at c1
  · -- even: the return
    rw [ev_not, ev_odd e21, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨-, -, hVo⟩ := hev c3
    have hso := hm.sameOutside_within hA.wf wOdW.2.1
    have hv' := keep_run hso hV (by rw [hVl]; omega) fun q hq b n hb => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hVl]; dsimp only; omega
    rw [hVo] at hv'
    exact .done _ (ret hm hpc okOdRet7 wOdW.2.2.2 hv')

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
