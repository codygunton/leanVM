module

public import ProverAsm.Layout.FillJob.Jump.LookupKit

/-!
# `JUMP`'s row loop: the lookups' steps

The steps of the lookups' cuts (`cG`, `cZ`, `cT`, `cM`, `node 8` to `51`): each walk ends at the next lookup's
cut, at `OnceLock::initialize`'s call (not reached) or at a panic (`stop_leaf`). The edges' ghosts are the
checks `lk_cX_n` and `st_cX` of `Jump.Walks`; the leaves' facts are `Jump.LookupKit`'s `to_G`, `to_Z` and `to_T`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillJobJump (code)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block (leCond_eval gOf_svIs)

@[expose] public section

theorem loop_cG0 : LoopCut cG0 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ0 : LoopCut cZ0 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT0 : LoopCut cT0 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM0 : LoopCut cM0 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG1 : LoopCut cG1 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ1 : LoopCut cZ1 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT1 : LoopCut cT1 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM1 : LoopCut cM1 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG2 : LoopCut cG2 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ2 : LoopCut cZ2 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT2 : LoopCut cT2 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM2 : LoopCut cM2 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG3 : LoopCut cG3 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ3 : LoopCut cZ3 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT3 : LoopCut cT3 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM3 : LoopCut cM3 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG4 : LoopCut cG4 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ4 : LoopCut cZ4 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT4 : LoopCut cT4 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM4 : LoopCut cM4 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG5 : LoopCut cG5 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ5 : LoopCut cZ5 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT5 : LoopCut cT5 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM5 : LoopCut cM5 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG6 : LoopCut cG6 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ6 : LoopCut cZ6 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT6 : LoopCut cT6 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM6 : LoopCut cM6 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG7 : LoopCut cG7 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ7 : LoopCut cZ7 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT7 : LoopCut cT7 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM7 : LoopCut cM7 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG8 : LoopCut cG8 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ8 : LoopCut cZ8 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT8 : LoopCut cT8 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM8 : LoopCut cM8 := ⟨by decide +kernel, rfl, rfl, rfl, by decide, by decide⟩
theorem zc_cZ0 : ZCut cZ0 := ⟨loop_cZ0, rfl, rfl⟩
theorem tc_cT0 : TCut cT0 := ⟨loop_cT0, rfl, rfl, rfl⟩
theorem gc_cG0 : ZCut cG0 := ⟨loop_cG0, rfl, rfl⟩
theorem zc_cZ1 : ZCut cZ1 := ⟨loop_cZ1, rfl, rfl⟩
theorem tc_cT1 : TCut cT1 := ⟨loop_cT1, rfl, rfl, rfl⟩
theorem gc_cG1 : ZCut cG1 := ⟨loop_cG1, rfl, rfl⟩
theorem zc_cZ2 : ZCut cZ2 := ⟨loop_cZ2, rfl, rfl⟩
theorem tc_cT2 : TCut cT2 := ⟨loop_cT2, rfl, rfl, rfl⟩
theorem gc_cG2 : ZCut cG2 := ⟨loop_cG2, rfl, rfl⟩
theorem zc_cZ3 : ZCut cZ3 := ⟨loop_cZ3, rfl, rfl⟩
theorem tc_cT3 : TCut cT3 := ⟨loop_cT3, rfl, rfl, rfl⟩
theorem gc_cG3 : ZCut cG3 := ⟨loop_cG3, rfl, rfl⟩
theorem zc_cZ4 : ZCut cZ4 := ⟨loop_cZ4, rfl, rfl⟩
theorem tc_cT4 : TCut cT4 := ⟨loop_cT4, rfl, rfl, rfl⟩
theorem gc_cG4 : ZCut cG4 := ⟨loop_cG4, rfl, rfl⟩
theorem zc_cZ5 : ZCut cZ5 := ⟨loop_cZ5, rfl, rfl⟩
theorem tc_cT5 : TCut cT5 := ⟨loop_cT5, rfl, rfl, rfl⟩
theorem gc_cG5 : ZCut cG5 := ⟨loop_cG5, rfl, rfl⟩
theorem zc_cZ6 : ZCut cZ6 := ⟨loop_cZ6, rfl, rfl⟩
theorem tc_cT6 : TCut cT6 := ⟨loop_cT6, rfl, rfl, rfl⟩
theorem gc_cG6 : ZCut cG6 := ⟨loop_cG6, rfl, rfl⟩
theorem zc_cZ7 : ZCut cZ7 := ⟨loop_cZ7, rfl, rfl⟩
theorem tc_cT7 : TCut cT7 := ⟨loop_cT7, rfl, rfl, rfl⟩
theorem gc_cG7 : ZCut cG7 := ⟨loop_cG7, rfl, rfl⟩
theorem zc_cZ8 : ZCut cZ8 := ⟨loop_cZ8, rfl, rfl⟩
theorem tc_cT8 : TCut cT8 := ⟨loop_cT8, rfl, rfl, rfl⟩
theorem gc_cG8 : ZCut cG8 := ⟨loop_cG8, rfl, rfl⟩

section
variable [Host] {k : Nat} {J : Job}

/-- **`cG0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cG0 (hp : Placed code k) (hJ : Start J) : StepOk k J 8 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG0 (LkAt J 0 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG0.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 115).eval (cG0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG0.envAt k g st.data) = J.gw j 0 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG0.cut hA wG0 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG0.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG0_2
    have hle : J.a.gpow.size ≤ J.idx j 1 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cG0 zc_cZ1 hA hm hpc edge_cG0_cZ1_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG0_5
    have hle : J.a.gpow.size ≤ J.idx j 1 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cG0 tc_cT1 hA hm hpc edge_cG0_cT1_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG0_6
    have hlt : J.idx j 1 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cG0 gc_cG1 hA hm hpc edge_cG0_cG1_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cZ0 (hp : Placed code k) (hJ : Start J) : StepOk k J 9 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ0 (LkAt J 0 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ0.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 115).eval (cZ0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ0.envAt k g st.data) = J.gw j 0 := load13 rfl hF
  refine walkJ hp hJ loop_cZ0.cut hA wZ0 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ0_0
    have hlt : J.idx j 1 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cZ0 gc_cG1 hA hm hpc edge_cZ0_cG1_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ0.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ0_3
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cZ0 zc_cZ1 hA hm hpc edge_cZ0_cZ1_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ0_6
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cZ0 tc_cT1 hA hm hpc edge_cZ0_cT1_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cM0 (hp : Placed code k) (hJ : Start J) : StepOk k J 11 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM0 (LkAt J 0 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM0.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 115).eval (cM0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM0.envAt k g st.data) = J.gw j 0 := redS_word hF
  refine walkJ hp hJ loop_cM0.cut hA wM0 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM0.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM0_0
    have hlt : J.idx j 1 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cM0 gc_cG1 hA hm hpc edge_cM0_cG1_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM0.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM0_3
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cM0 zc_cZ1 hA hm hpc edge_cM0_cZ1_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM0_6
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cM0 tc_cT1 hA hm hpc edge_cM0_cT1_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cG1 (hp : Placed code k) (hJ : Start J) : StepOk k J 13 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG1 (LkAt J 1 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG1.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 114).eval (cG1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG1.envAt k g st.data) = J.gw j 1 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG1.cut hA wG1 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG1.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG1_2
    have hle : J.a.gpow.size ≤ J.idx j 2 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cG1 zc_cZ2 hA hm hpc edge_cG1_cZ2_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG1_5
    have hle : J.a.gpow.size ≤ J.idx j 2 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cG1 tc_cT2 hA hm hpc edge_cG1_cT2_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG1_6
    have hlt : J.idx j 2 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cG1 gc_cG2 hA hm hpc edge_cG1_cG2_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cZ1 (hp : Placed code k) (hJ : Start J) : StepOk k J 14 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ1 (LkAt J 1 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ1.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 114).eval (cZ1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ1.envAt k g st.data) = J.gw j 1 := load13 rfl hF
  refine walkJ hp hJ loop_cZ1.cut hA wZ1 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ1_0
    have hlt : J.idx j 2 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cZ1 gc_cG2 hA hm hpc edge_cZ1_cG2_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ1.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ1_3
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cZ1 zc_cZ2 hA hm hpc edge_cZ1_cZ2_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ1_6
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cZ1 tc_cT2 hA hm hpc edge_cZ1_cT2_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cM1 (hp : Placed code k) (hJ : Start J) : StepOk k J 16 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM1 (LkAt J 1 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM1.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 114).eval (cM1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM1.envAt k g st.data) = J.gw j 1 := redS_word hF
  refine walkJ hp hJ loop_cM1.cut hA wM1 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM1.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM1_0
    have hlt : J.idx j 2 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cM1 gc_cG2 hA hm hpc edge_cM1_cG2_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM1.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM1_3
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cM1 zc_cZ2 hA hm hpc edge_cM1_cZ2_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM1_6
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cM1 tc_cT2 hA hm hpc edge_cM1_cT2_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cG2 (hp : Placed code k) (hJ : Start J) : StepOk k J 18 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG2 (LkAt J 2 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG2.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 112).eval (cG2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG2.envAt k g st.data) = J.gw j 2 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG2.cut hA wG2 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG2.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG2_2
    have hle : J.a.gpow.size ≤ J.idx j 3 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cG2 zc_cZ3 hA hm hpc edge_cG2_cZ3_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG2_5
    have hle : J.a.gpow.size ≤ J.idx j 3 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cG2 tc_cT3 hA hm hpc edge_cG2_cT3_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG2_6
    have hlt : J.idx j 3 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cG2 gc_cG3 hA hm hpc edge_cG2_cG3_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cZ2 (hp : Placed code k) (hJ : Start J) : StepOk k J 19 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ2 (LkAt J 2 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ2.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 112).eval (cZ2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ2.envAt k g st.data) = J.gw j 2 := load13 rfl hF
  refine walkJ hp hJ loop_cZ2.cut hA wZ2 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ2_0
    have hlt : J.idx j 3 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cZ2 gc_cG3 hA hm hpc edge_cZ2_cG3_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ2.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ2_3
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cZ2 zc_cZ3 hA hm hpc edge_cZ2_cZ3_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ2_6
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cZ2 tc_cT3 hA hm hpc edge_cZ2_cT3_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cM2 (hp : Placed code k) (hJ : Start J) : StepOk k J 21 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM2 (LkAt J 2 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM2.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 112).eval (cM2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM2.envAt k g st.data) = J.gw j 2 := redS_word hF
  refine walkJ hp hJ loop_cM2.cut hA wM2 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM2.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM2_0
    have hlt : J.idx j 3 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cM2 gc_cG3 hA hm hpc edge_cM2_cG3_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM2.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM2_3
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cM2 zc_cZ3 hA hm hpc edge_cM2_cZ3_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM2_6
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cM2 tc_cT3 hA hm hpc edge_cM2_cT3_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cG3 (hp : Placed code k) (hJ : Start J) : StepOk k J 23 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG3 (LkAt J 3 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG3.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 201).eval (cG3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG3.envAt k g st.data) = J.gw j 3 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG3.cut hA wG3 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG3.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG3_2
    have hle : J.a.gpow.size ≤ J.idx j 4 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cG3 zc_cZ4 hA hm hpc edge_cG3_cZ4_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG3_5
    have hle : J.a.gpow.size ≤ J.idx j 4 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cG3 tc_cT4 hA hm hpc edge_cG3_cT4_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG3_6
    have hlt : J.idx j 4 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cG3 gc_cG4 hA hm hpc edge_cG3_cG4_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cZ3 (hp : Placed code k) (hJ : Start J) : StepOk k J 24 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ3 (LkAt J 3 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ3.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 201).eval (cZ3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ3.envAt k g st.data) = J.gw j 3 := load13 rfl hF
  refine walkJ hp hJ loop_cZ3.cut hA wZ3 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ3_0
    have hlt : J.idx j 4 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cZ3 gc_cG4 hA hm hpc edge_cZ3_cG4_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ3.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ3_3
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cZ3 zc_cZ4 hA hm hpc edge_cZ3_cZ4_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ3_6
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cZ3 tc_cT4 hA hm hpc edge_cZ3_cT4_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cM3 (hp : Placed code k) (hJ : Start J) : StepOk k J 26 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM3 (LkAt J 3 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM3.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 201).eval (cM3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM3.envAt k g st.data) = J.gw j 3 := redS_word hF
  refine walkJ hp hJ loop_cM3.cut hA wM3 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM3.cut hC hix (eval_hi16 hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM3_0
    have hlt : J.idx j 4 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cM3 gc_cG4 hA hm hpc edge_cM3_cG4_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM3.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM3_3
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cM3 zc_cZ4 hA hm hpc edge_cM3_cZ4_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM3_6
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cM3 tc_cT4 hA hm hpc edge_cM3_cT4_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cG5 (hp : Placed code k) (hJ : Start J) : StepOk k J 33 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG5 (LkAt J 5 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG5.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 12 4).eval (cG5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cG5.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cG5.envAt k g st.data) = J.gw j 5 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG5.cut hA wG5 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG5.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG5_2
    have hle : J.a.gpow.size ≤ J.idx j 6 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cG5 zc_cZ6 hA hm hpc edge_cG5_cZ6_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG5_5
    have hle : J.a.gpow.size ≤ J.idx j 6 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cG5 tc_cT6 hA hm hpc edge_cG5_cT6_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG5_6
    have hlt : J.idx j 6 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cG5 gc_cG6 hA hm hpc edge_cG5_cG6_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cZ5 (hp : Placed code k) (hJ : Start J) : StepOk k J 34 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ5 (LkAt J 5 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ5.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 12 4).eval (cZ5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cZ5.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cZ5.envAt k g st.data) = J.gw j 5 := load13 rfl hF
  refine walkJ hp hJ loop_cZ5.cut hA wZ5 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ5_0
    have hlt : J.idx j 6 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cZ5 gc_cG6 hA hm hpc edge_cZ5_cG6_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ5.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ5_3
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cZ5 zc_cZ6 hA hm hpc edge_cZ5_cZ6_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ5_6
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cZ5 tc_cT6 hA hm hpc edge_cZ5_cT6_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cM5 (hp : Placed code k) (hJ : Start J) : StepOk k J 36 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM5 (LkAt J 5 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM5.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 12 4).eval (cM5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cM5.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (redS (.var 100) (.var 102)).eval (cM5.envAt k g st.data) = J.gw j 5 := redS_word hF
  refine walkJ hp hJ loop_cM5.cut hA wM5 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM5.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM5_0
    have hlt : J.idx j 6 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cM5 gc_cG6 hA hm hpc edge_cM5_cG6_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM5.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM5_3
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cM5 zc_cZ6 hA hm hpc edge_cM5_cZ6_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM5_6
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cM5 tc_cT6 hA hm hpc edge_cM5_cT6_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cG6 (hp : Placed code k) (hJ : Start J) : StepOk k J 38 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG6 (LkAt J 6 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG6.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 16 4).eval (cG6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cG6.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cG6.envAt k g st.data) = J.gw j 6 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG6.cut hA wG6 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG6.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG6_2
    have hle : J.a.gpow.size ≤ J.idx j 7 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cG6 zc_cZ7 hA hm hpc edge_cG6_cZ7_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG6_5
    have hle : J.a.gpow.size ≤ J.idx j 7 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cG6 tc_cT7 hA hm hpc edge_cG6_cT7_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG6_6
    have hlt : J.idx j 7 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cG6 gc_cG7 hA hm hpc edge_cG6_cG7_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cZ6 (hp : Placed code k) (hJ : Start J) : StepOk k J 39 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ6 (LkAt J 6 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ6.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 16 4).eval (cZ6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cZ6.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cZ6.envAt k g st.data) = J.gw j 6 := load13 rfl hF
  refine walkJ hp hJ loop_cZ6.cut hA wZ6 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ6_0
    have hlt : J.idx j 7 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cZ6 gc_cG7 hA hm hpc edge_cZ6_cG7_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ6.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ6_3
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cZ6 zc_cZ7 hA hm hpc edge_cZ6_cZ7_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ6_6
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cZ6 tc_cT7 hA hm hpc edge_cZ6_cT7_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cM6 (hp : Placed code k) (hJ : Start J) : StepOk k J 41 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM6 (LkAt J 6 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM6.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 16 4).eval (cM6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cM6.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (redS (.var 100) (.var 102)).eval (cM6.envAt k g st.data) = J.gw j 6 := redS_word hF
  refine walkJ hp hJ loop_cM6.cut hA wM6 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM6.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM6_0
    have hlt : J.idx j 7 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cM6 gc_cG7 hA hm hpc edge_cM6_cG7_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM6.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM6_3
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cM6 zc_cZ7 hA hm hpc edge_cM6_cZ7_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM6_6
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cM6 tc_cT7 hA hm hpc edge_cM6_cT7_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cG7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cG7 (hp : Placed code k) (hJ : Start J) : StepOk k J 43 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG7 (LkAt J 7 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG7.cut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 20 4).eval (cG7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cG7.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (Sym.load 13 0 8).eval (cG7.envAt k g st.data) = J.gw j 7 := load13 rfl hF.1
  refine walkJ hp hJ loop_cG7.cut hA wG7 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cG7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cG7.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG7_2
    have hle : J.a.gpow.size ≤ J.idx j 8 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cG7 zc_cZ8 hA hm hpc edge_cG7_cZ8_2
      r2 x2 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG7_5
    have hle : J.a.gpow.size ≤ J.idx j 8 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cG7 tc_cT8 hA hm hpc edge_cG7_cT8_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG7_6
    have hlt : J.idx j 8 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false
        ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cG7 gc_cG8 hA hm hpc edge_cG7_cG8_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cZ7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cZ7 (hp : Placed code k) (hJ : Start J) : StepOk k J 44 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ7 (LkAt J 7 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ7.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 20 4).eval (cZ7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cZ7.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (Sym.load 13 0 8).eval (cZ7.envAt k g st.data) = J.gw j 7 := load13 rfl hF
  refine walkJ hp hJ loop_cZ7.cut hA wZ7 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cZ7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ7_0
    have hlt : J.idx j 8 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cZ7 gc_cG8 hA hm hpc edge_cZ7_cG8_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cZ7.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ7_3
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cZ7 zc_cZ8 hA hm hpc edge_cZ7_cZ8_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ7_6
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cZ7 tc_cT8 hA hm hpc edge_cZ7_cT8_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

/-- **`cM7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cM7 (hp : Placed code k) (hJ : Start J) : StepOk k J 46 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM7 (LkAt J 7 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM7.cut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 20 4).eval (cM7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cM7.cut hJ rfl hA hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (redS (.var 100) (.var 102)).eval (cM7.envAt k g st.data) = J.gw j 7 := redS_word hF
  refine walkJ hp hJ loop_cM7.cut hA wM7 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      fun _ ⟨_, hcs, _⟩ => (no_panic hJ loop_cM7.cut hC hix (eval_hi16L hix h32) h32 hcs (by decide +kernel)).elim,
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM7_0
    have hlt : J.idx j 8 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cM7 gc_cG8 hA hm hpc edge_cM7_cG8_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide)
          (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact (once_cond hJ loop_cM7.cut hC hc.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM7_3
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cM7 zc_cZ8 hA hm hpc edge_cM7_cZ8_3
      r3 x3 (by decide) a w (by decide) hRI hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide)
          (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM7_6
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false
        ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cM7 tc_cT8 hA hm hpc edge_cM7_cT8_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide)
          (by decide)⟩)

end

end

end ProverAsm.Layout.FillJob.Jump
