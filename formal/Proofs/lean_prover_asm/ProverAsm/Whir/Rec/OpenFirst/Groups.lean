module

public import ProverAsm.Whir.Rec.OpenFirst.Stay
public import ProverAsm.Whir.Rec.OpenFirst.Mid8
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.OpenFirst.Calls
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Bus.X64.Kit
import all ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the groups of the queries (x86-64)

`groups_read`: from directive 3524, where the opened rows are written (`RowsWritten`), the code calls `CutTree::groups` and comes to directive 3725 where the tree is not cut (`TreeAt`, with no local tree), or to
directive 3557 where it is (`GroupsAt`); or the process ends at the refused allocation inside `groups`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes UsizesAt VecUsizesAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Merkle (flatStart)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

/-- A word of the frame, as a template has it. -/
theorem gvw [Host] {A : Cut2} {es : List (BitVec 64 × Nat)} {rs ws : List (BitVec 64)} {m0 mA d : MachineData} {k o v : Nat} (hv : FrWord m0 o v mA) :
    (NativeRustcX64.Sym.var (1000 + o)).eval (A.envAt k (mg m0 mA es rs ws) d) = BitVec.ofNat 64 v := by
  show mg m0 mA es rs ws (1000 + o) = _
  unfold mg
  rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left]
  exact congrArg _ hv.2

/-- A shift by the low six bits of a small number, as the code makes it. -/
theorem nv_shlc [Host] {env : Env} {x y : NativeRustcX64.Sym} {m c : Nat} (hx : x.eval env = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 c) (hc : c ≤ 8) :
    (NativeRustcX64.Sym.bin .shl .W64 x (.bin .and .W32 (.un .trunc .W32 y) (.lit 63))).eval env = BitVec.ofNat 64 (m * 2 ^ c) := by
  have e : (NativeRustcX64.Sym.bin .and .W32 (.un .trunc .W32 y) (.lit 63)).eval env = BitVec.ofNat 64 c := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (y.eval env)) (BitVec.ofNat 64 63) = _
    rw [hy]
    interval_cases c <;> rfl
  refine Eq.trans ?_ (nv_shl hx (n := c) (by omega))
  show BinOp.apply .shl .W64 (x.eval env) _ = BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 c)
  rw [e]

/-- A number tested against itself. -/
theorem nv_self [Host] {env : Env} {x : NativeRustcX64.Sym} {n : Nat} (h : x.eval env = BitVec.ofNat 64 n) : (NativeRustcX64.Sym.bin .and .W64 x x).eval env = BitVec.ofNat 64 n := (and_same _).trans h

theorem callee_groups : "_RNvMs1_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_7CutTree6groups" ∈ recCallees := callee_of_site 3529 (by decide +kernel) (by decide +kernel)

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 qc gc rc : Nat} {qp gp rp vp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

/-- The ranges of the frame that the code after `groups` writes. -/
def groupL : List (Nat × Nat) := [(48, 56), (120, 128), (168, 176), (200, 208), (248, 256), (440, 448), (792, 800), (1168, 1176), (3136, 3144)]

set_option maxHeartbeats 800000 in
/-- **The groups of the queries are read.** -/
theorem groups_read (hp : Placed recCode k) (hgr : GroupsSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (h : RowsWritten rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp gc rc st.data) (hpc : st.pc = Host.addrOf (k + 3524)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ ∃ σ' wp wc, (st'.pc = Host.addrOf (k + 3725) ∧ TreeAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp wp 1 gc rc wc st'.data) ∨
      (st'.pc = Host.addrOf (k + 3557) ∧ GroupsAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp wp gc rc wc st'.data)) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  have hk := h.since.kept
  set own1 := [(vp, 24 * (64 * qs.length)), (rp, 8 * rc), (gp, 8 * gc)] ++ own with hown1
  -- The numbers.
  obtain ⟨c, hc⟩ : ∃ c, c = cutOf (dom a) := ⟨_, rfl⟩
  have hc' : c = 0 ∨ c = 4 := hc ▸ (cut_cases a).imp And.left And.left
  obtain ⟨N, hN⟩ : ∃ N, N = qs.length := ⟨_, rfl⟩
  obtain ⟨j, hj1, hj8, hj, -⟩ := row_bounds d4 d5
  obtain ⟨w, hw⟩ : ∃ w, w = rowWordsOf a.nLanes := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (groupsOf a qs).length := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ groups_pos hC.some
  have hgN : g ≤ 1000 := hg ▸ Nat.le_trans groups_few hC.few
  have hnl : (leaves a qs).length = g * 2 ^ c := by rw [hg, hc]; exact leaves_length
  have hn16 : g * 2 ^ c ≤ 16000 := by rcases hc' with h | h <;> rw [h] <;> omega
  have hN0 : N ≤ 1000 := hN ▸ hC.few
  have hgl : (groupWords a qs).length = w * (g * 2 ^ c) := by rw [groupWords_length, hw, hnl]
  have hwn : w * (g * 2 ^ c) ≤ 64 * 16000 := Nat.mul_le_mul (by omega) hn16
  -- The call of `groups`.
  have eN : reg st.data .rbp = BitVec.ofNat 64 N := BitVec.eq_of_toNat_eq (by rw [h.rbp, toNat64 (by omega), hN])
  have ec : reg st.data .r12 = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by rw [h.r12, toNat64 (by omega), hc])
  have hR1 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ own1 := fun b hb ↦ List.mem_cons.mp hb
  have hM := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: own1) hk
  have hA : Mid8At m0 [] t24 (mg m0 st.data [] [BitVec.ofNat 64 N, BitVec.ofNat 64 c] []) := rfl
  refine mid_walk8 H hAr hM hS8 hp x24 hA extra_nil .nil hpc (us := [40]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨eN, ec, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr
    ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hM hS8 hA extra_nil .nil hR1 hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
  have hk1 := hM1.kept
  have hdi1 : reg st1.data .rdi = fr m0 288 := (leaf_reg hl1 rfl).trans (ptr8 hA 288)
  have hsi1 : (reg st1.data .rsi).toNat = c := by rw [leaf_reg hl1 (v := .var 19) rfl]; exact toNat64 (by omega)
  have hdx1 : reg st1.data .rdx = qp := by
    rw [leaf_reg hl1 (v := .var 1040) rfl, gvw h.words.queries, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcx1 : (reg st1.data .rcx).toNat = qs.length := by rw [leaf_reg hl1 (v := .var 18) rfl, ← hN]; exact toNat64 (by omega)
  have mq : (qp, qc) ∈ own1 := by simp [hown1, hC.queries.1]
  have hQs : UsizesAt st1.data.dmem qp qs := (Eqs.ofOwn (h.since.same.trans (hM1.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (by simp [hown1, hb])))
    (.inr ⟨(qp, qc), List.mem_cons_of_mem _ hC.queries.1, rfl, hC.queries.2.1⟩)).usizes hC.queries.2.2.1
  have hqb : BufOk own1 (qp, 8 * qs.length) := ⟨⟨qc, hC.queries.2.1, mq⟩, hC.queries.2.2.2, by show 0 < 8 * _; have := List.length_pos_of_ne_nil hC.some; omega⟩
  refine call_step (hgr σ1 (treeOf a) qs) hl1.2.2.1 (positions_pre H hAr hk1 hSr (o := 288) (by decide) hdi1 (hsi1.trans hc) (by show cutOf (dom a) < 64; omega) hdx1 hcx1 hQs hqb) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_sub callee_groups hr1 hl1.2.2.1 h1 h2)
  obtain ⟨σ2, wp, wc, hk2, hf2, hs2, hgv, hgc, hgn, hsv2⟩ := list_back H hAr hk1 hSr (o := 288) (by decide) hdi1 hsp2 hq2
  have hret2 : retOf st1.data = Host.addrOf (k + 3530) := hl1.2.2.2
  rw [hret2] at hpc2
  have hgv : VecUsizesAt st2.data.dmem (fr m0 288) wp (groupsOf a qs) := hgv
  obtain ⟨v1, v3, v4⟩ := vec_cap hgv.1 hgc
  obtain ⟨⟨_, -, g8, g16, -⟩, hgu⟩ := hgv
  rw [← fr_off] at g8 g16
  have f12 := hM1.frame.trans hf2
  have s12 := hM1.same.trans hs2
  have z288 : FrWord m0 288 wc st2.data := ProverAsm.Bus.X64.wordAt_of_usizeAt hgc
  have z296 : FrWord m0 296 wp.toNat st2.data := ProverAsm.Bus.X64.wordAt_of_usizeAt g8
  have z304 : FrWord m0 304 g st2.data := hg ▸ ProverAsm.Bus.X64.wordAt_of_usizeAt g16
  have v2w : ∀ {o v : Nat}, FrWord m0 o v st.data → clear ([] ++ [(288, 288 + 24)]) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st2.data := fun hw hc ho ↦ f12.frWord hw hc ho
  have z560 : FrWord m0 560 (w * (g * 2 ^ c)) st2.data := hgl ▸ v2w h.rowsLen (by decide) (by decide)
  have z16 : FrWord m0 16 w st2.data := hw ▸ v2w h.row (by decide) (by decide)
  have hfx : RecFixed a m0 st.data := fixed_keep (N := recFrame + 8 + 8) h.since.frame hC.fixed (hk.rsp.trans hC.fixed.rsp.symm) (by decide) (by decide)
  have z7824 : FrWord m0 7824 a.ps.toNat st2.data := v2w (by
    have := hfx.words (7824, a.ps.toNat) (by simp [recFixed])
    rw [hk.rsp] at this
    exact this) (by decide) (by decide)
  have hwc : wc < 2 ^ 64 := z288.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  have r122 : reg st2.data .r12 = BitVec.ofNat 64 c := (hsv2 .r12 rfl).trans ((leaf_reg hl1 (v := .var 19) rfl))
  have rbp2 : reg st2.data .rbp = BitVec.ofNat 64 N := (hsv2 .rbp rfl).trans ((leaf_reg hl1 (v := .var 18) rfl))
  -- After the call.
  have hR2 : ∀ b ∈ (a.ps, proverStateBytes) :: (wp, 8 * wc) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (wp, 8 * wc) :: own1 := fun b hb ↦ List.mem_cons.mp hb
  have hM2 := Mid.start (L := groupL) (R := (a.ps, proverStateBytes) :: (wp, 8 * wc) :: own1) hk2
  let rs2 : List (BitVec 64) := [0, BitVec.ofNat 64 c]
  have hA2 : Mid8At m0 [] t30 (mg m0 st2.data [] rs2 []) := rfl
  let E2 := t30.envAt k (mg m0 st2.data [] rs2 []) st2.data
  have e1 := nv_shlc (env := E2) (y := .var 19) (gvw z304) rfl (show c ≤ 8 by omega)
  have q1 := nv_not (nv_eq (gvw z560) (nv_mulv e1 (gvw z16)) (by omega) (by rw [Nat.mul_comm]; omega))
  have q2 := nv_eq (E := E2) (a := .bin .and .W64 (.var 19) (.var 19)) (b := .lit 0) (x := c) (y := 0) (nv_self rfl) rfl (by omega) (by decide)
  have q3 := nv_eq (E := E2) (b := .lit 0) (y := 0) (nv_self e1) rfl (by omega) (by decide)
  have hn0 : g * 2 ^ c ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hg0 (Nat.two_pow_pos _))
  have hmul : w * (g * 2 ^ c) = g * 2 ^ c * w := Nat.mul_comm _ _
  refine mid_walk8 H hAr hM2 hS8 hp x30 hA2 extra_nil .nil hpc2 (us := [7824, 288, 296, 304, 560, 16]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨r122, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ absurd hmul (isT q1 hl3.2.1.1), fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd (isT q3 hl3.2.1.1) hn0, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  all_goals
    have hf3 : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((wp, 8 * wc) :: own1) st2.data groupL ((a.ps, proverStateBytes) :: (wp, 8 * wc) :: own1) recFrame st3.data := by
      first
      | exact (mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 56, 64), (0, 128, 136), (0, 176, 184), (0, 208, 216), (0, 256, 264), (0, 448, 456), (0, 800, 808), (0, 1176, 1184), (0, 3144, 3152)]) H hAr hM2 hS8 hA2 extra_nil
          .nil hR2 hl3 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩,
          .inl ⟨rfl, by decide⟩, trivial⟩).1
    have wr : ∀ {o x : Nat} {v : NativeRustcX64.Sym}, FrWord m0 o (v.eval E2).toNat st3.data → v.eval E2 = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st3.data := fun {o x v} h1 h2 h3 ↦ by
      rwa [h2, toNat64 h3] at h1
    have s13 := (s12.sub fun b hb ↦ hb).trans (hf3.same.sub fun b (hb : b ∈ (a.ps, proverStateBytes) :: own1) ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    have f13 := f12.trans hf3.frame
    have hstay : Stay a m0 qs v2 gp rp vp gc rc st3.data := Stay.keep (m := st.data) ⟨h.words.span, h.words.value2, h.words.nodes, h.words.leaves, h.positions, h.rows, h.scalars, h.count, h.r14⟩ f13 (by decide) s13
      (by simp [hown1]) (by simp [hown1]) (by simp [hown1]) (hf3.r14.trans ((hsv2 .r14 rfl).trans hM1.r14))
    have hgrp : GroupVec a m0 qs wp wc st3.data := {
      cap := wr (fr8 hA2 hl3 (o := 792) (v := .var 1288) rfl) (gvw z288) hwc
      ptr := wr (fr8 hA2 hl3 (o := 200) (v := .var 1296) rfl) (gvw z296) (BitVec.isLt _)
      len := hg ▸ wr (fr8 hA2 hl3 (o := 248) (v := .var 1304) rfl) (gvw z304) (by omega)
      cut := hc ▸ wr (fr8 hA2 hl3 (o := 48) (v := .var 19) rfl) rfl (by omega)
      at' := (Eqs.ofOwn hf3.same (.inr ⟨(wp, 8 * wc), by simp, rfl, by show 8 * _ ≤ 8 * _; omega⟩)).usizes hgu
      size := v1 }
    have hlive : Live a m0 qp qs rp st3.data := {
      queries := f13.frWord h.words.queries (by decide) (by decide)
      rowsPtr := f13.frWord h.rowsPtr (by decide) (by decide)
      rowsLen := by rw [← hw, hnl]; exact hf3.frame.frWord z560 (by decide) (by decide)
      row := f13.frWord h.row (by decide) (by decide)
      n := by rw [hnl]; exact wr (fr8 hA2 hl3 (o := 440) (v := .bin .shl .W64 (.var 1304) (.bin .and .W32 (.un .trunc .W32 (.var 19)) (.lit 63))) rfl) e1 (by omega) }
    have hsince : Since rt S σ T pool wp' tb cell sc a m0 mQ own (openBs qs wp vp rp gp wc rc gc) recFrame σ2 lines st3.data := ⟨hf3.kept, (h.since.frame.trans f13).mono (by decide), h.since.same.trans (s13.sub fun b hb ↦
      (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (by simp [hown1, hb]))⟩
  · have hc0 : cutOf (dom a) = 0 := hc ▸ isT q2 hl3.2.1.1
    have hfs : flatStart (leaves a qs).length (cutOf (dom a)) = 0 := by rw [hc0]; exact Nat.sub_self _
    refine .done _ (.inl ⟨hr3, σ2, wp, wc, .inl ⟨hl3.2.2, {
      since := by rw [localBs, ite_eq_left hc0]; exact hsince
      stay := hstay
      groups := hgrp
      live := hlive
      nodesPtr := wr (fr8 hA2 hl3 (o := 168) (v := .lit 1) rfl) rfl (by decide)
      nodesLen := by rw [hfs]; exact wr (fr8 hA2 hl3 (o := 120) (v := .lit 0) rfl) rfl (by decide)
      nodes := fun l hl ↦ absurd hl (by rw [hc0]; exact Nat.not_lt_zero l)
      rbp := by rw [leaf_reg hl3 (v := .reg .rbp) rfl]; show (reg st2.data .rbp).toNat = _; rw [rbp2, toNat64 (by omega), hN]
      r15 := by rw [leaf_reg hl3 (v := .var 8824) rfl, gvw z7824, BitVec.ofNat_toNat, BitVec.setWidth_eq] }⟩⟩)
  · have hc4 : c = 4 := hc'.resolve_left (isF q2 hl3.2.1.2.1)
    refine .done _ (.inl ⟨hr3, σ2, wp, wc, .inr ⟨hl3.2.2, {
      since := hsince
      stay := hstay
      groups := hgrp
      live := hlive
      cut := hc ▸ hc4
      rdx := by rw [leaf_reg hl3 (v := .bin .shl .W64 (.var 1304) (.bin .and .W32 (.un .trunc .W32 (.var 19)) (.lit 63))) rfl, e1, toNat64 (by omega), hnl]
      r13 := by
        rw [leaf_reg hl3 (v := .bin .and .W32 (.un .trunc .W32 (.var 19)) (.lit 63)) rfl]
        show (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 63)).toNat = 4
        rw [hc4]
        decide }⟩⟩)

end

#guard_axioms groups_read

end ProverAsm.Whir.Rec.OpenFirst
