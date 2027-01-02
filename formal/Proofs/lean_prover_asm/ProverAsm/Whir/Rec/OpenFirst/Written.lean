module

public import ProverAsm.Whir.Rec.OpenFirst.FillRow
public import ProverAsm.Whir.Rec.OpenFirst.ReadAt
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Contract.Whir.RecImage
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.OpenFirst.Packet
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.Rounds.Start
import ProverAsm.Whir.Rec.OpenLater.Back
import all ProverAsm.Whir.Rec.OpenFirst.FillWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the opened rows are written (x86-64)

`rows_written`: from directive 3293, where `rows` returned (`ReadAt`), to directive 3524 with the opened rows as scalars in a new `Vec` (`RowsWritten`), or to the exit of a refused allocation: the one of the scalars' buffer
is the only one. The state of `Runtime/Witness/Joint/States/RecReadHost.lean` meets the premises on the state.

- `fill_cx`: the loop's constants (`FillCx`) from the cut at its head.
- `rows_written`: the allocation, the loop (`FillRow.lean`), and the words after it.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes UsizesAt VecUsizesAt)
open ProverAsm.Statement.Bus (VecEAt EsAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

theorem site_scalars : (3305, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

/-- The ranges of the frame that the code before the loop writes, and the one after it. -/
def startL : List (Nat × Nat) := [(48, 56), (80, 88), (96, 104), (136, 160), (224, 232), (560, 568), (2552, 2560)]
def endL : List (Nat × Nat) := [(224, 232), (560, 568)]

/-- A word less than zero, as the frame has it. -/
theorem neg_word (x : Nat) : BitVec.ofNat 64 (wordOfInt (-(x : Int))) = 0 - BitVec.ofNat 64 x := by
  unfold wordOfInt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  exact (BitVec.zero_sub _).symm

theorem int_word {x : Int} {y : Nat} (h : x = y) (hy : y < 2 ^ 64) : wordOfInt x = y := by
  subst h
  unfold wordOfInt
  rw [BitVec.ofInt_natCast]
  exact toNat64 hy

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 qc gc rc : Nat} {qp gp rp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

set_option maxHeartbeats 800000 in
/-- **The opened rows of level 0 are written.** -/
theorem rows_written (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : ReadAt rt S σ T pool wp tb cell sc a m0 mQ own qp qc qs v2 σ1 lines gp rp gc rc st.data) (hpc : st.pc = Host.addrOf (k + 3293)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3524) ∧ Reaches s0 st' ∧ ∃ σ' vp, RowsWritten rt S σ T pool wp tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp gc rc st'.data) ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  have hk := h.read.since.kept
  set own1 := [(rp, 8 * rc), (gp, 8 * gc)] ++ own with hown1
  -- The numbers.
  obtain ⟨n, hn⟩ : ∃ n, n = a.nLanes := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = rowWordsOf a.nLanes := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = qs.length := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (leaves a qs).length := ⟨_, rfl⟩
  have n1 : 1 ≤ n ∧ n ≤ 64 := by omega
  have w1 : n ≤ w ∧ w ≤ 64 := by
    rw [hw, ← hn]
    unfold rowWordsOf
    omega
  have n2 : a.nLanes ≤ rowWordsOf a.nLanes := by rw [← hw, ← hn]; exact w1.1
  have w2 : rowWordsOf a.nLanes ≤ 64 := by rw [← hw]; exact w1.2
  have hN1 : 1 ≤ N ∧ N ≤ 1000 := ⟨hN ▸ List.length_pos_of_ne_nil h.some, hN ▸ h.few⟩
  have hlb : 1 ≤ l ∧ l ≤ 2 ^ 28 := by
    have := Deployment.C4.Target.l0Positions_facts a.μ a.ρ a.stack h.some h.range
    have h2 : 2 ^ dom a ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) d2
    exact ⟨hl ▸ this.1, hl ▸ Nat.le_trans this.2.2.2 h2⟩
  have hwl : w * l ≤ 2 ^ 34 := Nat.le_trans (Nat.mul_le_mul w1.2 hlb.2) (by decide)
  have hgl : (groupWords a qs).length = w * l := by rw [groupWords_length, hw, hl]
  -- The kept words.
  have hfx : RecFixed a m0 st.data := fixed_keep (N := recFrame + 8 + 8) h.read.since.frame h.fixed (hk.rsp.trans h.fixed.rsp.symm) (by decide) (by decide)
  have fx : ∀ {o v : Nat}, (o, v) ∈ recFixed a → FrWord m0 o v st.data := fun {o v} hm ↦ by
    have := hfx.words _ hm
    rw [hk.rsp] at this
    exact this
  have x368 : FrWord m0 368 n st.data := fx (by simp [recFixed, hn])
  have x536 : FrWord m0 536 384307168202282325 st.data := fx (by simp [recFixed])
  have x672 : FrWord m0 672 (n % 4) st.data := fx (by simp [recFixed, hn])
  have x736 : FrWord m0 736 64 st.data := fx (by simp [recFixed])
  have x832 : FrWord m0 832 (64 - n) st.data := fx (by simp [recFixed, hn])
  have x920 : FrWord m0 920 (n + 1) st.data := fx (by simp [recFixed, hn])
  have x2624 : FrWord m0 2624 (wordOfInt (64 - n - 1)) st.data := fx (by simp [recFixed, hn])
  have x2632 : FrWord m0 2632 (wordOfInt (-(n % 4 : Nat))) st.data := fx (by simp [recFixed, hn])
  have x2640 : FrWord m0 2640 (n - 1) st.data := fx (by simp [recFixed, hn])
  obtain ⟨⟨⟨rcap, u0, u8, u16, uc⟩, hks⟩, hrc⟩ := h.read.rows
  rw [← fr_off] at u8 u16
  rw [hgl] at u16
  have y264 : FrWord m0 264 rp.toNat st.data := ProverAsm.Bus.X64.wordAt_of_usizeAt u8
  have y272 : FrWord m0 272 (w * l) st.data := ProverAsm.Bus.X64.wordAt_of_usizeAt u16
  have eN : reg st.data .rbp = BitVec.ofNat 64 N := BitVec.eq_of_toNat_eq (by rw [h.read.rbp, toNat64 (by omega), hN])
  have ew : reg st.data .r14 = BitVec.ofNat 64 w := BitVec.eq_of_toNat_eq (by rw [h.read.r14, toNat64 (by omega), hw])
  have el : reg st.data .r12 = BitVec.ofNat 64 l := BitVec.eq_of_toNat_eq (by rw [h.read.r12, toNat64 (by omega), hl])
  have gv : ∀ {A : Cut2} {rs : List (BitVec 64)} {mA d : MachineData} {o v : Nat}, FrWord m0 o v mA → (NativeRustcX64.Sym.var (1000 + o)).eval (A.envAt k (mg m0 mA [] rs []) d) = BitVec.ofNat 64 v := fun {A rs mA d o v} hv ↦ by
    show mg m0 mA [] rs [] (1000 + o) = _
    unfold mg
    rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left]
    exact congrArg _ hv.2
  have noE : ∀ m, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  have hR1 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ own1 := fun b hb ↦ List.mem_cons.mp hb
  -- To the allocation.
  have hM := Mid.start (L := [(16, 24)]) (R := (a.ps, proverStateBytes) :: own1) hk
  have hA : WideAt m0 recFrame [] t93 (mg m0 st.data [] [BitVec.ofNat 64 N, BitVec.ofNat 64 w] []) := rfl
  have g1 := nv_mulv (E := t93.envAt k (mg m0 st.data [] [BitVec.ofNat 64 N, BitVec.ofNat 64 w] []) st.data) (a := .var 18) (b := .var 1736) (m := N) (n := 64) rfl (gv (o := 736) x736)
  have g2 := nv_add (nv_mul g1 8) (nv_mul (nv_mul g1 8) 2)
  have g3 := gv (A := t93) (rs := [BitVec.ofNat 64 N, BitVec.ofNat 64 w]) (d := st.data) (o := 536) x536
  have c1 := nv_lt g1 g3 (by omega) (by decide)
  have c2 := nv_eq g1 g3 (by omega) (by decide)
  refine mid_walk H hM hS8 hp w93 hA (noE _) hpc (us := [736, 536]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨eN, ew, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr
    ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · have := (congrArg₂ and (nv_not c1) (nv_not c2)).symm.trans hl1.2.1.1
    simp at this
    omega
  · have := congrArg BitVec.toNat (g2.symm.trans ((and_same _).symm.trans (cond_zero hl1.2.1.1)))
    rw [toNat64 (by omega)] at this
    exact absurd (show N * 64 * 8 + N * 64 * 8 * 2 = 0 from this) (by omega)
  obtain ⟨hM1, hx1⟩ := mid_leaf (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 24, 32)]) H hAr hM hS8 hA (noE _) hR1 hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (24 * (64 * N)) := (leaf_reg hl1 rfl).trans (g2.trans (by congr 1; omega))
  have hdiN : (reg st1.data .rdi).toNat = 24 * (64 * N) := by rw [hdi1, toNat64 (by omega)]
  have hsi1 : (reg st1.data .rsi).toNat = 8 := by rw [leaf_reg hl1 (v := .lit 8) rfl]; rfl
  have z16 : FrWord m0 16 w st1.data := by
    have := wide_fr hA hl1 (o := 16) (v := .var 19) rfl
    rwa [show (NativeRustcX64.Sym.eval (t93.envAt k (mg m0 st.data [] [BitVec.ofNat 64 N, BitVec.ofNat 64 w] []) st.data) (.var 19)).toNat = w from toNat64 (by omega)] at this
  have hk1 := hM1.kept
  refine lib_step (halloc σ1) hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdiN]; omega, by rw [hsi1]; exact ⟨3, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (3305 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdiN, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  have f12 := hM1.frame.trans hf2
  have s12 := hM1.same.trans hs2
  obtain ⟨vp, hvp⟩ : ∃ vp, vp = reg st2.data .rax := ⟨_, rfl⟩
  rw [← hvp] at hcase
  have r13 : reg st2.data .r13 = BitVec.ofNat 64 (N * 64) := (hsv2 .r13 rfl).trans ((leaf_reg hl1 rfl).trans g1)
  have rbp2 : reg st2.data .rbp = BitVec.ofNat 64 N := (hsv2 .rbp rfl).trans (leaf_reg hl1 (v := .var 18) rfl)
  have r122 : reg st2.data .r12 = BitVec.ofNat 64 l := (hsv2 .r12 rfl).trans ((leaf_reg hl1 (v := .reg .r12) rfl).trans el)
  have r152 : reg st2.data .r15 = gp := (hsv2 .r15 rfl).trans ((leaf_reg hl1 (v := .reg .r15) rfl).trans h.read.r15)
  have r142 : reg st2.data .r14 = 8 := (hsv2 .r14 rfl).trans (leaf_reg hl1 (v := .lit 8) rfl)
  have v2 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear ([(16, 24)] ++ []) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st2.data := fun hw hc ho ↦ f12.frWord hw hc ho
  have wd16 : FrWord m0 16 w st2.data := hf2.frWord z16 (by decide) (by decide)
  have w264 := v2 y264 (by decide) (by decide)
  have w272 := v2 y272 (by decide) (by decide)
  have w368 := v2 x368 (by decide) (by decide)
  have w40 := v2 h.read.words.queries (by decide) (by decide)
  let rs2 : List (BitVec 64) := [vp, BitVec.ofNat 64 (N * 64), BitVec.ofNat 64 N, BitVec.ofNat 64 l, gp]
  have hA2 : WideAt m0 recFrame [] t06 (mg m0 st2.data [] rs2 []) := rfl
  let E2 := t06.envAt k (mg m0 st2.data [] rs2 []) st2.data
  rcases hcase with ⟨h0, why, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · -- The allocation was refused.
    have hM2 := Mid.start (L := startL) (R := (a.ps, proverStateBytes) :: own1) hk2
    have no : ∀ {c : Bool}, SBool.eval E2 (.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)) = c → c = true := fun hc ↦ by
      rw [← hc]
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 vp vp) 0 = true
      rw [and_same, h0]
      decide
    refine mid_walk H hM2 hS8 hp w06 hA2 (noE _) hpc2 (us := [16, 264, 272, 72, 368, 40]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hvp.symm, r13, rbp2, r122, r152, trivial⟩ trivial trivial
      trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ (.refl st2) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd (no hl3.2.1.2.1) (by decide), fun st3 hl3 _ ↦ absurd (no hl3.2.1.2.2.1) (by decide),
        fun st3 hl3 _ ↦ absurd (no hl3.2.1.2.2.1) (by decide), trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr hM2 hS8 hA2 (noE _) hR1 hl3 rfl (by omega) rfl rfl trivial
    have hM3' := Mid.start (L := startL) (R := (a.ps, proverStateBytes) :: own1) hM3.kept
    have hA3 : WideAt m0 recFrame [] t16 (mg m0 st3.data [] [] []) := rfl
    refine mid_walk H hM3' hS8 hp w16 hA3 (noE _) hl3.2.2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨(leaf_reg hl3 (v := .reg .r14) rfl).trans r142, trivial⟩ trivial trivial trivial
      ⟨rfl, trivial⟩ hr3 ⟨fun st4 hl4 hr4 ↦ ?_, trivial⟩
    refine .done _ (.inr (rec_lib (fails := (· = 0)) site_scalars rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 (hvp ▸ h0) hr4 (.inl ⟨hl4.2.2.1, ?_, why⟩)))
    rw [leaf_reg hl4 (v := .lit 8) rfl]
    exact (show BitVec.ofNat 64 8 ≠ 0 by decide)
  -- The buffer of the scalars.
  have hM2 := Mid.start (L := startL) (R := (a.ps, proverStateBytes) :: own1) hk2
  have hR2 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (vp, 24 * (64 * N)) :: own1 := fun b hb ↦ (hR1 b hb).imp_right (List.mem_cons_of_mem _)
  have q0 : SBool.eval E2 (.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)) ≠ true := fun hc ↦ h0 ((and_same vp).symm.trans (cond_zero hc))
  have q1 := nv_eq (E := E2) (a := .bin .and .W64 (.var 20) (.var 20)) (b := .lit 0) (x := N) (y := 0) ((and_same _).trans rfl) rfl (by omega) (by decide)
  have g16 := gv (A := t06) (rs := rs2) (d := st2.data) wd16
  have g368 := gv (A := t06) (rs := rs2) (d := st2.data) w368
  have q2 := nv_lt g16 g368 (by omega) (by omega)
  refine mid_walk H hM2 hS8 hp w06 hA2 (noE _) hpc2 (us := [16, 264, 272, 72, 368, 40]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hvp.symm, r13, rbp2, r122, r152, trivial⟩ trivial trivial
    trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ absurd hl3.2.1.1 q0, fun st3 hl3 _ ↦ absurd (isT q1 hl3.2.1.1) (by omega), fun st3 hl3 _ ↦ absurd (isT q2 hl3.2.1.1) (by omega),
      fun st3 hl3 hr3 ↦ ?_, trivial⟩
  obtain ⟨hM3, -⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(0, 56, 64), (0, 88, 96), (0, 104, 112), (0, 144, 168), (0, 232, 240), (0, 568, 576), (0, 2560, 2568)]) H hAr hM2 hS8 hA2 (noE _) hR2 hl3 rfl (by omega) rfl rfl
    ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  have hk3 := hM3.kept
  have f13 := f12.trans hM3.frame
  have s13 := s12.trans hM3.same
  have v3 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear (([(16, 24)] ++ []) ++ startL) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st3.data := fun hw hc ho ↦ f13.frWord hw hc ho
  have wr : ∀ {o x : Nat} {v : NativeRustcX64.Sym}, hasWord t06 w06.S3 0 (o + 8) v = true → v.eval E2 = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st3.data := fun {o x v} h1 h2 h3 ↦ by
    have := wide_fr hA2 hl3 h1
    rwa [show (NativeRustcX64.Sym.eval E2 v).toNat = x from by rw [h2, toNat64 h3]] at this
  have t16' : FrWord m0 16 w st3.data := hM3.frame.frWord wd16 (by decide) (by decide)
  have e48 : (NativeRustcX64.Sym.bin .add .W64 (.var 1040) (.bin .mul .W64 (.var 20) (.lit 8))).eval E2 = qp + BitVec.ofNat 64 (8 * N) := by
    refine pv_add (i := 0) (j := N * 8) (p := qp) ?_ (nv_mul (a := .var 20) (E := E2) rfl 8) (by omega)
    rw [BitVec.add_zero]
    refine (gv (A := t06) (rs := rs2) (d := st2.data) w40).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have t48 : BitVec.ofNat 64 (fv m0 st3.data 48) = qp + BitVec.ofNat 64 (8 * N) := by
    have := (wide_fr hA2 hl3 (o := 48) (v := .bin .add .W64 (.var 1040) (.bin .mul .W64 (.var 20) (.lit 8))) rfl).2
    show BitVec.ofNat 64 (wordOf st3.data.dmem (slot m0 recFrame 48) 8) = _
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact e48
  have t80 : FrWord m0 80 N st3.data := wr (v := .var 20) rfl rfl (by omega)
  have t96 : FrWord m0 96 (8 * w) st3.data := wr (v := .bin .mul .W64 (.var 1016) (.lit 8)) rfl ((nv_mul g16 8).trans (by rw [Nat.mul_comm])) (by omega)
  have t136 : FrWord m0 136 (64 * N) st3.data := wr (v := .var 19) rfl (by show BitVec.ofNat 64 (N * 64) = _; rw [Nat.mul_comm]) (by omega)
  have t144 : FrWord m0 144 vp.toNat st3.data := wide_fr hA2 hl3 (v := .var 18) rfl
  have t224 : FrWord m0 224 rp.toNat st3.data := wr (v := .var 1264) rfl (gv w264) (BitVec.isLt _)
  have t560 : FrWord m0 560 (w * l) st3.data := wr (v := .var 1272) rfl (gv w272) (by omega)
  have hvp8 : vp.toNat % 8 = 0 := hal8
  have vb := hk3.la.2.2 _ (hk3.own.live (vp, 24 * (64 * N)) List.mem_cons_self)
  -- What the loop reads.
  have same3 : ∀ {p : BitVec 64} {c x : Nat}, (p, c) ∈ own1 → x ≤ c → Eqs st.data.dmem st3.data.dmem p x := fun hb hx ↦ Eqs.ofOwn s13 (.inr ⟨_, List.mem_cons_of_mem _ hb, rfl, hx⟩)
  have mq : (qp, qc) ∈ own1 := by simp [hown1, h.queries.1]
  have mg' : (gp, 8 * gc) ∈ own1 := by simp [hown1]
  have mr : (rp, 8 * rc) ∈ own1 := by simp [hown1]
  obtain ⟨⟨gcap, p0', p8, p16, ple, -⟩, hus⟩ := h.read.positions.1
  have hgcap : gcap = gc := by
    rw [← (ProverAsm.Bus.X64.wordAt_of_usizeAt p0').2, ← (ProverAsm.Bus.X64.wordAt_of_usizeAt h.read.positions.2).2]
  have hrcap : rcap = rc := by
    rw [← (ProverAsm.Bus.X64.wordAt_of_usizeAt u0).2, ← (ProverAsm.Bus.X64.wordAt_of_usizeAt hrc).2]
  have hrl : w * l ≤ rc := by rw [← hgl, ← hrcap]; exact uc.1
  have hQs : UsizesAt st.data.dmem qp qs := (Eqs.ofOwn h.read.since.same (.inr ⟨(qp, qc), List.mem_cons_of_mem _ h.queries.1, rfl, h.queries.2.1⟩)).usizes h.queries.2.2.1
  have hQ3 := usizesAt_has ((same3 mq h.queries.2.1).usizes hQs)
  have hX3 := usizesAt_has ((same3 mg' (by rw [← hgcap]; omega)).usizes hus)
  have hG3 := ks_has (d := st3.data) ((same3 mr (by rw [hgl]; omega)).ks hks)
  rw [← hN] at hQ3
  rw [← hl] at hX3
  rw [hgl] at hG3
  have hnps : (vp, 24 * (64 * N)) ∉ (a.ps, proverStateBytes) :: own1 := fun hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ by
    have e1 : vp = a.ps := congrArg Prod.fst e
    exact hk3.own_ps H List.mem_cons_self (inRange_self (a := vp) vb.2.2.2.2.1) (e1 ▸ inRange_self (by decide))) hno
  obtain ⟨L1, L2⟩ := leaf_of (a := a) (qs := qs)
  let idx : Nat → Nat := fun t ↦ (leaves a qs).idxOf (qs.getD t 0)
  have hidx : ∀ t (ht : t < qs.length), idx t < (leaves a qs).length ∧ ∀ h' : idx t < (leaves a qs).length, (leaves a qs)[idx t] = qs[t] := fun t ht ↦ by
    have hm := L2 _ (List.getElem_mem ht)
    have e : qs.getD t 0 = qs[t] := List.getD_eq_getElem _ _ ht
    refine ⟨?_, fun h' ↦ ?_⟩
    · show List.idxOf (qs.getD t 0) _ < _
      rw [e]
      exact List.idxOf_lt_length_of_mem hm
    · have := List.getElem_idxOf (x := qs.getD t 0) (xs := leaves a qs) h'
      exact this.trans e
  have C : FillCx a.ps m0 st3.data ((vp, 24 * (64 * N)) :: own1) own1 qp gp rp vp qc (8 * gc) (8 * rc) (fun i ↦ qs.getD i 0) (fun i ↦ (leaves a qs).getD i 0) (fun i ↦ ((groupWords a qs).getD i 0).lane.toNat) idx l n w N := {
    hQ := hQ3
    hX := hX3
    hG := hG3
    bQ := ⟨mq, by rw [hN]; exact h.queries.2.1⟩
    bX := ⟨mg', by rw [← hgcap, hl]; omega⟩
    bG := ⟨mr, by omega⟩
    bV := ⟨List.mem_cons_self, hnps⟩
    hR := fun b hb ↦ List.mem_cons_of_mem _ hb
    sizes := ⟨n1.1, w1.1, w1.2, hN1.1, hN1.2, hlb.1, hlb.2⟩
    mono := fun i j hij hj ↦ by
      rw [hl] at hj
      show (leaves a qs).getD i 0 < (leaves a qs).getD j 0
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
      exact List.pairwise_iff_getElem.mp L1 i j _ _ hij
    mem := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hidx t (by omega)
      refine ⟨by omega, ?_⟩
      show (leaves a qs).getD (idx t) 0 = qs.getD t 0
      rw [List.getD_eq_getElem _ _ h1, h2 h1, List.getD_eq_getElem _ _ (by omega)]
    f16 := t16'.2
    f48 := t48
    f96 := t96.2
    f136 := t136.2
    f224 := by rw [show fv m0 st3.data 224 = rp.toNat from t224.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    f560 := t560.2
    f672 := (v3 x672 (by decide) (by decide)).2
    f736 := (v3 x736 (by decide) (by decide)).2
    f832 := (v3 x832 (by decide) (by decide)).2
    f920 := (v3 x920 (by decide) (by decide)).2
    f2624 := fun hlt ↦ ((v3 x2624 (by decide) (by decide)).2).trans (int_word (by omega) (by omega))
    f2632 := by rw [show fv m0 st3.data 2632 = _ from (v3 x2632 (by decide) (by decide)).2, neg_word]
    f2640 := (v3 x2640 (by decide) (by decide)).2 }
  have e13 : (NativeRustcX64.Sym.var 1040).eval E2 = qp + BitVec.ofNat 64 (8 * 0) := by
    rw [Nat.mul_zero, BitVec.add_zero]
    refine (gv (A := t06) (rs := rs2) (d := st2.data) w40).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hAt : FillAt rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((vp, 24 * (64 * N)) :: own1) own1 st3.data qp gp vp
      (fillVal n w (fun i ↦ ((groupWords a qs).getD i 0).lane.toNat) idx) l n w N 0 (64 * 0) (64 * 0) st3.data := {
    mid := Mid.start hk3
    r12 := leaf_reg hl3 (v := .var 21) rfl
    r15 := leaf_reg hl3 (v := .var 22) rfl
    rax := leaf_reg hl3 (v := .var 18) rfl
    rbp := (leaf_reg hl3 rfl).trans ((nv_shl (nv_sub g16 g368 (by omega)) (n := 3) (by decide)).trans (by congr 1; omega))
    r13 := (leaf_reg hl3 (v := .var 1040) rfl).trans e13
    r14 := (leaf_reg hl3 (v := .lit 0) rfl).trans rfl
    out := fun j hj ↦ absurd hj (Nat.not_lt_zero _)
    le := Nat.zero_le _ }
  refine rows_all H hAr hS8 hp C (fun st4 hpc4 h4 h152 hr4 ↦ ?_) N 0 (Nat.zero_add N) hN1.1 st3 hl3.2.2 hAt hr3
  -- After the loop.
  have f14 := f13.trans h4.mid.frame
  have s14 := s13.trans h4.mid.same
  have v4 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear ((([(16, 24)] ++ []) ++ startL) ++ loopL) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st4.data := fun hw hc ho ↦ f14.frWord hw hc ho
  have u4 : ∀ {o v : Nat}, FrWord m0 o v st3.data → clear loopL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st4.data := fun hw hc ho ↦ h4.mid.frame.frWord hw hc ho
  have hM4 := Mid.start (L := endL) (R := (a.ps, proverStateBytes) :: own1) h4.mid.kept
  have hA4 : WideAt m0 recFrame [] t13 (mg m0 st4.data [] [0, 0, BitVec.ofNat 64 (64 * N)] []) := rfl
  refine mid_walk H hM4 hS8 hp w13 hA4 (noE _) hpc4 (us := [264, 272, 1648, 80]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h4.r14, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ hr4
    ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  obtain ⟨hM5, hx5⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := [(0, 232, 240), (0, 568, 576)]) H hAr hM4 hS8 hA4 (noE _) hR2 hl5 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  have f15 := f14.trans hM5.frame
  have s15 := s14.trans hM5.same
  have v5 : ∀ {o v : Nat}, FrWord m0 o v st.data → clear (((([(16, 24)] ++ []) ++ startL) ++ loopL) ++ endL) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st5.data := fun hw hc ho ↦ f15.frWord hw hc ho
  have u5 : ∀ {o v : Nat}, FrWord m0 o v st3.data → clear (loopL ++ endL) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st5.data := fun hw hc ho ↦ (h4.mid.frame.trans hM5.frame).frWord hw hc ho
  have same5 : ∀ {p : BitVec 64} {c x : Nat}, (p, c) ∈ own1 → x ≤ c → Eqs st.data.dmem st5.data.dmem p x := fun hb hx ↦ Eqs.ofOwn s15 (.inr ⟨_, List.mem_cons_of_mem _ hb, rfl, hx⟩)
  have hz5 : Has (3 * (64 * N)) (fillVal n w (fun i ↦ ((groupWords a qs).getD i 0).lane.toNat) idx) vp st5.data := h4.out.same fun i hi ↦ hx5 _ (C.off H h4.mid (by omega)).1 fun p hp j r _ e ↦ by cases e
  have hlen : (zeroRows a qs).length = 64 * N := by rw [hN]; exact zeroRows_length (by omega) n2 w2 d6 h.range
  have vb5 := hM5.kept.la.2.2 _ (hM5.kept.own.live (vp, 24 * (64 * N)) List.mem_cons_self)
  have hes : EsAt st5.data.dmem vp (zeroRows a qs) := by
    refine ⟨by rw [hlen]; exact vb5.2.1, es_of_has (fun j hj ↦ ?_) (by rw [hlen]; exact vb5.1)⟩
    rw [hlen] at hj
    rw [hz5 j hj]
    have hj3 : j / 3 = 64 * (j / 3 / 64) + j / 3 % 64 := by omega
    have ht : j / 3 / 64 < qs.length := by omega
    obtain ⟨i1, i2⟩ := hidx _ ht
    have key := zeroRows_at (by omega) n2 w2 d6 h.range ht (Nat.mod_lt (j / 3) (by decide : 0 < 64)) i1 (i2 i1)
    rw [← hj3, ← hw, ← hn] at key
    unfold fillVal laneVal eWords
    rw [key]
    by_cases h3 : j % 3 = 0
    · rw [ite_eq_left h3, h3]
      split <;> rfl
    · rw [ite_eq_right h3]
      have h3 : j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases h3 with h3 | h3 <;> rw [h3] <;> split <;> rfl
  refine .done _ (.inl ⟨hl5.2.2, hr5, σ2, vp, ?_⟩)
  have c136 : UsizeAt st5.data.dmem (fr m0 136) (64 * N) := ProverAsm.Bus.X64.usizeAt_of_wordAt (u5 t136 (by decide) (by decide)) (by omega)
  have c144 : UsizeAt st5.data.dmem (off (fr m0 136) 8) vp.toNat := by
    rw [← fr_off]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt (u5 t144 (by decide) (by decide)) (BitVec.isLt _)
  have c152 : UsizeAt st5.data.dmem (off (fr m0 136) 16) (64 * N) := by
    rw [← fr_off]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt (hM5.frame.frWord h152 (by decide) (by decide)) (by omega)
  have g5 : ∀ {o v : Nat}, FrWord m0 o v st4.data → (NativeRustcX64.Sym.var (1000 + o)).eval (t13.envAt k (mg m0 st4.data [] [0, 0, BitVec.ofNat 64 (64 * N)] []) st4.data) = BitVec.ofNat 64 v := gv
  have cutlt : cutOf (dom a) < 64 := by unfold cutOf; split <;> omega
  exact {
    since := ⟨by rw [← hN]; exact hM5.kept, (h.read.since.frame.trans f15).mono (by decide), h.read.since.same.trans (s15.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦
      List.mem_cons_of_mem _ (by simp [hown1, hb]))⟩
    words := {
      span := ⟨v5 h.read.words.span.1 (by decide) (by decide), v5 h.read.words.span.2 (by decide) (by decide)⟩
      value2 := v5 h.read.words.value2 (by decide) (by decide)
      queries := v5 h.read.words.queries (by decide) (by decide)
      nodes := v5 h.read.words.nodes (by decide) (by decide)
      cut := v5 h.read.words.cut (by decide) (by decide)
      leaves := v5 h.read.words.leaves (by decide) (by decide) }
    positions := ⟨⟨(f15.fr (o := 336) (n := 24) (by decide) (by decide)).vec h.read.positions.1.1, (same5 mg' (by rw [← hgcap]; omega)).usizes hus⟩, (f15.fr (o := 336) (n := 8) (by decide) (by decide)).usize h.read.positions.2⟩
    rows := ⟨⟨(f15.fr (o := 256) (n := 24) (by decide) (by decide)).vec h.read.rows.1.1, (same5 mr (by rw [hgl]; omega)).ks hks⟩, (f15.fr (o := 256) (n := 8) (by decide) (by decide)).usize hrc⟩
    scalars := ⟨⟨⟨64 * N, c136, c144, by rw [hlen]; exact c152, by rw [hlen], by omega, h0, hvp8⟩, hes⟩, by rw [← hN]; exact c136⟩
    rowsPtr := by
      have := wide_fr hA4 hl5 (o := 224) (v := .var 1264) rfl
      rw [g5 (v4 y264 (by decide) (by decide)), toNat64 (BitVec.isLt _)] at this
      exact this
    rowsLen := by
      have := wide_fr hA4 hl5 (o := 560) (v := .var 1272) rfl
      rw [g5 (v4 y272 (by decide) (by decide)), toNat64 (by omega)] at this
      rw [hgl]
      exact this
    row := by rw [← hw]; exact u5 t16' (by decide) (by decide)
    count := by rw [← hN]; exact u5 t80 (by decide) (by decide)
    rbp := by rw [leaf_reg hl5 (v := .var 1080) rfl, g5 (u4 t80 (by decide) (by decide)), toNat64 (by omega), hN]
    r12 := by rw [leaf_reg hl5 (v := .var 2648) rfl, g5 (v4 h.read.words.cut (by decide) (by decide)), toNat64 (by omega)]
    r14 := by rw [leaf_reg hl5 (v := .var 20) rfl, ← hN]; exact toNat64 (by omega) }

end

#guard_axioms rows_written

end ProverAsm.Whir.Rec.OpenFirst
