module

public import ProverAsm.Whir.Rec.OpenFirst.RowBlock
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Step
public import ProverAsm.Whir.Rec.Kit.Heap
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The openings of level 0: the list of the rows gets its block (x86-64)

`row_head`: from directive 3754 to the head of the loop over the opened leaves (3817), with the words of the frame that the loop reads. Or the block was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code before the loop writes. -/
def rowL : List (Nat × Nat) := [(0, 8), (40, 48), (96, 104), (128, 136), (176, 184), (216, 224), (360, 368), (528, 536), (3136, 3152)]

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp gp rp : BitVec 64} {l n w N : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
include H hAr hS hp

local notation "Go" => Eventually (step1 Host.exe)

/-- The refused block of 7675. -/
theorem refused_list {lines1 : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines1 own1 st.data) (hpc : st.pc = Host.addrOf (k + 7675))
    (h13 : reg st.data .r13 = BitVec.ofNat 64 8) (hr : Reaches s0 st) (cont : ∀ st', RefusedExit st' → Reaches s0 st' → Go Z st') : Go Z st := by
  have hM := Mid.start (L := []) (R := []) hk
  have hA : Mid8At m0 [] u75 (mg m0 st.data [] [reg st.data .r12] []) := rfl
  refine mid_walk8 H hAr hM hS hp y75 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨rfl, h13, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  refine cont st' (.inl ⟨hl.2.2.1, ?_⟩) hr'
  rw [leaf_reg hl (v := .lit 8) rfl]
  exact (show BitVec.ofNat 64 8 ≠ 0 by decide)

omit H hAr hS hp in
theorem site_list : (3770, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

omit H hAr hS hp in
theorem add_back (x y : BitVec 64) : x + y - x = y := by bv_omega

omit H hAr hS hp in
/-- The bytes of the list of `N` numbers, and of the list of `N` `Vec`s, as the code computes them. -/
theorem list_bytes {E : Env} {x y : NativeRustcX64.Sym} {N : Nat} (hy : y.eval E = BitVec.ofNat 64 N) :
    (NativeRustcX64.Sym.bin .sub .W64 (.bin .add .W64 x (.bin .mul .W64 y (.lit 8))) x).eval E = BitVec.ofNat 64 (8 * N) := by
  show x.eval E + NativeRustcX64.Sym.eval E (.bin .mul .W64 y (.lit 8)) - x.eval E = _
  rw [add_back]
  exact (nv_mul hy 8).trans (by rw [Nat.mul_comm])

omit H hAr hS hp in
theorem add_eval {E : Env} {a b : NativeRustcX64.Sym} {x y : BitVec 64} (ha : a.eval E = x) (hb : b.eval E = y) : (NativeRustcX64.Sym.bin .add .W64 a b).eval E = x + y := by
  subst ha hb
  rfl

omit H hAr hS hp in
theorem int_word' (n : Nat) : BitVec.ofNat 64 (wordOfInt (96 - 8 * (n : Int))) = 96#64 - BitVec.ofNat 64 (8 * n) := by
  unfold wordOfInt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, show (8 * (n : Int)) = ((8 * n : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast, show BitVec.ofInt 64 96 = 96#64 from rfl]
  exact (BitVec.sub_eq_add_neg _ _).symm

omit H hAr hS hp in
/-- A number tested against itself is the test for zero. -/
theorem self_zero {E : Env} {x : NativeRustcX64.Sym} {N : Nat} (hx : x.eval E = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = decide (N = 0) :=
  nv_eq (a := .bin .and .W64 x x) (b := .lit 0) ((and_same _).trans hx) rfl hN (by decide)

/-- **The list's block.** -/
theorem row_head (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own st.data) (hpc : st.pc = Host.addrOf (k + 3754))
    (hbp : reg st.data .rbp = sp) (hdi : reg st.data .rdi = BitVec.ofNat 64 N) (hN : 1 ≤ N ∧ N ≤ 1000) (hn : n ≤ w ∧ w ≤ 64) (w16 : FrWord m0 16 w st.data) (w368 : FrWord m0 368 n st.data) (w224 : FrWord m0 224 rp.toNat st.data)
    (w344 : FrWord m0 344 gp.toNat st.data) (w352 : FrWord m0 352 l st.data) (w2584 : FrWord m0 2584 (wordOfInt (96 - 8 * (n : Int))) st.data) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : ∀ st' σ2 tp, st'.pc = Host.addrOf (k + 3817) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines ((tp, 24 * N) :: own) st'.data → (tp, 24 * N) ∉ own →
      FrSame m0 recFrame (recFrame + 8 + 8) rowL st.data.dmem st'.data.dmem → OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem →
      (FrWord m0 40 N st'.data ∧ FrWord m0 96 N st'.data ∧ FrWord m0 3136 N st'.data ∧ FrWord m0 3144 tp.toNat st'.data) →
      (FrWord m0 128 gp.toNat st'.data ∧ FrWord m0 176 (rp + BitVec.ofNat 64 (8 * (w - n))).toNat st'.data ∧ FrWord m0 216 l st'.data ∧ FrWord m0 360 (rp + (96#64 - BitVec.ofNat 64 (8 * n))).toNat st'.data ∧ FrWord m0 528 (rp + 24#64).toNat st'.data) →
      reg st'.data .r10 = BitVec.ofNat 64 N → reg st'.data .r11 = tp → reg st'.data .r13 = BitVec.ofNat 64 0 → reg st'.data .rbp = sp → reg st'.data .rbx = BitVec.ofNat 64 l → reg st'.data .rdi = gp → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hM := Mid.start (L := [(40, 48), (96, 104)]) (R := (ps, proverStateBytes) :: own) hk
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 N]
  have hA : Mid8At m0 [] u54 (mg m0 st.data [] rs []) := rfl
  let E := u54.envAt k (mg m0 st.data [] rs []) st.data
  have v19 : (NativeRustcX64.Sym.var 19).eval E = BitVec.ofNat 64 N := rfl
  have e8 := list_bytes (x := .var 18) v19
  have e24 := nv_add e8 (nv_mul e8 2)
  have c0 := over_f e8 (b := .lit 3074457345618258600) (n := 3074457345618258600) rfl (by omega) (by decide)
  have c1 := self_zero e24 (by omega)
  have bad : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) (.var 18)) (.bin .mul .W64 (.bin .sub .W64 (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) (.var 18)) (.lit 2)))
      (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) (.var 18)) (.bin .mul .W64 (.bin .sub .W64 (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) (.var 18)) (.lit 2)))) (.lit 0)).eval E = true → P :=
    fun {P} h ↦ by
      have := isT c1 h
      omega
  refine mid_walk8 H hAr hM hS hp y54 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp, hdi, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ hr
    ⟨fun _ hl _ ↦ absurd (c0.symm.trans hl.2.1.1) (by decide), fun _ hl _ ↦ bad hl.2.1.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.1, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 48, 56), (0, 104, 112)]) H hAr (Mid.start (L := rowL) (R := (ps, proverStateBytes) :: own) hk) hS hA extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl1 rfl (by omega) rfl rfl
    ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  have hk1 := hM1.kept
  have y40 : FrWord m0 40 N st1.data := by
    have := fr8 hA hl1 (o := 40) (v := .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.var 18) (.bin .mul .W64 (.var 19) (.lit 8))) (.var 18)) (.lit 3)) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from nv_shr (n := 3) e8 (by omega) (by decide), show 8 * N / 2 ^ 3 = N by omega, toNat64 (by omega)] at this
  have y96 : FrWord m0 96 N st1.data := by
    have := fr8 hA hl1 (o := 96) (v := .var 19) rfl
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from v19, toNat64 (by omega)] at this
  have hdiN : (reg st1.data .rdi).toNat = 24 * N := by rw [leaf_reg hl1 rfl, show NativeRustcX64.Sym.eval _ _ = _ from e24, toNat64 (by omega)]; omega
  have hsi1 : (reg st1.data .rsi).toNat = 8 := by rw [leaf_reg hl1 (v := .lit 8) rfl]; rfl
  refine lib_step (halloc σ') hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdiN]; omega, by rw [hsi1]; exact ⟨3, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (3770 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdiN, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  have F2 : FrSame m0 recFrame (recFrame + 8 + 8) rowL st.data.dmem st2.data.dmem := (hM1.frame.trans hf2).mono (by decide)
  have f : ∀ {o v : Nat}, FrWord m0 o v st.data → clear rowL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st2.data := fun hw hc ho ↦ F2.frWord hw hc ho
  have g40 := hf2.frWord y40 (by decide) (by decide)
  have g96 := hf2.frWord y96 (by decide) (by decide)
  obtain ⟨tp, htp⟩ : ∃ tp, tp = reg st2.data .rax := ⟨_, rfl⟩
  rw [← htp] at hcase
  have rbp : reg st2.data .rbp = sp := (hsv2 .rbp rfl).trans (leaf_reg hl1 (v := .var 18) rfl)
  have r12 : reg st2.data .r12 = BitVec.ofNat 64 (8 * N + 8 * N * 2) := (hsv2 .r12 rfl).trans ((leaf_reg hl1 rfl).trans e24)
  have r13 : reg st2.data .r13 = BitVec.ofNat 64 8 := (hsv2 .r13 rfl).trans (leaf_reg hl1 (v := .lit 8) rfl)
  let rs2 : List (BitVec 64) := [tp, sp, BitVec.ofNat 64 (8 * N + 8 * N * 2)]
  have hA2 : Mid8At m0 [] u71 (mg m0 st2.data [] rs2 []) := rfl
  let E2 := u71.envAt k (mg m0 st2.data [] rs2 []) st2.data
  have v : ∀ {o x : Nat}, FrWord m0 o x st2.data → (NativeRustcX64.Sym.var (1000 + o)).eval E2 = BitVec.ofNat 64 x := fun {o x} hw ↦ gfv.trans (by rw [show fv m0 st2.data o = x from hw.2])
  have vp : ∀ {o : Nat} {x : BitVec 64}, FrWord m0 o x.toNat st2.data → (NativeRustcX64.Sym.var (1000 + o)).eval E2 = x := fun {o x} hw ↦ (v hw).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · have hM2 := Mid.start (L := []) (R := []) hk2
    have bad : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).not.eval E2 = true → P := fun {P} hc ↦ by
      have e := nv_not (self_zero (x := .var 18) (E := E2) (N := 0) h0 (by decide))
      exact absurd rfl (isT e hc)
    refine mid_walk8 H hAr hM2 hS hp y71 hA2 extra_nil .nil hpc2 (us := [40, 96, 16, 368, 224, 344, 352, 2584]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨htp.symm, rbp, r12, r13, trivial⟩ trivial trivial trivial
      ⟨trivial, trivial, trivial, trivial, trivial⟩ (.refl st2) ⟨fun _ hl _ ↦ bad hl.2.1.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.1, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM2 hS hA2 extra_nil .nil (fun _ h ↦ absurd h List.not_mem_nil) hl3 rfl (by omega) rfl rfl trivial
    exact refused_list H hAr hS hp hM3.kept hl3.2.2 (leaf_reg hl3 (v := .lit 8) rfl) hr3 fun st4 hx h24 ↦ .done _ (stop _ (rec_lib (fails := (· = 0)) site_list rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 (htp ▸ h0) h24 hx))
  have hM2 := Mid.start (L := rowL) (R := (ps, proverStateBytes) :: own) hk2
  have g16 := v (f w16 (by decide) (by decide))
  have g368 := v (f w368 (by decide) (by decide))
  have g224 := vp (f w224 (by decide) (by decide))
  have g344 := vp (f w344 (by decide) (by decide))
  have g352 := v (f w352 (by decide) (by decide))
  have g2584 := v (f w2584 (by decide) (by decide))
  have q1 := self_zero (v g96) (by omega)
  have q2 := nv_lt g16 g368 (by omega) (by omega)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk2) hS hp y71 hA2 extra_nil .nil hpc2 (us := [40, 96, 16, 368, 224, 344, 352, 2584]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨htp.symm, rbp, r12, r13, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial, trivial, trivial⟩ hr2 ⟨fun _ hl _ ↦ ?_, fun _ hl _ ↦ ?_, fun st3 hl3 hr3 ↦ ?_, fun _ hl _ ↦ ?_, trivial⟩
  · have := isT q1 hl.2.1.1
    omega
  · have := isT q2 hl.2.1.1
    omega
  · obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 136, 144), (0, 184, 192), (0, 224, 232), (0, 368, 376), (0, 536, 544), (0, 3144, 3160)]) H hAr hM2 hS hA2 extra_nil .nil
      (fun b hb ↦ (List.mem_cons.mp hb).imp_right (List.mem_cons_of_mem _)) hl3 rfl (by omega) rfl rfl
      ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
    have z : ∀ {o x : Nat} {u : NativeRustcX64.Sym}, hasWord u71 y71.S2 0 (o + 8) u = true → u.eval E2 = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st3.data := fun {o x u} h1 h2 h3 ↦ by
      have := fr8 hA2 hl3 (o := o) (v := u) h1
      rwa [show u.eval _ = _ from h2, toNat64 h3] at this
    have zp : ∀ {o : Nat} {x : BitVec 64} {u : NativeRustcX64.Sym}, hasWord u71 y71.S2 0 (o + 8) u = true → u.eval E2 = x → FrWord m0 o x.toNat st3.data := fun {o x u} h1 h2 ↦ by
      have := fr8 hA2 hl3 (o := o) (v := u) h1
      rwa [show u.eval _ = _ from h2] at this
    have l1 : l < 2 ^ 64 := w352.2 ▸ fv_lt (m0 := m0) (mA := st.data) 352
    have e176 : (NativeRustcX64.Sym.bin .add .W64 (.var (1000 + 224)) (.bin .mul .W64 (.bin .sub .W64 (.var (1000 + 16)) (.var (1000 + 368))) (.lit 8))).eval E2 = rp + BitVec.ofNat 64 (8 * (w - n)) := by
      have := nv_mul (nv_sub g16 g368 hn.1) 8
      rw [Nat.mul_comm] at this
      exact add_eval g224 this
    have e360 : (NativeRustcX64.Sym.bin .add .W64 (.var (1000 + 224)) (.var (1000 + 2584))).eval E2 = rp + (96#64 - BitVec.ofNat 64 (8 * n)) := add_eval g224 (g2584.trans (int_word' n))
    exact cont st3 σ2 tp hl3.2.2 hM3.kept hno ((F2.trans hM3.frame).mono (by decide)) ((hM1.same.trans hs2).trans hM3.same)
      ⟨z (u := .var (1000 + 40)) rfl (v g40) (by omega), z (u := .var (1000 + 96)) rfl (v g96) (by omega), z (u := .var (1000 + 40)) rfl (v g40) (by omega), zp (u := .var 18) rfl rfl⟩
      ⟨zp (u := .var (1000 + 344)) rfl g344, zp rfl e176, z (u := .var (1000 + 352)) rfl g352 l1, zp rfl e360, zp (u := .bin .add .W64 (.var (1000 + 224)) (.lit 24)) rfl (add_eval g224 rfl)⟩
      ((leaf_reg hl3 (v := .var (1000 + 40)) rfl).trans (v g40)) (leaf_reg hl3 (v := .var 18) rfl) (leaf_reg hl3 (v := .lit 0) rfl) (leaf_reg hl3 (v := .var 19) rfl)
      ((leaf_reg hl3 (v := .var (1000 + 352)) rfl).trans g352) ((leaf_reg hl3 (v := .var (1000 + 344)) rfl).trans g344) (hM3.r14.trans ((hsv2 .r14 rfl).trans hM1.r14)) hr3
  · have hz : ¬ ¬ ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval E2 = true) := fun hx ↦ by
      have h1 : (!(SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval E2) = false := hl.2.1.1
      rw [Bool.not_eq_false'] at h1
      exact hx h1
    exact absurd ((and_same tp).symm.trans (cond_zero (not_not.mp hz))) h0

end

end

end ProverAsm.Whir.Rec.OpenFirst
