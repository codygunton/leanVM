module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Right

/-!
# `quicksort<(usize, usize)>`'s small sort: below `8` elements

`s2_step`: each half presorted by its first element, `v[0]` and `v[h]` to the scratch's `[0]` and `[h]` (the cut's
regions `3`, `4`, by its aliases); then the left half's insertion, or for `h = 1` the right half's.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB ins_one take_one srcR_get)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-- `a - b` of words. -/
theorem ofNat_sub_le {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

/-- One pair at `a`. -/
theorem run_one {d : DataMem} {a : BitVec 64} {x : T} (hx : PairAt d a x) : ElemsAt PairAt 16 d a [x] :=
  run_snoc (M := []) (fun i hi => absurd hi (by simp)) (by simpa [el] using hx)

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **Into the left half's insertion.** -/
theorem into_lp (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lp.i))
    (hok : edgeOk2 (σOf lp Sy) A lp 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : PLp rt S σ xs m0 σc pre cur (gOf (σOf lp Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 1) (fact rt S σ xs m0 1) (gOf (σOf lp Sy) (A.envAt k g st.data)) st' :=
  to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by have : (node 1).rs.length = 1 := rfl; omega)
    rfl (parts_zero rfl _) (hap_zero rfl _) (fun q hq => by cases hq) ⟨σc, pre, cur, hP⟩

/-- **From below `8` elements**: `v[0]` and `v[h]` to the scratch's `[0]` and `[h]`, each half presorted by one;
for `h ≥ 2` the left half's insertion, else the right half's. -/
theorem s2_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 s2 (fact rt S σ xs m0 0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 0 g st.data) st := by
  obtain ⟨σc, pre, cur, hb, ⟨g20, g21, h33⟩, h2, h8, hv, g31⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  set E := s2.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 20, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 25, 16) := by rw [reg_at]; rfl
  have r3 : E.regions[3]? = some (g 26, 16) := by rw [reg_at]; rfl
  have r4 : E.regions[4]? = some (g 27, 16) := by rw [reg_at]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  have h17 := base48 hpre hS hA
  -- the regions' bases, by the cut's aliases
  have al : ∀ x r o, s2.S.aliases.lookup x = some (r, o) → x.eval E = E.base r + BitVec.ofInt 64 o :=
    hA.m.aliases
  have s31 : (sh4 (.var 31)).eval E = BitVec.ofNat 64 (16 * hl cur) := by
    rw [sh4]; exact ev_shl4 (show (Sym.var 31).eval E = _ from g31) (by omega)
  have g25 : g 25 = el (vC m0 pre) (hl cur) := by
    have := al (.bin .add .W64 (.var 20) (sh4 (.var 31))) 2 0 (by decide)
    rw [Env.base_eq r2, ofInt0, ev_add, s31, ev_var] at this
    rw [← this]; show g 20 + _ = _; rw [g20]
  have g26 : g 26 = sp m0 := by
    have := al (.ptr 0 (-776)) 3 0 (by decide)
    rw [Env.base_eq r3, ofInt0, ev_ptr r0, e17, sp_eq] at this
    exact this.symm
  have g27 : g 27 = el (sp m0) (hl cur) := by
    have := al (spAdd (sh4 (.var 31))) 4 (-16) (by decide)
    rw [Env.base_eq r4, ev_spAdd r0, s31, e17] at this
    rw [← rs_el16 m0 (hl cur), this, BitVec.add_comm, BitVec.add_assoc,
      show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero]
  -- numbers
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  have hVh := el_v_nat hpre hb.2.2.2.1 (i := hl cur) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  rw [el_zero] at hV0 hR0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have hpA : Parts 840 xs m0 pre s2 g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨by decide, .inl (by show InCur xs m0 pre (g 20) 16; unfold InCur; rw [g20, hV0]; omega)⟩
    · exact ⟨by decide, .inl (by show InCur xs m0 pre (g 25) 16; unfold InCur; rw [g25, hVh]; omega)⟩
    · exact ⟨by decide, .inr (by show InScr 840 m0 (g 26) 16; unfold InScr; rw [g26, hR0]; omega)⟩
    · exact ⟨by decide, .inr (by show InScr 840 m0 (g 27) 16; unfold InScr; rw [g27, hRh]; omega)⟩
  -- the elements: `v[0]`, `v[h]`
  have hx0 : PairAt st.data.dmem (vC m0 pre) (cur.getD 0 default) := by
    have := run_get hv (j := 0) (by omega); rwa [el_zero] at this
  have hxh : PairAt st.data.dmem (el (vC m0 pre) (hl cur)) (cur.getD (hl cur) default) := run_get hv (by omega)
  -- the leaf's stores
  have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 ∨
      (rspOf m0).toNat - 824 + 16 * hl cur + 16 ≤ a.toNat ∨
      ((rspOf m0).toNat - 824 + 16 ≤ a.toNat ∧ a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * hl cur)) →
      (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat + 8 ≤ a.toNat) →
      ∀ q ∈ [frW, (3, 0, 16), (4, 0, 16)], ∀ b n, E.regions[q.1]? = some (b, n) →
        b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
    intro a M ha1 ha2 q hq b n hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [g26, hR0]; dsimp only; omega
    · rw [r4, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [g27, hRh]; dsimp only; omega
  have store : ∀ {st' : MachineState}, Match E wS2.S0 st'.data →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (sp m0) ((srcL cur).take 1) ∧ EAt st'.data (el (sp m0) (hl cur)) ((srcR cur).take 1) := by
    intro st' hm
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okS2Lp) hb
    have hso := hm.sameOutside_within hA.wf wS2w
    have p0 := put_pair hm r3 cS2.1 (by decide) r1 (o' := 0) (by rw [g20, BitVec.add_zero]; exact hx0)
    have ph := put_pair hm r4 cS2.2 (by decide) r2 (o' := 0) (by rw [g25, BitVec.add_zero]; exact hxh)
    rw [g26, BitVec.add_zero] at p0
    rw [g27, BitVec.add_zero] at ph
    rw [take_one (by simp only [srcL, List.length_take]; omega), take_one (by simp only [srcR, List.length_drop]; omega),
      SmallP.getD_take (by omega), srcR_get, Nat.add_zero]
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), run_one p0, run_one ph⟩
  have eC : (SBool.not (.cmp .ult .W64 (.lit 1) (.var 31))).eval E = !decide (1 < hl cur) := by
    rw [ev_not, ev_ltN (show (Sym.lit 1).eval E = BitVec.ofNat 64 1 from rfl)
      (show (Sym.var 31).eval E = _ from g31) (by decide) (by omega)]
  have f32 : ∀ σ' : List (Nat × Sym), gsOk σ' (idG [20, 21, 31] ++ [(30, .lit 1),
      (32, .bin .sub .W64 (.var 21) (.var 31))]) = true →
      gOf σ' E 20 = vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧ gOf σ' E 30 = BitVec.ofNat 64 1 ∧
        gOf σ' E 31 = BitVec.ofNat 64 (hl cur) ∧ gOf σ' E 32 = BitVec.ofNat 64 (cur.length - hl cur) := fun σ' hg =>
    ⟨(gOf_of hg (j := 20) (x := .var 20) (by decide) E).trans g20,
      (gOf_of hg (j := 21) (x := .var 21) (by decide) E).trans g21,
      gOf_of hg (j := 30) (x := .lit 1) (by decide) E,
      (gOf_of hg (j := 31) (x := .var 31) (by decide) E).trans g31,
      (gOf_of hg (j := 32) (x := .bin .sub .W64 (.var 21) (.var 31)) (by decide) E).trans (by
        show BinOp.apply .sub .W64 (g 21) (g 31) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [g21, g31, ofNat_sub_le (by omega) (by omega)])⟩
  have hsL1 : (srcL cur).length = hl cur := by simp only [srcL, List.length_take]; omega
  have hsR1 : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wS2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `h = 1`: the left half sorted, the right half's insertion
    have v1 : (!decide (1 < hl cur)) = true := eC.symm.trans hc.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at v1
    obtain ⟨hb', hv', hsL, hsR⟩ := store hm
    obtain ⟨f20, f21, f30, f31, f32'⟩ := f32 _ gS2.1
    rw [List.take_of_length_le (by omega)] at hsL
    exact .done _ (Next.to 5 (into_rp hpre hS hA rfl rfl hpA hm hpc okS2Rp ⟨hb', ⟨f20, f21, h33⟩, h2, hv', 1, srcR cur,
      srcL cur, ⟨le_rfl, by omega, ins_one, hsR, f30, f31, f32'⟩, List.Perm.refl _,
      SmallP.pairwise_short (by omega), hsL⟩) (μ_rank (by decide) _ _ _ _))
  · -- `h ≥ 2`: the left half's insertion
    have v1 : (!decide (1 < hl cur)) = false := eC.symm.trans hc.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at v1
    obtain ⟨hb', hv', hsL, hsR⟩ := store hm
    obtain ⟨f20, f21, f30, f31, f32'⟩ := f32 _ gS2.2
    exact .done _ (Next.to 1 (into_lp hpre hS hA rfl rfl hpA hm hpc okS2Lp ⟨hb', ⟨f20, f21, h33⟩, h2, hv', 1,
      srcL cur, srcR cur, ⟨le_rfl, by omega, ins_one, ins_one, hsL, hsR, f30, f31, f32'⟩, v1⟩)
      (μ_rank (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
