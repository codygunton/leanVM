module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Calls
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Table
public import ProverAsm.Bus.X64.Sort.QsK.SsIns

/-!
# `quicksort<(usize, usize)>`'s small sort: from `16` elements, the halves presorted

`c26_step`: the second `sort8_stable` call, `v[h, h + 8)` into the scratch's `[h, h + 8)`. `c34_step`: the two runs
of `8` the presorted halves' first (`Pres`, `p0 = 8`), into the frame's top: the left half's insertion when `8 < h`,
else (`h = 8`) the left half sorted, the right half's.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The second `sort8_stable` call.** -/
theorem c26_step (hs8 : Sort8S NoStop sort8UULabel rt 40 PairAt 16 LexLe) (hp : Placed code k)
    (hpre : Pre LexLe rt S L σ xs m0) (hS : 40 + uu.F ≤ S)
    (hA : AtK uu k S σ xs m0 c26 (fun g d => ∃ σc pre cur, P26 rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', AtK uu k S σ xs m0 c34 (fun g d => ∃ σc pre cur, P34 rt S σ xs m0 σc pre cur g d) g' st2) ∨
        NoStop st2) st := by
  obtain ⟨σc, pre, cur, ⟨hdf, hrt, hpv, hperm, hdone⟩, ⟨e20, e21, h33⟩, h16, hcv, Y, hY, hYs, hYv⟩ := hA.p
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  set E := c26.envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 uu.F, uu.F + 8) := by
    show some (g 17, uu.F + 8) = _; rw [base_fr hA]
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) w26 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨rsp, rdi, rsi, rdx⟩ := regs2634
  have hrdi : reg st1.data .rdi = el (vC m0 pre) (hl cur) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi, ev_add, ev_var, arg_hS v21 (by omega)]
    exact congrArg (· + _) e20
  have hrsi : reg st1.data .rsi = el (sp m0) (hl cur) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi, ev_add, ev_add, ev_lit, SmallP.ev_ptr0 h0,
      arg_hS v21 (by omega), arg_sp, sp_base]
  have hrdx : reg st1.data .rdx = el (sp m0) (cur.length + 8) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx, ev_add, ev_add, ev_lit, SmallP.ev_ptr0 h0,
      ev_sh4 (x := .var 21) (h := cur.length) v21 (by omega), arg_sp8, sp_base]
  have hvs : InSl 16 xs m0 (el (vC m0 pre) (hl cur)) (8 * 16) :=
    ⟨16 * (pre.length + hl cur), by omega, by show reg m0 .rdi + _ + _ = _; rw [addr_add, Nat.mul_add]⟩
  refine call8 (B := c34) frameOk_uu (by decide) hs8 hpre hS hA rfl rfl hrt hdf rfl rfl rfl rfl hm rsp ww2634 hpc rfl
    ok2634
    (ys := (cur.drop (hl cur)).take 8) (by simp only [List.length_take, List.length_drop]; omega)
    (eat_drop_take hcv (by omega) 8) hvs hrdi hrsi hrdx (by omega) (by omega) (by omega)
    fun d2 σc' Y2 hrt2 hdf2 hkS hkF hY2 hp2 hs2 => ?_
  have g20 : gC (σOf c34 w26.S0) [] [] E d2 20 = vC m0 pre := by
    show (sv _ 20).eval E = _; rw [σ2634]; exact e20
  have g21 : gC (σOf c34 w26.S0) [] [] E d2 21 = BitVec.ofNat 64 cur.length := by
    show (sv _ 21).eval E = _; rw [σ2634]; exact e21
  refine ⟨σc', pre, cur, ⟨⟨hdf2, hrt2, ?_, hperm, hdone⟩, ⟨g20, g21, h33⟩, h16, ?_, Y, hY, hYs, ?_⟩, Y2, hp2, hs2, hY2⟩
  · have e0 : off (reg m0 .rdi) (16 * 0) = reg m0 .rdi := BitVec.add_zero _
    have := eat_keepS (o := 0) (Ls := pre) hkS hend (by omega) (by rw [e0]; exact hpv)
    rwa [e0] at this
  · exact eat_keepS (o := pre.length) (Ls := cur) hkS hend (by omega) hcv
  · have e0 : el (sp m0) 0 = sp m0 := BitVec.add_zero _
    have := eat_keepF hpre (by decide) (by omega) hkF (j := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hY.length_eq, List.length_take]; omega) (by rw [e0]; exact hYv)
    rwa [e0] at this


omit [Host] in
theorem node1 : node 1 = shrinkC tLp dF F' := by unfold node lp top; rfl

omit [Host] in
theorem node5 : node 5 = shrinkC tRp dF F' := by unfold node rp top; rfl

omit [Host] in
/-- `n - h`, as the code computes it. -/
theorem ev_nh [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 21) hS).eval E = BitVec.ofNat 64 (n - n / 2) := by
  rw [SmallP.ev_sub, ev_var, h21, ev_hS h21 hn, sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]

/-- **The two runs of `8` into the frame's top**: the left half's insertion from `8` when `8 < h`, else the right
half's. -/
theorem c34_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hSt : uu.F ≤ S)
    (hA : AtK uu k S σ xs m0 c34 (fun g d => ∃ σc pre cur, P34 rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ j g', AtQ 16 F' k S σ xs m0 (node j) (fact rt S σ xs m0 j) g' st')
      st := by
  obtain ⟨σc, pre, cur, ⟨⟨hdf, hrt, hpv, hperm, hdone⟩, ⟨e20, e21, h33⟩, h16, hcv, Y, hY, hYs, hYv⟩, Y2, hY2, hYs2,
    hYv2⟩ := hA.p
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  set E := c34.envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have hA0 : c34.rs[0]? = some (17, uu.F + 8) := rfl
  have hAd : ∀ q ∈ c34.dirty, q = (0, 0, uu.F) := fun q hq => List.mem_singleton.mp hq
  have hlim : LimOk 16 uu.F xs m0 c34 g (limOf c34) := fun q hq => by
    rw [show limOf c34 = [(0, 0, uu.F)] from rfl, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩
  have hY8 : Y.length = 8 := by rw [hY.length_eq, List.length_take]; omega
  have hY28 : Y2.length = 8 := by rw [hY2.length_eq, List.length_take, List.length_drop]; omega
  -- the leaf: the facts at the frame's top
  have leaf : ∀ (σ' : List (Nat × Sym)), sv σ' 20 = .var 20 → sv σ' 21 = .var 21 → sv σ' 31 = hS →
      sv σ' 30 = .lit 8 → sv σ' 32 = .bin .sub .W64 (.var 21) hS →
      gOf σ' E 20 = vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧
        gOf σ' E 31 = BitVec.ofNat 64 (hl cur) ∧ gOf σ' E 30 = BitVec.ofNat 64 8 ∧
        gOf σ' E 32 = BitVec.ofNat 64 (cur.length - hl cur) := by
    intro σ' s20 s21 s31 s30 s32
    unfold gOf
    rw [s20, s21, s31, s30, s32]
    exact ⟨e20, e21, ev_hS v21 (by omega), rfl, ev_nh v21 (by omega)⟩
  have mem : ∀ {st' : MachineState}, Match E w34.S0 st'.data → ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun hm p => hm.sameOutside_within hA.wf ww34 p fun ⟨q, hq, _⟩ => by cases hq
  have keep : ∀ {st' : MachineState}, Match E w34.S0 st'.data → ∀ {v : BitVec 64} {Ls : List T},
      EAt st.data v Ls → EAt st'.data v Ls := fun hm _ _ h => ElemsAt.of_eq pairAt_local h fun t _ => mem hm _
  have now : ∀ {st' : MachineState}, Match E w34.S0 st'.data → RtNow 16 rt S σ xs m0 σc st'.data := fun hm =>
    (leaf_so hpre hSt hA hA0 hAd hm (ww_of_edgeOk2 ok34Lp) hlim).2.2 hrt
  have hsk := sorted_key hYv hYs
  have hsk2 := sorted_key hYv2 hYs2
  have hR : Ins keyUU (srcR cur) (Y2 ++ (srcR cur).drop 8) 8 :=
    ins8 (by simp only [List.length_drop]; omega) hY2 hsk2
  have hR8 : (Y2 ++ (srcR cur).drop 8).take 8 = Y2 := List.take_left' hY28
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) w34 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `8 < h`: the left half's insertion
    have hc1 : (SBool.cmp .ult .W64 (.lit 8) hS).eval E = true := hc.1
    rw [ev_ult, ev_lit, ev_hS v21 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      at hc1
    have h8 : 8 < hl cur := by
      have := of_decide_eq_true hc1
      rwa [Nat.mod_eq_of_lt (show cur.length / 2 < 2 ^ 64 by omega)] at this
    have hL : Ins keyUU (srcL cur) (Y ++ (srcL cur).drop 8) 8 :=
      ins8 (by simp only [List.length_take]; omega)
        (by rw [List.take_take, Nat.min_eq_left (by omega)]; exact hY) hsk
    have hL8 : (Y ++ (srcL cur).drop 8).take 8 = Y := List.take_left' hY8
    refine Eventually.done _ ⟨1, ?_⟩
    rw [node1]
    refine ⟨_, to_top (s := uu) (T := tLp) (P' := fact rt S σ xs m0 1) hpre hSt hA hA0 hAd hm hpc ok34Lp hlim rfl rfl rfl
      rfl (by decide) shrLp ?_⟩
    obtain ⟨g20, g21, g31, g30, g32⟩ := leaf (σOf tLp w34.S0) (by rw [σ34L]; rfl) (by rw [σ34L]; rfl) (by rw [σ34L]; rfl)
      (by rw [σ34L]; rfl) (by rw [σ34L]; rfl)
    refine ⟨σc, pre, cur, ⟨(Coarsen.df_leaf hm).trans hdf, now hm, keep hm hpv, hperm, hdone⟩,
      ⟨by rw [setG_ne (by decide)]; exact g20, by rw [setG_ne (by decide)]; exact g21, h33⟩, by omega,
      keep hm hcv, 8, _, _, ⟨by omega, by omega, hL, hR, by rw [hL8]; exact keep hm hYv, by rw [hR8]; exact keep hm hYv2,
        by rw [setG_ne (by decide)]; exact g30, by rw [setG_ne (by decide)]; exact g31,
        by rw [setG_ne (by decide)]; exact g32⟩, h8⟩
  · -- `h = 8`: the left half sorted, the right half's insertion
    have hc1 : (SBool.cmp .ult .W64 (.lit 8) hS).eval E = false := hc.1
    rw [ev_ult, ev_lit, ev_hS v21 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      at hc1
    have h8 : hl cur = 8 := by
      have := of_decide_eq_false hc1
      rw [Nat.mod_eq_of_lt (show cur.length / 2 < 2 ^ 64 by omega)] at this
      omega
    refine Eventually.done _ ⟨5, ?_⟩
    rw [node5]
    refine ⟨_, to_top (s := uu) (T := tRp) (P' := fact rt S σ xs m0 5) hpre hSt hA hA0 hAd hm hpc ok34Rp hlim rfl rfl rfl
      rfl (by decide) shrRp ?_⟩
    obtain ⟨g20, g21, g31, g30, g32⟩ := leaf (σOf tRp w34.S0) (by rw [σ34R]; rfl) (by rw [σ34R]; rfl) (by rw [σ34R]; rfl)
      (by rw [σ34R]; rfl) (by rw [σ34R]; rfl)
    refine ⟨σc, pre, cur, ⟨(Coarsen.df_leaf hm).trans hdf, now hm, keep hm hpv, hperm, hdone⟩,
      ⟨by rw [setG_ne (by decide)]; exact g20, by rw [setG_ne (by decide)]; exact g21, h33⟩, by omega,
      keep hm hcv, 8, _, Y, ⟨by omega, by omega, hR, by rw [hR8]; exact keep hm hYv2,
        by rw [setG_ne (by decide)]; exact g30, by rw [setG_ne (by decide)]; exact g31,
        by rw [setG_ne (by decide)]; exact g32⟩, by rw [srcL, h8]; exact hY, hsk, keep hm hYv⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
