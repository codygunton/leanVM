module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Sort4
public import ProverAsm.Bus.X64.Sort.QsK.SsRng.End
public import ProverAsm.Bus.X64.Sort.QsK.SsCall

/-!
# `quicksort<Range<usize>>`'s small sort: from `16` elements, the halves presorted

As `SsUU.Halves`. `c26_step`: the second `sort8_stable` call (`Ss.call8`), `v[h, h + 8)` into the scratch's
`[h, h + 8)`. `c34_step`: the two runs of `8` the presorted halves' first (`Pres`, `p0 = 8`), into the frame's top: the
left half's insertion when `8 < h`, else (`h = 8`) the left half sorted, the right half's, its spill placed (`to_rp`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss ProverAsm.Bus.X64.Sort.QsK.SsF
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins)
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05

set_option Elab.async false

@[expose] public section

/-! ## The calls' arguments -/

/-- The scratch, from the frame's base. -/
theorem sp_base (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 rng.F + BitVec.ofInt 64 40 = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The scratch's `[j]`, from the frame's base. -/
theorem arg_sp (b x : BitVec 64) : BitVec.ofNat 64 32 + (b + BitVec.ofInt 64 8 + x) = b + BitVec.ofInt 64 40 + x := by
  rw [show BitVec.ofInt 64 40 = BitVec.ofInt 64 8 + BitVec.ofNat 64 32 by decide]
  ac_rfl

/-- The scratch's `[n + 8]`, from the frame's base. -/
theorem arg_sp8 (b : BitVec 64) (n : Nat) :
    BitVec.ofNat 64 160 + (b + BitVec.ofInt 64 8 + BitVec.ofNat 64 (16 * n)) =
      b + BitVec.ofInt 64 40 + BitVec.ofNat 64 (16 * (n + 8)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, show BitVec.ofInt 64 40 = BitVec.ofInt 64 8 + BitVec.ofNat 64 32 by decide,
    show BitVec.ofNat 64 160 = BitVec.ofNat 64 32 + BitVec.ofNat 64 (16 * 8) by decide]
  ac_rfl

/-- `16 h` past `v`, as the code computes it. -/
theorem arg_hS [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) :
    (sh4 hS).eval E = BitVec.ofNat 64 (16 * (n / 2)) :=
  ev_sh4 (ev_hS h21 (by omega)) (by omega)

/-- `n - h`, as the code computes it. -/
theorem ev_nh [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 21) hS).eval E = BitVec.ofNat 64 (n - n / 2) := by
  rw [SmallP.ev_sub, ev_var, h21, ev_hS h21 hn, sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The `sort8_stable` calls' contract, ranges by their start. -/
abbrev S8 (rt : Runtime) : Prop := Sort8S NoStop sort8RangeLabel rt 40 PairAt 16 LeR

/-! ## Into the right half's insertion, the spill placed -/

/-- **Into `rp`** from the frame's top at `442`: the spill born. -/
theorem to_rp (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 16 F' k S σ xs m0 topRp P g st) {σc : RtState} {pre cur : List T}
    (hP : PRp LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf rp topRp.S) (topRp.envAt k g st.data)) st.data) :
    AtQ 16 F' k S σ xs m0 rp (fact rt S σ xs m0 8) (gOf (σOf rp topRp.S) (topRp.envAt k g st.data)) st := by
  set g' := gOf (σOf rp topRp.S) (topRp.envAt k g st.data) with hg'
  have rA : (topRp.envAt k g st.data).regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [hg', gOf, sv_low2 okTRp (by decide)]; exact base_fr hA
  have e42 : g' 42 = sp m0 - BitVec.ofNat 64 24 := by
    rw [hg', gOf_of gTRp (j := 42) (x := .ptr 0 (-800)) (by decide), ev_ptr rA, base_fr hA, spill_eq]
  set E' := rp.envAt k g' st.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r1 : E'.regions[1]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  have hAp : Parts D xs m0 pre topRp g := parts_zero rfl _
  refine At.of (to_topL (D := D) (P' := fun g d => PRp LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g)
    (locs := [(.stk 0, 24)]) hpre hS hA rfl rfl hAp hA.m hA.pc okTRp rfl rfl
    (fun r h1 h2 => by have : rp.rs.length = 2 := rfl; rcases (show r = 1 by omega) with rfl; simp [rp]) ?_ ⟨?_, ?_⟩
    (fun q hq => al_spill m0 r0 r1 q hq)
    (fun q hq => by simp [rp, topRp, top, shrinkC, frOnly] at hq) ⟨hP, e42⟩)
  · show [(g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, spill_addr, e42]
  · intro p hp
    have hD : D = 848 := rfl
    rw [List.mem_singleton] at hp
    subst hp
    simp only [Loc.Ok]; omega
  · intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    omega

/-! ## The calls -/

/-- **The second `sort8_stable` call.** -/
theorem c26_step (hs8 : S8 rt) (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 40 + rng.F ≤ S)
    (hA : AtK rng k S σ xs m0 c26 (fun g d => ∃ σc pre cur, P26 LeR rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', AtK rng k S σ xs m0 c34 (fun g d => ∃ σc pre cur, P34 LeR rt S σ xs m0 σc pre cur g d) g' st2) ∨
        NoStop st2) st := by
  obtain ⟨σc, pre, cur, ⟨hdf, hrt, hpv, hperm, hdone⟩, ⟨e20, e21, h33⟩, h16, hcv, Y, hY, hYs, hYv⟩ := hA.p
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  set E := c26.envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 rng.F, rng.F + 8) := by
    show some (g 17, rng.F + 8) = _; rw [base_fr hA]
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) w26 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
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
  refine call8 (B := c34) frameOk_rng (by decide) hs8 hpre hS hA rfl rfl hrt hdf rfl rfl rfl rfl hm rsp ww2634 hpc rfl
    ok2634 (ys := (cur.drop (hl cur)).take 8) (by simp only [List.length_take, List.length_drop]; omega)
    (eat_drop_take hcv (by omega) 8) hvs hrdi hrsi hrdx (by omega) (by omega) (by omega)
    fun d2 σc' Y2 hrt2 hdf2 hkS hkF hY2 hp2 hs2 => ?_
  have g20 : gC (σOf c34 w26.S0) [] [] E d2 20 = vC m0 pre := by
    show (sv _ 20).eval E = _; rw [sv_of_gsOk g_2634 (j := 20) (x := .var 20) (by decide)]; exact e20
  have g21 : gC (σOf c34 w26.S0) [] [] E d2 21 = BitVec.ofNat 64 cur.length := by
    show (sv _ 21).eval E = _; rw [sv_of_gsOk g_2634 (j := 21) (x := .var 21) (by decide)]; exact e21
  refine ⟨σc', pre, cur, ⟨⟨hdf2, hrt2, ?_, hperm, hdone⟩, ⟨g20, g21, h33⟩, h16, ?_, Y, hY, hYs, ?_⟩, Y2, hp2, hs2, hY2⟩
  · have e0 : off (reg m0 .rdi) (16 * 0) = reg m0 .rdi := BitVec.add_zero _
    have := eat_keepS (o := 0) (Ls := pre) hkS hend (by omega) (by rw [e0]; exact hpv)
    rwa [e0] at this
  · exact eat_keepS (o := pre.length) (Ls := cur) hkS hend (by omega) hcv
  · have e0 : el (sp m0) 0 = sp m0 := BitVec.add_zero _
    have := eat_keepF hpre (by decide) (by omega) hkF (j := 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [hY.length_eq, List.length_take]; omega) (by rw [e0]; exact hYv)
    rwa [e0] at this

/-- **The two runs of `8` into the frame's top**: the left half's insertion from `8` when `8 < h`, else the right
half's. -/
theorem c34_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hSt : rng.F ≤ S)
    (hA : AtK rng k S σ xs m0 c34 (fun g d => ∃ σc pre cur, P34 LeR rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ j g', AtQ 16 F' k S σ xs m0 (node j) (fact rt S σ xs m0 j) g' st')
      st := by
  obtain ⟨σc, pre, cur, ⟨⟨hdf, hrt, hpv, hperm, hdone⟩, ⟨e20, e21, h33⟩, h16, hcv, Y, hY, hYs, hYv⟩, Y2, hY2, hYs2,
    hYv2⟩ := hA.p
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hS8 : 848 ≤ S := le_trans (by decide) hSt
  set E := c34.envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have hA0 : c34.rs[0]? = some (17, rng.F + 8) := rfl
  have hAd : ∀ q ∈ c34.dirty, q = (0, 0, rng.F) := fun q hq => List.mem_singleton.mp hq
  have hlim : LimOk 16 rng.F xs m0 c34 g (limOf c34) := fun q hq => by
    rw [show limOf c34 = [(0, 0, rng.F)] from rfl, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩
  have hY8 : Y.length = 8 := by rw [hY.length_eq, List.length_take]; omega
  have hY28 : Y2.length = 8 := by rw [hY2.length_eq, List.length_take, List.length_drop]; omega
  -- the leaf: the ghosts at the frame's top
  have leaf : ∀ σ' : List (Nat × Sym), gsOk σ' (idG [20, 21] ++ [(31, hS), (30, .lit 8),
      (32, .bin .sub .W64 (.var 21) hS)]) = true →
      gOf σ' E 20 = vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧
        gOf σ' E 31 = BitVec.ofNat 64 (hl cur) ∧ gOf σ' E 30 = BitVec.ofNat 64 8 ∧
        gOf σ' E 32 = BitVec.ofNat 64 (cur.length - hl cur) := fun σ' hg =>
    ⟨(gOf_of hg (j := 20) (x := .var 20) (by decide) E).trans e20,
      (gOf_of hg (j := 21) (x := .var 21) (by decide) E).trans e21,
      (gOf_of hg (j := 31) (x := hS) (by decide) E).trans (ev_hS v21 (by omega)),
      gOf_of hg (j := 30) (x := .lit 8) (by decide) E,
      (gOf_of hg (j := 32) (x := .bin .sub .W64 (.var 21) hS) (by decide) E).trans (ev_nh v21 (by omega))⟩
  have mem : ∀ {st' : MachineState}, Match E w34.S0 st'.data → ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun hm p => hm.sameOutside_within hA.wf ww34 p fun ⟨q, hq, _⟩ => by cases hq
  have keep : ∀ {st' : MachineState}, Match E w34.S0 st'.data → ∀ {v : BitVec 64} {Ls : List T},
      EAt st.data v Ls → EAt st'.data v Ls := fun hm _ _ h => ElemsAt.of_eq pairAt_local h fun t _ => mem hm _
  have now : ∀ {st' : MachineState}, Match E w34.S0 st'.data → RtNow 16 rt S σ xs m0 σc st'.data := fun hm =>
    (leaf_so hpre hSt hA hA0 hAd hm (ww_of_edgeOk2 ok34Lp) hlim).2.2 hrt
  have hR : Ins keyR (srcR cur) (Y2 ++ (srcR cur).drop 8) 8 :=
    ins8 (by simp only [srcR, List.length_drop]; omega) hY2 hYs2
  have hR8 : (Y2 ++ (srcR cur).drop 8).take 8 = Y2 := List.take_left' hY28
  have c8 : (SBool.cmp .ult .W64 (.lit 8) hS).eval E = decide (8 < hl cur) :=
    ev_ltN rfl (ev_hS v21 (by omega)) (by decide) (by omega)
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) w34 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `8 < h`: the left half's insertion
    have h8 : 8 < hl cur := of_decide_eq_true (c8.symm.trans hc.1)
    have hL : Ins keyR (srcL cur) (Y ++ (srcL cur).drop 8) 8 :=
      ins8 (by simp only [srcL, List.length_take]; omega)
        (by rw [srcL, List.take_take, Nat.min_eq_left (by omega)]; exact hY) hYs
    have hL8 : (Y ++ (srcL cur).drop 8).take 8 = Y := List.take_left' hY8
    obtain ⟨g20, g21, g31, g30, g32⟩ := leaf _ g_34L
    refine Eventually.done _ ⟨4, _, to_top (s := rng) (T := tLp) (P' := fact rt S σ xs m0 4) hpre hSt hA hA0 hAd hm hpc
      ok34Lp hlim rfl rfl rfl rfl (by decide) shrLp ⟨σc, pre, cur, ⟨⟨(Coarsen.df_leaf hm).trans hdf, now hm,
        keep hm hpv, hperm, hdone⟩, ⟨by rw [setG_ne (by decide)]; exact g20, by rw [setG_ne (by decide)]; exact g21,
        h33⟩, by omega, keep hm hcv, 8, _, _, ⟨⟨by omega, by omega, hR, by rw [hR8]; exact keep hm hYv2,
        by rw [setG_ne (by decide)]; exact g30, by rw [setG_ne (by decide)]; exact g31,
        by rw [setG_ne (by decide)]; exact g32⟩, hL, by rw [hL8]; exact keep hm hYv⟩, h8⟩,
        parts_zero rfl _⟩⟩
  · -- `h = 8`: the left half sorted, the right half's insertion
    have h8 : hl cur = 8 := by have := of_decide_eq_false (c8.symm.trans hc.1); omega
    obtain ⟨g20, g21, g31, g30, g32⟩ := leaf _ g_34R
    have hT := to_top (s := rng) (T := tRp) (P' := fun _ _ => True) hpre hSt hA hA0 hAd hm hpc ok34Rp hlim rfl rfl rfl
      rfl (by decide) shrRp trivial
    set gT := setG (gOf (σOf tRp w34.S0) E) 17 (gOf (σOf tRp w34.S0) E 17 + BitVec.ofNat 64 (rng.F - 48))
    have gk : ∀ j, j ≠ 17 → j ≠ 42 → (j, Sym.var j) ∈ gRpN →
        gOf (σOf rp topRp.S) (topRp.envAt k gT st'.data) j = gOf (σOf tRp w34.S0) E j := fun j h17 _ hj => by
      rw [gOf_of gTRp hj]; exact setG_ne h17
    refine Eventually.done _ ⟨8, _, to_rp hpre hS8 hT ⟨⟨(Coarsen.df_leaf hm).trans hdf, now hm, keep hm hpv, hperm,
      hdone⟩, ⟨by rw [gk 20 (by decide) (by decide) (by decide)]; exact g20,
        by rw [gk 21 (by decide) (by decide) (by decide)]; exact g21, h33⟩, by omega, keep hm hcv,
      ⟨8, _, by omega, by omega, hR, by rw [hR8]; exact keep hm hYv2,
        by rw [gk 30 (by decide) (by decide) (by decide)]; exact g30,
        by rw [gk 31 (by decide) (by decide) (by decide)]; exact g31,
        by rw [gk 32 (by decide) (by decide) (by decide)]; exact g32⟩,
      Y, by rw [srcL, h8]; exact hY, hYs, keep hm hYv⟩⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
