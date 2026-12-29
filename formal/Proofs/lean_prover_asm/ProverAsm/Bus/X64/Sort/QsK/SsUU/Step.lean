module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Sort4
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Halves

/-!
# `quicksort<(usize, usize)>`'s small sort: from `ss` into the frame's top

`ss_step`: from `ss`, the small sort's start, the function's end (below `2` elements, the slice sorted as it is) or a
cut of the frame's top (`node`): below `8` elements `s2`; from `8`, after the inlined `sort4_stable`s, `lp` or `rp`;
from `16`, after the two `sort8_stable` calls, `lp` or `rp`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-- The walk's test `n ≤ c`. -/
theorem ev_leL [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (c : Nat)
    (hc : c < 2 ^ 64) :
    ((SBool.cmp .ult .W64 (.var 21) (.lit c)).or (SBool.cmp .eq .W64 (.var 21) (.lit c))).eval E = decide (n ≤ c) := by
  show ((SBool.cmp .ult .W64 (.var 21) (.lit c)).eval E || (SBool.cmp .eq .W64 (.var 21) (.lit c)).eval E) = _
  rw [ev_ultL h21 hn c hc, ev_eqL h21 hn c hc]
  by_cases h : n ≤ c
  · rw [decide_eq_true h]; rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]
  · rw [decide_eq_false h]; simp [show ¬n < c by omega, show n ≠ c by omega]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **The small sort's step into the frame's top**: from `ss`, the function's end, a stop, or a cut of the frame's
top. -/
theorem ss_step (hs8 : Sort8Spec sort8UULabel rt 40 PairAt 16 LexLe) (hp : Placed code k)
    (hpre : Pre LexLe rt S L σ xs m0) (hSt : 40 + uu.F ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtK uu k S σ xs m0 (ss uu) (PSs LexLe rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (fun st' => DoneP PairAt 16 LexLe rt S σ xs m0 st' ∨
      ∃ j g', AtQ 16 F' k S σ xs m0 (node j) (fact rt S σ xs m0 j) g' st') st := by
  obtain ⟨σc, pre, cur, hdf, h33, hrt, hpv, hcv, hperm, hdone, e20, e21⟩ := pss_elim hpre hA.p
  have hv0 : EAt st.data (reg m0 .rdi) (pre ++ cur) := ElemsAt.append.mpr ⟨hpv, by simpa [vC, off] using hcv⟩
  have hF : uu.F = 848 := rfl
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hA0 : (ss uu).rs[0]? = some (17, uu.F + 8) := rfl
  have hAd : ∀ q ∈ (ss uu).dirty, q = (0, 0, uu.F) := fun q hq => List.mem_singleton.mp hq
  have hlim : LimOk 16 uu.F xs m0 (ss uu) g (limOf (ss uu)) := fun q hq => by
    rw [show limOf (ss uu) = [(0, 0, uu.F)] from rfl, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩
  set E := (ss uu).envAt k g st.data with hE
  have v21 : E.vars 21 = BitVec.ofNat 64 cur.length := e21
  have le : ∀ c, c < 2 ^ 64 → ((SBool.cmp .ult .W64 (.var 21) (.lit c)).or (SBool.cmp .eq .W64 (.var 21)
      (.lit c))).eval E =
      decide (cur.length ≤ c) := fun c hc => ev_leL v21 (by omega) c hc
  have lt2 : (SBool.cmp .ult .W64 (.var 21) (.lit 2)).eval E = decide (cur.length < 2) := ev_ultL v21 (by omega) 2
      (by decide)
  -- a leaf that writes nothing: the base and `cur` kept
  have keep : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → writesWithin Sy [] = true →
      edgeOk2 (σOf t530 wSs.S1) (ss uu) t530 1 wSs.S1 (limOf (ss uu)) = true → writesWithin Sy (limOf (ss uu)) = true →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur := by
    intro st' Sy hm hw _ hw'
    have mem : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
      fun p => hm.sameOutside_within hA.wf hw p fun ⟨q, hq, _⟩ => by cases hq
    have kp : ∀ {v : BitVec 64} {Ls : List T}, EAt st.data v Ls → EAt st'.data v Ls := fun h =>
      ElemsAt.of_eq pairAt_local h fun t _ => mem _
    exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, (leaf_so hpre (by omega) hA hA0 hAd hm hw' hlim).2.2 hrt, kp hpv, hperm,
      hdone⟩, kp hcv⟩
  -- the frame's top's ghosts after `to_top`
  have top_g : ∀ {T' : Cut2} {Sy : SState}, σOf T' Sy = [(20, .var 20), (21, .var 21), (31, SsUU.hS)] →
      ∀ c, setG (gOf (σOf T' Sy) E) 17 c 20 = vC m0 pre ∧ setG
          (gOf (σOf T' Sy) E) 17 c 21 = BitVec.ofNat 64 cur.length ∧
        setG (gOf (σOf T' Sy) E) 17 c 31 = BitVec.ofNat 64 (hl cur) := by
    intro T' Sy hσ c
    refine ⟨?_, ?_, ?_⟩ <;> rw [setG_ne (by decide)] <;> unfold gOf <;> rw [hσ]
    · exact e20
    · exact e21
    · exact ev_hS v21 (by omega)
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wSs ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below `2`: the return
    have h2 : cur.length < 2 := by
      have : (SBool.cmp .ult .W64 (.var 21) (.lit 2)).eval E = true := hc.1
      rw [lt2] at this
      exact of_decide_eq_true this
    have mem : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p :=
      fun p => hm.sameOutside_within hA.wf wwSsRet p fun ⟨q, hq, _⟩ => by cases hq
    refine .done _ (.inl (ret_done hA hm hpc okSsRet
      ((leaf_so hpre (by omega) hA hA0 hAd hm wwSsRet (fun q hq => by cases hq)).2.2 hrt)
      (ElemsAt.of_eq pairAt_local hv0 fun t _ => mem _) hperm hdone (List.Perm.refl cur)
      (SmallP.pairwise_short h2) ((Coarsen.df_leaf hm).trans hdf)))
  · -- below `8`: into `s2`
    have h2 : ¬cur.length < 2 := by
      have : (SBool.cmp .ult .W64 (.var 21)
          (.lit 2)).eval E = false := hc.2.2.1
      rw [lt2] at this
      exact of_decide_eq_false this
    have h8 : cur.length ≤ 7 := by
      have : ((SBool.cmp .ult .W64 (.var 21) (.lit 7)).or (SBool.cmp .eq .W64 (.var 21)
          (.lit 7))).eval E = true := hc.1
      rw [le 7 (by decide)] at this
      exact of_decide_eq_true this
    obtain ⟨hB, hv⟩ := keep hm wwSsT okSsT (ww_of_edgeOk2 okSsT)
    have hT := to_top (s := uu) (T := t530) (P' := fun _ _ => True) hpre (by omega) hA hA0 hAd hm hpc okSsT hlim rfl rfl
      rfl rfl (by decide) shrT trivial
    obtain ⟨g20, g21, g31⟩ := top_g σSsT (gOf (σOf t530 wSs.S1) E 17 + BitVec.ofNat 64 (uu.F - 48))
    exact .done _ (.inr ⟨0, _, to_s2 hpre (by omega) hT hlen (by omega) (by omega) g20 g21 g31 hB hv⟩)
  · -- from `8`, below `16`: the inlined `sort4_stable`s
    have h2 : ¬cur.length < 2 := by
      have : (SBool.cmp .ult .W64 (.var 21)
          (.lit 2)).eval E = false := hc.2.2.1
      rw [lt2] at this
      exact of_decide_eq_false this
    have h8 : ¬cur.length ≤ 7 := by
      have : ((SBool.cmp .ult .W64 (.var 21) (.lit 7)).or (SBool.cmp .eq .W64 (.var 21)
          (.lit 7))).eval E = false := hc.1
      rw [le 7 (by decide)] at this
      exact of_decide_eq_false this
    have h16 : cur.length ≤ 15 := by
      have : ((SBool.cmp .ult .W64 (.var 21) (.lit 15)).or (SBool.cmp .eq .W64 (.var 21)
          (.lit 15))).eval E = true := hc.2.1
      rw [le 15 (by decide)] at this
      exact of_decide_eq_true this
    obtain ⟨hB, hv⟩ := keep hm wwSsT okSsT (ww_of_edgeOk2 okSs357)
    have hT := to_top (s := uu) (T := t357) (P' := fun _ _ => True) hpre
        (by omega) hA hA0 hAd hm hpc okSs357 hlim rfl rfl
      rfl rfl (by decide) shr357 trivial
    obtain ⟨g20, g21, g31⟩ := top_g σSs357 (gOf (σOf t357 wSs.S1) E 17 + BitVec.ofNat 64 (uu.F - 48))
    have h8' := to_s8 hpre (by omega) hT hlen (by omega) (by omega) g20 g21 g31 hB hv
    exact ((s8_step hp hpre (by omega) h8').bind fun st2 ⟨g2, h2⟩ => (q1_step hp hpre (by omega) h2).bind
      fun st3 ⟨g3, h3⟩ => q2_step hp hpre (by omega) h3).mono fun _ h => .inr h
  · -- from `16`: the first `sort8_stable` call
    have h16 : ¬cur.length ≤ 15 := by
      have : ((SBool.cmp .ult .W64 (.var 21) (.lit 15)).or (SBool.cmp .eq .W64 (.var 21)
          (.lit 15))).eval E = false := hc.1
      rw [le 15 (by decide)] at this
      exact of_decide_eq_false this
    have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 uu.F, uu.F + 8) := by
      show some (g 17, uu.F + 8) = _; rw [base_fr hA]
    obtain ⟨rsp, rdi, rsi, rdx⟩ := regsSs26
    have hrdi : reg st1.data .rdi = vC m0 pre := by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]; exact e20
    have hrsi : reg st1.data .rsi = el (sp m0) 0 := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi, el_zero, SmallP.ev_ptr0 h0, sp_base]
    have hrdx : reg st1.data .rdx = el (sp m0) cur.length := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx, ev_add, ev_add, ev_lit, SmallP.ev_ptr0 h0,
        ev_sh4 (x := .var 21) (h := cur.length) v21 (by omega), arg_sp, sp_base]
    have hvs : InSl 16 xs m0 (vC m0 pre) (8 * 16) := ⟨16 * pre.length, by omega, rfl⟩
    have e0 : el (vC m0 pre) 0 = vC m0 pre := el_zero _
    have hc8 := eat_drop_take hcv (j := 0) (by omega) 8
    rw [e0, List.drop_zero] at hc8
    refine (call8 (B := c26) (P' := fun g d => ∃ σc pre cur, P26 rt S σ xs m0 σc pre cur g d) hs8 hpre hSt hA rfl rfl
      hrt hdf rfl rfl rfl rfl hm rsp wwSs26 hpc rfl okSs26 (ys := cur.take 8) (by simp only [List.length_take]; omega)
      hc8 hvs hrdi hrsi hrdx (by omega) (by omega) (by omega)
      fun d2 σc' Y hrt2 hdf2 hkS hkF hY2 hp2 hs2 => ?_).bind fun st2 h => ?_
    · have g20 : gC (σOf c26 wSs.S2) [] [] E d2 20 = vC m0 pre := by
        show (sv _ 20).eval E = _; rw [σSs26]; exact e20
      have g21 : gC (σOf c26 wSs.S2) [] [] E d2 21 = BitVec.ofNat 64 cur.length := by
        show (sv _ 21).eval E = _; rw [σSs26]; exact e21
      have ep : off (reg m0 .rdi) (16 * 0) = reg m0 .rdi := BitVec.add_zero _
      refine ⟨σc', pre, cur, ⟨⟨hdf2, hrt2, ?_, hperm, hdone⟩, ⟨g20, g21, h33⟩, by omega,
        eat_keepS (o := pre.length) (Ls := cur) hkS hend (by omega) hcv, Y, hp2, hs2,
            (by rw [← el_zero (sp m0)]; exact hY2)⟩⟩
      have := eat_keepS (o := 0) (Ls := pre) hkS hend (by omega) (by rw [ep]; exact hpv)
      rwa [ep] at this
    · rcases h with ⟨g2, h2⟩ | h
      · refine (c26_step hs8 hp hpre hSt h2).bind fun st3 h3 => ?_
        rcases h3 with ⟨g3, h3⟩ | h3
        · exact (c34_step hp hpre (by omega) h3).mono fun _ h => .inr h
        · exact .done _ (.inl (.inr h3))
      · exact .done _ (.inl (.inr h))

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
