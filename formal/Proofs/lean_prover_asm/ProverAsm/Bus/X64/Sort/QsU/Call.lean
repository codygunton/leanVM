module

public import ProverAsm.Bus.X64.Sort.QsL.Back
public import ProverAsm.Bus.X64.Sort.QsU.Back

/-!
# `quicksort<usize>`: the call on the left part, the step after it, the entry

`bkL_step`: after the partition by `<`, the pivot back to the count and the call of `quicksort` on the left part with
the ancestor pivot and the limit decremented (`rec_pre`), back at `rc` with the left part sorted (`rec_mem`) and the
pivot joining the done prefix. `rc_step`: the small sort or the loop on the right part, the pivot the ancestor.
`entry_step`: the small sort below `33` elements, else the loop's head.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeLt4
open QsL (σOf limOf keeps)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The frame's bytes, with the return address's, are the stack's. -/
theorem frame_scr (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {i : Nat} (hi : i < F + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hF]
  omega

/-- **After the partition by `<`**: the pivot back to the count and the call of `quicksort` on the left part, back
at `rc` with a right part shorter than `cur`; or a stop. -/
theorem bkL_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {S' : Nat} (hS' : S' + F ≤ S)
    {L' : Nat} (hL' : L - 1 ≤ L') (hq : 0 < L → QuicksortS NoStop quicksortUsizeLabel rt S' UsizeAt 8 Le L') {z : Bool}
    (hA : AtQ 8 F k S σ xs m0 (bkL z) (PBk rt S L σ xs m0 false z) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtQ 8 F k S σ xs m0 rc (PRc rt S L σ xs m0) g' st' ∧
      (g' 43).toNat < (g 21).toNat) ∨ NoStop st') st := by
  have hA' : AtQ 8 F k S σ xs m0 (bkc false z) (PBk rt S L σ xs m0 false z) g st := hA
  obtain ⟨_σc0, pre0, p0, ys0, M0, kk0, hP0, hMp0, -, hkM0, hz0, h300, h400⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wBkL z
  set A := bkL z with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen0 := part_len hP0
  have hML0 := hMp0.length_eq
  have hA0 : A.rs[0]? = some (17, F + 8) := bkc_rs0 false z
  have hAd : ∀ q ∈ A.dirty, q = (0, 0, F) := bkc_dirty' false z
  have e18 : g 18 = gotAddr "memcpy" := base_got hA (bkc_rs1 false z) (bkc_labels false z)
  have b17 := base_fr hA
  have e40' : z = false → g 40 = off (reg m0 .rdi) (8 * (pre0.length + kk0)) := fun hzz => by
    rw [h400 hzz, hP0.v, off, off, addr_add, Nat.mul_add]
  set ks := [RK.got, .el pre0.length 1] ++ (if z then [] else [RK.el (pre0.length + kk0) 1]) with hks
  have hrs : A.regions g = (g 17, F + 8) :: ks.map fun κ => (κ.addr m0, κ.size) := by
    rw [show A.regions g = (bkc false z).regions g from rfl, bkc_regions]
    cases hzz : z
    · rw [hks, hzz]; show [_, (g 18, 8), (g 20, 8), (g 40, 8)] = _; rw [e18, hP0.v, e40' hzz]; rfl
    · rw [hks, hzz]; show [_, (g 18, 8), (g 20, 8)] = _; rw [e18, hP0.v]; rfl
  have hk1 : z = false → 1 ≤ kk0 := fun hzz => by
    rcases Nat.eq_zero_or_pos kk0 with h | h
    · rw [← hz0] at h; rw [h] at hzz; cases hzz
    · exact h
  have hregs := (regs_ok (B := A) (g' := g) (ks := ks) hpre hrs (fun κ hκ => by
      rw [hks] at hκ
      cases z <;> simp at hκ <;> rcases hκ with rfl | rfl | rfl <;>
        first | trivial | exact ⟨by decide, by omega⟩)
    (fun r κ h => by
      rw [show A.born = (bkc false z).born from rfl, bkc_born]
      rw [hks] at h
      cases z <;> rcases r with _ | _ | _ | r <;> simp at h <;> subst h <;> simp [RK.born])
    (by
      rw [hks]
      cases hzz : z
      · have := hk1 hzz; simp [RK.Dis]; omega
      · simp [RK.Dis])).1
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold bkLOk at h
    cases hst : lf.stop with
    | call l i =>
      rw [hst] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      show _ = _
      rw [h.1.1.1.1.1.1.1.1.1.1.1.2]
      rfl
    | stuck _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st1 ⟨hm, hc', hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold bkLOk at h
  cases hst : lf.stop with
  | stuck _ =>
    rw [hst] at h
    have := QsL.condB_eval hc' h
    rw [cntOut, ev_not, ev_ult, ev_var, ev_var, show E0.vars 30 = g 30 from rfl, show E0.vars 21 = g 21 from rfl,
      h300, hP0.n, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  | call l i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl', hi⟩, hW⟩, hok⟩, s22⟩, s41⟩, s42⟩, s43⟩, rsp⟩, rdi⟩, rsi⟩, rdx⟩, rcx⟩ := h
    subst hl' hi
    have hw' := ww_of_callOk2 hok
    obtain ⟨σc, pre, p, ys, Lp, R, hrt1, hv1, hperm, hdone, hanc, hcp, hL, hR, -, e20, e21, e30, hlim, hdf1, hLR,
      hl, hk1', -, hzL, hrt0⟩ := bk_after hpre hS hA' hm hw' hW
    have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hperm.length_eq
    have hpl : pre.length = pre0.length := by
      have := congrArg BitVec.toNat (e20.symm.trans hP0.v)
      rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega
    have hkl : Lp.length = kk0 := by
      have := congrArg BitVec.toNat (e30.symm.trans h300)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1'
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show E0.regions[0]? = some (g 17, F + 8) by show (A.regions g)[0]? = _; rw [hrs]; rfl),
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b17]
    have hn : ys.length + 1 < 2 ^ 64 := by omega
    have hloop : Loop UsizeAt 8 Le xs m0 g st1.data pre (Lp ++ p :: R) := by
      refine ⟨by simpa using hv1, (List.Perm.append_left pre hcp.symm).trans hperm, QsL.Done.perm hdone hcp.symm,
        e20, ?_, QsL.AncOk.perm hanc hcp.symm⟩
      rw [e21]; congr 1; simp only [List.length_append, List.length_cons]; omega
    have hrcx : (reg st1.data .rcx).toNat % 2 ^ 32 ≤ L' := by
      obtain ⟨hL0, hL1, hL2⟩ := hlim
      rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rcx, ev_trunc32, Nat.mod_mod]
      show (g 22).toNat % 2 ^ 32 ≤ L'
      rw [Nat.mod_eq_of_lt hL1]; omega
    have hrsi : (reg st1.data .rsi).toNat = Lp.length := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
      show (g 30).toNat = _
      rw [e30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hPc : QuicksortPre rt S' σc UsizeAt 8 Le L' Lp st1.data :=
      rec_pre usizeAt_local usizeAt_mapped hpre hS' (by decide) hrt1 hk01 hrsp hloop (hm.regs .rdi _ rdi) hrsi
        (hm.regs .rdx _ rdx) hrcx hdf1
    have tv : (off (reg m0 .rdi) (8 * pre.length)).toNat = (reg m0 .rdi).toNat + 8 * pre.length := by
      rw [off, toNat_add_ofNat _ _ (by omega)]
    set G := InRange (off (reg m0 .rdi) (8 * pre.length)) (8 * Lp.length) with hGd
    have hGs : ∀ a, G a → Sl 8 xs m0 a := fun a ha => by
      rw [hGd, inRange_iff (by rw [tv]; omega), tv] at ha
      unfold Sl; rw [inRange_iff (by omega)]; omega
    have hv20 : reg st1.data .rdi = off (reg m0 .rdi) (8 * pre.length) := (hm.regs .rdi _ rdi).trans e20
    have r2 : (A.regions g)[2]? = some (g 20, 8) := by
      rw [show A.regions g = (bkc false z).regions g from rfl, bkc_regions]; cases z <;> rfl
    have t20 : (g 20).toNat = (reg m0 .rdi).toNat + 8 * pre.length := by rw [e20, tv]
    refine Eventually.mono (call_at (B := rc)
      (P' := fun g' d => PRc rt S L σ xs m0 g' d ∧ (g' 43).toNat < (g 21).toNat) hpre hS hS' hA hA0 hAd hregs
      hrt0 rfl rfl (fun _ _ q hq => nomatch hq) rfl hm hrsp hpc (hq hlim.1 σc Lp) hPc rfl hok hl (G := G)
      (fun a ha => .inl (hGs a ha)) (fun r b n hr hb i hi hGi => ?_) (fun a ha => ?_) (fun d2 hq2 => ?_)
      (fun d2 σc' hq2 hrt2 hpost hdf2 => ?_)) fun st2 h => h.imp (fun ⟨g', hA2⟩ => ⟨g', AtQ.withP hA2 hA2.p.1,
        hA2.p.2⟩) id
    · -- a region the call writes: `v[0]`, in its written ranges
      have hsl := hGs _ hGi
      rw [hGd, inRange_iff (by rw [tv]; omega), tv] at hGi
      have hLp0 : Lp ≠ [] := fun h0 => by rw [h0] at hGi; simp at hGi; omega
      have hz' : z = false := by cases hzz : z; rfl; exact absurd (hzL.mp hzz) hLp0
      rw [hrs] at hr
      match r, hr with
      | 0, hr =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr).symm
        exact absurd (by rw [b17]; exact frame_scr hpre hS hi) (sl_byte hpre hsl).2.2
      | 1, hr =>
        simp only [List.getElem?_cons_succ, hks, List.cons_append, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hr
        rcases hb with hb | hb
        · rw [show A.born = (bkc false z).born from rfl, bkc_born] at hb
          cases z <;> simp at hb
        · cases hb
      | 2, hr =>
        have hr' : (A.regions g)[2]? = some (b, n) := by rw [hrs]; exact hr
        rw [r2] at hr'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
        refine ⟨(2, 0, 8), by rw [hz']; simp, g 20, 8, r2, ?_, ?_⟩ <;> simp only <;>
          rw [toNat_add_ofNat _ _ (by omega)] <;> omega
      | 3, hr =>
        rw [hks, hz'] at hr
        simp only [List.getElem?_cons_succ, List.cons_append, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [RK.addr, RK.size] at hGi hi
        rw [off, addr_add, toNat_add_ofNat _ _ (by omega)] at hGi
        have := hLR
        omega
      | r + 4, hr =>
        rw [hks] at hr
        cases z <;> simp at hr
    · -- the written ranges: in the slice
      obtain ⟨q, hq', b, n, hb, h1, h2⟩ := ha
      have hz' : z = false := by
        cases z
        · rfl
        · simp at hq'
      rw [hz'] at hq'
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq'
      subst hq'
      have hb' : (A.regions g)[2]? = some (b, n) := hb
      rw [r2] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact .inl (InSl.sl hpre (show InSl 8 xs m0 (g 20) 8 from ⟨8 * pre.length, by omega, e20⟩)
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega))
    · -- the callee's return
      obtain ⟨σ'', ys2, hpost, hlive, hno, -, -, -, hdf2⟩ := hq2
      rw [hv20] at hpost hno
      exact ⟨σ'', hpost, hlive, hno, hdf2⟩
    · -- after the call: the left part sorted, the pivot in place
      obtain ⟨-, ys2, -, -, -, hys2, hp2, hs2, -⟩ := hq2
      set σ' := σOf rc lf.S with hσ'
      have gc : ∀ j, gC σ' [] [] E0 d2 j = (sv σ' j).eval E0 := fun _ => rfl
      have hyl : ys2.length = Lp.length := hp2.length_eq
      rw [hv20] at hys2
      have hmem2 := rec_mem usizeAt_local hpre hrt1 hrsp hS' hk01 (pre := pre) (Lft := Lp) (rest := p :: R)
        (ys := ys2) (by rw [← hloop.2.1.length_eq]; simp) (by simpa using hv1) hpost hys2 hyl
      have hd' := done_join (le := Le) (fun _ _ _ => Nat.le_trans) hdone hcp hL hR hp2 hs2
      have hp' : (pre ++ ys2 ++ [p] ++ R).Perm xs := by
        refine List.Perm.trans ?_ hperm
        rw [List.append_assoc, List.append_assoc, List.singleton_append]
        exact List.Perm.append_left pre ((hp2.append_right (p :: R)).trans hcp.symm)
      have hk60 : Lp.length < 2 ^ 60 := by omega
      have e43 : gC σ' [] [] E0 d2 43 = BitVec.ofNat 64 R.length := by
        rw [gc, s43, QsL.ev_restN (E := E0) e30 e21 (by omega) hn]; congr 1; omega
      refine ⟨⟨hdf2, ⟨hlim.1, ?_⟩, σc', pre ++ ys2 ++ [p], R, hrt2, by simpa using hmem2, hp', hd', by simp,
        ?_, ?_, e43⟩, ?_⟩
      · show (gC σ' [] [] E0 d2 22).toNat < 2 ^ 32 ∧ (gC σ' [] [] E0 d2 22).toNat ≤ L - 1
        rw [gc, s22]; exact hlim.2
      · rw [gc, s41, cntA, add64, ev_add, ev_idx8 (E := E0) (a := .var 30) e30, ev_var,
          show E0.vars 20 = g 20 from rfl, e20, off, off, addr_add,
          show (pre ++ ys2 ++ [p]).length - 1 = pre.length + Lp.length by simp [hyl], Nat.mul_add]
      · rw [gc, s42, ev_nextU e30 e20, show (pre ++ ys2 ++ [p]).length = pre.length + Lp.length + 1 by
          simp [hyl]; omega]
      · rw [e43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
        omega
  | _ => rw [hst] at h; exact absurd h (by simp)

omit [Host] in
theorem limOf_rc : limOf rc = [(0, 0, F)] := by decide

/-- **After the call on the left part**: the small sort or the loop on the right part, the pivot the ancestor. -/
theorem rc_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S)
    (hsm : ∀ g st, AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st →
      Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st)
    (hA : AtQ 8 F k S σ xs m0 rc (PRc rt S L σ xs m0) g st) :
    Eventually (step1 Host.exe) (RNext k S L rt σ xs m0 ((g 43).toNat + 1)) st := by
  obtain ⟨hdf, hlim, σc, pre, cur, hrt, hv, hperm, hdone, hne, e41, e42, e43⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wRcOk
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hA0 : rc.rs[0]? = some (17, F + 8) := rfl
  have hAd : ∀ q ∈ rc.dirty, q = (0, 0, F) := cut_dirty'
  have hfr : ∀ q ∈ limOf rc, q.1 = 0 ∧ q.2.2 ≤ F := frame_lim limOf_rc
  set E0 := rc.envAt k g st.data with hE0
  have v43 : (Sym.var 43).eval E0 = BitVec.ofNat 64 cur.length := e43
  have hcl : cur.length < 2 ^ 64 := by omega
  have t43 : (g 43).toNat = cur.length := by rw [e43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold rcOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold rcOk at h
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have mem : ∀ {B σ' p'}, edgeOk2 σ' rc B p' lf.S (limOf rc) = true →
        RtNow 8 rt S σ xs m0 σc st'.data ∧ ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ cur) := fun hok => by
      have hw' := ww_of_edgeOk2 hok
      obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' fun q hq => .inl (hfr q hq)
      exact ⟨hrtf hrt, leaf_keep usizeAt_local hpre hS hA hA0 hm hw' hfr hperm.length_eq hv⟩
    have hl : LimOk 8 F xs m0 rc g (limOf rc) := fun q hq => .inl (hfr q hq)
    have hdf' : st'.data.df = false := (Coarsen.df_leaf hm).trans hdf
    rcases h with ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩ | ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩
    · have hc33 : cur.length < 33 := by
        have := QsL.condB_eval hc h33
        rw [QsL.ult_lit v43 hcl (by decide)] at this
        exact of_decide_eq_true this
      simp only [σSm, Bool.and_eq_true, beq_iff_eq] at hσ
      obtain ⟨hrt', hv'⟩ := mem hok
      exact (hsm _ _ (into_sm hpre hS hA hA0 rfl rfl hAd hm (by rw [hpc, hi]) hok hl hdf' hrt' hv' hperm hdone
        (by show (sv _ 20).eval E0 = _; rw [hσ.1]; exact e42)
        (by show (sv _ 21).eval E0 = _; rw [hσ.2]; exact e43) hc33)).mono fun _ h => .inl h
    · have hc33 : 33 ≤ cur.length := by
        have := QsL.condB_eval hc h33
        rw [QsL.ult_lit v43 hcl (by decide)] at this
        have := of_decide_eq_false this
        omega
      obtain ⟨hrt', hv'⟩ := mem hok
      refine .done _ (.inr ⟨_, into_lp hpre hS hA hA0 rfl rfl hAd hm (by rw [hpc, hi]) hok hl hσ hdf' hrt' hv' hperm
        hdone e42 e43 (by show (g 22).toNat < 2 ^ 32 ∧ (g 22).toNat ≤ L; exact ⟨hlim.2.1, by have := hlim.2.2; omega⟩) (.inr (.inr ⟨hne, e41⟩)) hc33, ?_⟩)
      simp only [σLpU, Bool.and_eq_true, beq_iff_eq] at hσ
      show ((sv _ 21).eval E0).toNat < _
      rw [hσ.1.1.1.1.2, v43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, t43]
      omega
  | _ => rw [hst] at h; exact absurd h (by simp)

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r :=
  (entryG_low (by cases r <;> decide)).trans (fixedG_reg m0 F r)

omit [Host] in
theorem limOf_entry : limOf entry = [(0, 0, F)] := by decide

/-- **From the entry**: the small sort below `33` elements, else the loop's head. -/
theorem entry_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S)
    (hsm : ∀ g st, AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st →
      Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st) :
    Eventually (step1 Host.exe) (fun st => DonePS NoStop UsizeAt 8 Le rt S σ xs m0 st ∨
      ∃ g, AtQ 8 F k S σ xs m0 lp (PLp UsizeAt 8 Le rt S L σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hlb := len_bound hpre
  have hA0 : entry.rs[0]? = some (17, F + 8) := rfl
  have hA1 : entry.rs[1]? = some (18, 8) := rfl
  have hAd : ∀ q ∈ entry.dirty, q = (0, 0, F) := fun q h => nomatch h
  have hfr : ∀ q ∈ limOf entry, q.1 = 0 ∧ q.2.2 ≤ F := frame_lim limOf_entry
  have hl : LimOk 8 F xs m0 entry (g0 m0) (limOf entry) := fun q hq => .inl (hfr q hq)
  set E0 := entry.envAt k (g0 m0) m0 with hE0
  have e5 : (Sym.var 5).eval E0 = reg m0 .rdi := g0_reg .rdi
  have e4 : (Sym.var 4).eval E0 = BitVec.ofNat 64 xs.length :=
    (g0_reg .rsi).trans (eq_ofNat_of (by omega) hpre.1.1.2.2.1)
  have hrt0 := rtNow_entry hpre
  have hv0 : ElemsAt UsizeAt 8 m0.dmem (reg m0 .rdi) xs := hpre.1.1.2.1
  have off0 : reg m0 .rdi = off (reg m0 .rdi) (8 * ([] : List Nat).length) := by simp [off]
  obtain ⟨lv, hw, hall⟩ := wEntOk
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold entOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold entOk at h
  cases hst : lf.stop with
  | «at» i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have mem : ∀ {B σ' p'}, edgeOk2 σ' entry B p' lf.S (limOf entry) = true →
        RtNow 8 rt S σ xs m0 σ st'.data ∧ ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) xs := fun hok => by
      have hw' := ww_of_edgeOk2 hok
      obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl
      exact ⟨hrtf hrt0, leaf_keep usizeAt_local hpre hS hA hA0 hm hw' hfr rfl hv0⟩
    have hdf' : st'.data.df = false := (Coarsen.df_leaf hm).trans hA.p
    rcases h with ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩ | ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩
    · have hc33 : xs.length < 33 := by
        have := QsL.condB_eval hc h33
        rw [QsL.c33, ev_not, QsL.ult_lit e4 (by omega) (by decide)] at this
        simpa using this
      simp only [σSm, Bool.and_eq_true, beq_iff_eq] at hσ
      obtain ⟨hrt', hv'⟩ := mem hok
      exact (hsm _ _ (into_sm (pre := []) (cur := xs) hpre hS hA hA0 hA1 rfl hAd hm (by rw [hpc, hi]) hok hl hdf'
        hrt' (by simpa using hv') (by simp) (done_nil _)
        (by show (sv _ 20).eval E0 = _; rw [hσ.1, e5]; exact off0)
        (by show (sv _ 21).eval E0 = _; rw [hσ.2]; exact e4) hc33)).mono fun _ h => .inl h
    · have hc33 : 33 ≤ xs.length := by
        have := QsL.condB_eval hc h33
        rw [QsL.c33, ev_not, QsL.ult_lit e4 (by omega) (by decide)] at this
        simpa using this
      obtain ⟨hrt', hv'⟩ := mem hok
      refine .done _ (.inr ⟨_, into_lp (pre := []) (cur := xs) hpre hS hA hA0 hA1 rfl hAd hm (by rw [hpc, hi]) hok
        hl hσ hdf' hrt' (by simpa using hv') (by simp) (done_nil _) (by rw [e5]; exact off0) e4 ?_ ?_ hc33⟩)
      · rw [ev_trunc32]
        exact ⟨Nat.mod_lt _ (by decide), hpre.1.2.2.2⟩
      · show AncOk UsizeAt 8 Le m0 (g0 m0 3) [] xs
        rw [show g0 m0 3 = reg m0 .rdx from g0_reg .rdx]
        rcases hpre.1.2.1 with h | ⟨p, hp', hle⟩
        · exact .inl h
        · by_cases h0 : reg m0 .rdx = 0
          · exact .inl h0
          · exact .inr (.inl ⟨rfl, rfl, h0, p, hp', hle⟩)
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsU
