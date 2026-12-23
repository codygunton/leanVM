module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Right

/-!
# `quicksort<Range<usize>>`'s small sort: the merge's loop

`mg_step`: one step of `bidirectional_merge` from each end, as `SmallP.Merge`'s over the key `keyR`: the fronts'
smaller (the left one's on a tie) to the output's front, the backs' larger (the right one's on a tie) to its back
(`SmallP.ends_step`); then the loop again, or after `h` steps its end `od`. The code's compares are of the ranges'
starts (`ltL`); a front steps by a `setb` byte (`ev_advF`), a back by `-16` or `0` (`ev_back`). The spill is kept.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss ProverAsm.Bus.X64.Sort.QsK.SsF
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR cpB put_elem tle leB ends_step ends_counts)
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05

set_option Elab.async false

@[expose] public section

/-! ## The code's steps -/

/-- A byte set into a word's low byte, then truncated: the byte. -/
theorem trunc_merge8 (v y : BitVec 64) :
    UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 v y) = UnOp.apply .trunc .W8 y := by
  show ext .W8 (low .W8 (v.replaceLow (low .W8 y))) = ext .W8 (low .W8 y)
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [low, Width.bits] at hi ⊢
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := (y.setWidth 8)) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [show i < 64 by omega]
  rw [h]
  simp [BitVec.getLsbD_eq_getElem (show i < 64 by omega)]

section
variable [Kraken.Labels] {E : Env}

/-- A front's step: `16` for the compare. -/
theorem ev_advF (x : Sym) (c : SBool) :
    (advF x c).eval E = if c.eval E then BitVec.ofNat 64 16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8
    (BinOp.apply .merge .W8 (x.eval E) (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
    (BitVec.ofNat 64 4) = _
  rw [trunc_merge8]
  cases c.eval E <;> decide

/-- A back's step: `0` for the compare, else `-16`. -/
theorem ev_back (c : SBool) :
    (Sym.bin .shl .W64 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (bit c)) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 0 else BitVec.ofNat 64 m16 := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

/-- The other back's step: `-16` for the compare, else `0`. -/
theorem ev_backX (c : SBool) :
    (Sym.bin .shl .W64 (.bin .sub .W64 (.lit 0) (bit c)) (.lit 4)).eval E =
      if c.eval E then BitVec.ofNat 64 m16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 0)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 4) = _
  cases c.eval E <;> decide

omit [Kraken.Labels] in
/-- `16` on, or not. -/
theorem add_if16 (c : Bool) (s : BitVec 64) (j : Nat) :
    (if c then BitVec.ofNat 64 16 else BitVec.ofNat 64 0) + el s j = el s (if c then j + 1 else j) := by
  cases c
  · exact BitVec.zero_add _
  · rw [BitVec.add_comm]; exact el_succ _ _

omit [Kraken.Labels] in
/-- `16` back, or not. -/
theorem add_ifm16 (c : Bool) (s : BitVec 64) {j : Nat} (hj : 1 ≤ j) :
    (if c then BitVec.ofNat 64 m16 else BitVec.ofNat 64 0) + el s j = el s (if c then j - 1 else j) := by
  cases c
  · exact BitVec.zero_add _
  · rw [BitVec.add_comm]; exact el_pred _ hj

/-- **The merge's ghosts** after a step, from the edge's (`gOdM`): the fronts and the backs stepped by the picks, the
output's front one on. -/
theorem step_ghosts {σ' : List (Nat × Sym)} (hg : gsOk σ' gOdM = true) {TF TB : Bool}
    (hF : (ltL 2 1).eval E = !TF) (hB : (ltL 4 3).eval E = !TB) {m0 : MachineData}
    {v : BitVec 64} {h a b p q kk : Nat} (v35 : E.vars 35 = el (sp m0) (h + b)) (v36 : E.vars 36 = el (sp m0) a)
    (v37 : E.vars 37 = el v kk) (v38 : E.vars 38 + BitVec.ofNat 64 16 = el (sp m0) (h + q))
    (v39 : E.vars 39 + BitVec.ofNat 64 16 = el (sp m0) p) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    gOf σ' E 35 = el (sp m0) (h + if TF then b else b + 1) ∧ gOf σ' E 36 = el (sp m0) (if TF then a + 1 else a) ∧
      gOf σ' E 37 = el v (kk + 1) ∧
      gOf σ' E 38 + BitVec.ofNat 64 16 = el (sp m0) (h + if TB then q - 1 else q) ∧
      gOf σ' E 39 + BitVec.ofNat 64 16 = el (sp m0) (if TB then p else p - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gOf_of hg (j := 35) (x := .bin .add .W64 (advF (.load 2 0 8) (ltL 2 1)) (.var 35)) (by simp) E, ev_add,
      ev_advF, hF, ev_var, v35]
    have := add_if16 (!TF) (sp m0) (h + b)
    cases TF <;> exact this
  · rw [gOf_of hg (j := 36) (x := .bin .add .W64 (advF (.reg .rbp) (ltL 2 1).not) (.var 36)) (by simp) E, ev_add,
      ev_advF, ev_not, hF, Bool.not_not, ev_var, v36]
    exact add_if16 TF _ _
  · rw [gOf_of hg (j := 37) (x := addC 16 (.var 37)) (by simp) E, ev_add, ev_lit, ev_var, v37, BitVec.add_comm]
    exact el_succ _ _
  · rw [gOf_of hg (j := 38) (x := .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (bit (ltL 4 3)))
      (.lit 4)) (.var 38)) (by simp) E, ev_add, ev_back, hB, ev_var, BitVec.add_assoc, v38]
    have := add_ifm16 TB (sp m0) (j := h + q) (by omega)
    cases TB
    · exact this
    · rw [show h + q - 1 = h + (q - 1) by omega] at this; exact this
  · rw [gOf_of hg (j := 39) (x := .bin .add .W64 (.bin .shl .W64 (.bin .sub .W64 (.lit 0) (bit (ltL 4 3))) (.lit 4))
      (.var 39)) (by simp) E, ev_add, ev_backX, hB, ev_var, BitVec.add_assoc, v39]
    have := add_ifm16 (!TB) (sp m0) (j := p) hp
    cases TB <;> exact this

/-- The loop's ghosts after a step (`gMgM`): the output's back one back, a step less. -/
theorem step_ghosts2 {σ' : List (Nat × Sym)} (hg : gsOk σ' gMgM = true) {v : BitVec 64} {n h kk : Nat}
    (v40 : E.vars 40 = el v (n - 1 - kk)) (v41 : E.vars 41 = BitVec.ofNat 64 (h - kk)) (hk : kk + 1 < h)
    (hn : h ≤ n - h) (hh : h < 2 ^ 64) :
    gOf σ' E 40 = el v (n - 1 - (kk + 1)) ∧ gOf σ' E 41 = BitVec.ofNat 64 (h - (kk + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [gOf_of hg (j := 40) (x := addC m16 (.var 40)) (by simp) E, ev_add, ev_lit, ev_var, v40,
      show n - 1 - kk = n - 1 - (kk + 1) + 1 by omega, BitVec.add_comm]
    exact (el_pred v (j := n - 1 - (kk + 1) + 1) (by omega)).trans (by rw [Nat.add_sub_cancel])
  · rw [gOf_of hg (j := 41) (x := .bin .sub .W64 (.var 41) (.lit 1)) (by simp) E]
    show BinOp.apply .sub .W64 (E.vars 41) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [v41, ofNat_sub_le (by omega) (by omega), show h - kk - 1 = h - (kk + 1) by omega]

end

/-! ## Into the merge's end -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **Into the merge's end**: the fronts (read only), the output's front, the spill (read only). -/
theorem into_od (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + od.i))
    (hok : edgeOk2 (σOf od Sy) A od 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (e42 : gOf (σOf od Sy) (A.envAt k g st.data) 42 = sp m0 - BitVec.ofNat 64 24)
    (hP : POd LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf od Sy) (A.envAt k g st.data)) st'.data)
    (hsp : Spill m0 cur st'.data) :
    AtQ 16 F' k S σ xs m0 (node 13) (fact rt S σ xs m0 13) (gOf (σOf od Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf od Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨hb, ⟨-, -, h33⟩, h2, W, a, b, p, q, V, -, ⟨ha, -, hb2, -⟩, g36, g35, -, -, g37⟩ := hP'
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hD : D = 848 := rfl
  set E' := (node 13).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r4 : E'.regions[4]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  refine At.of (to_topL (D := D) (P' := fun g d => POd LeR keyR rt S σ xs m0 σc pre cur g d ∧ Spill m0 cur d ∧ SpAt m0 g)
    (locs := [(spL (16 * a), 16), (spL (16 * (hl cur + b)), 16), (vL pre (hl cur), 16), (.stk 0, 24)])
    hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by simp [node, od] at h2 ⊢; omega) ?_ ⟨?_, ?_⟩ ?_
    (fun q hq => by simp [node, od, top, shrinkC, frOnly] at hq) ⟨hP, hsp, e42⟩)
  · show [(g' 36, 16), (g' 35, 16), (g' 37, 16), (g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, spill_addr, g36, g35, g37, e42]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj, node, od] at hro ⊢
  · intro q hq
    simp only [node, od, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | hq
    all_goals first
      | exact al_spill m0 r0 r4 q hq
      | exact (Env.base_eq (by rw [reg_at]; rfl)).symm.trans (ofInt0 _).symm

end

/-! ## A step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {pre : List T}

/-- **A leaf of the merge's loop**: the fronts' pick (region `rf`) to the output's front (region 5), the backs' (region
`rb`) to its back (region 6), then the loop again or its end. -/
theorem mg_leaf (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 mg (fact rt S σ xs m0 12) g st) (hpA : Parts D xs m0 pre mg g)
    (hm : Match (mg.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limOf mg) = true)
    (hw' : writesWithin Sy [frW, (5, 0, 16), (6, 0, 16)] = true) {rf rb : Nat}
    (c5 : cpB Sy 5 0 16 (ldw rf 0) = true) (c6 : cpB Sy 6 0 16 (ldw rb 0) = true)
    {σc : RtState} {cur W V : List T} {TF TB : Bool} {kk a b p q : Nat}
    (hb : Base LeR rt S σ xs m0 σc pre cur st.data) (hsp : Spill m0 cur st.data)
    (hV : EAt st.data (vC m0 pre) V)
    (hVl : V.length = cur.length) (hW : EAt st.data (sp m0) W) (hWl : W.length = cur.length)
    (hG : Gs m0 pre cur g) (h2 : 2 ≤ cur.length) (hkh : kk < hl cur)
    (g37 : g 37 = el (vC m0 pre) kk) (g40 : g 40 = el (vC m0 pre) (cur.length - 1 - kk))
    (g41 : g 41 = BitVec.ofNat 64 (hl cur - kk))
    (x1 : PairAt (mg.envAt k g st.data).mem0 ((mg.envAt k g st.data).base rf + BitVec.ofNat 64 0)
      (W.getD (if TF then a else hl cur + b) default))
    (x2 : PairAt (mg.envAt k g st.data).mem0 ((mg.envAt k g st.data).base rb + BitVec.ofNat 64 0)
      (W.getD (if TB then hl cur + q - 1 else p - 1) default))
    (hE' : ∀ d, EAt d (vC m0 pre) ((V.set kk (W.getD (if TF then a else hl cur + b) default)).set
        (cur.length - kk - 1) (W.getD (if TB then hl cur + q - 1 else p - 1) default)) →
      Ends keyR m0 pre cur W (kk + 1) (if TF then a + 1 else a) (if TF then b else b + 1) (if TB then p else p - 1)
        (if TB then q - 1 else q) ((V.set kk (W.getD (if TF then a else hl cur + b) default)).set
          (cur.length - kk - 1) (W.getD (if TB then hl cur + q - 1 else p - 1) default)) d)
    (hHv : ∀ d, EAt d (sp m0) W → Halves keyR m0 cur d W)
    (hgh : ∀ σ' : List (Nat × Sym), gsOk σ' gOdM = true →
      gOf σ' (mg.envAt k g st.data) 35 = el (sp m0) (hl cur + if TF then b else b + 1) ∧
      gOf σ' (mg.envAt k g st.data) 36 = el (sp m0) (if TF then a + 1 else a) ∧
      gOf σ' (mg.envAt k g st.data) 37 = el (vC m0 pre) (kk + 1) ∧
      gOf σ' (mg.envAt k g st.data) 38 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + if TB then q - 1 else q) ∧
      gOf σ' (mg.envAt k g st.data) 39 + BitVec.ofNat 64 16 = el (sp m0) (if TB then p else p - 1))
    (hx : (st'.pc = Host.addrOf (k + mg.i) ∧ kk + 1 < hl cur ∧
        edgeOk2 (σOf mg Sy) mg mg 1 Sy (limOf mg) = true ∧ gsOk (σOf mg Sy) gMgM = true) ∨
      (st'.pc = Host.addrOf (k + od.i) ∧ kk + 1 = hl cur ∧
        edgeOk2 (σOf od Sy) mg od 1 Sy (limOf mg) = true ∧ gsOk (σOf od Sy) gOdM = true)) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 12 g st.data) st' := by
  set E := mg.envAt k g st.data with hE
  obtain ⟨g20, g21, h33⟩ := hG
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r5 : E.regions[5]? = some (g 37, 16) := by rw [reg_at]; rfl
  have r6 : E.regions[6]? = some (g 40, 16) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  have hVk := el_v_nat hpre hb.2.2.2.1 (i := kk) (by omega)
  have hVn := el_v_nat hpre hb.2.2.2.1 (i := cur.length - 1 - kk) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hV0 hR0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  -- the leaf's stores
  obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
  have hso := hm.sameOutside_within hA.wf hw'
  have p1 := put_elem pairAt_moves pairAt_mapped hm r5 c5 (by decide) (fun _ _ => rfl) x1
  have p2 := put_elem pairAt_moves pairAt_mapped hm r6 c6 (by decide) (fun _ _ => rfl) x2
  rw [g37, BitVec.add_zero] at p1
  rw [g40, BitVec.add_zero, show cur.length - 1 - kk = cur.length - kk - 1 by omega] at p2
  have hlim : ∀ a : BitVec 64, (a.toNat + 1 ≤ (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat + 8 ≤ a.toNat) →
      (a.toNat < (g 37).toNat ∨ (g 37).toNat + 16 ≤ a.toNat) → (a.toNat < (g 40).toNat ∨ (g 40).toNat + 16 ≤ a.toNat) →
      ¬InLim E [frW, (5, 0, 16), (6, 0, 16)] a := fun a h0 h5 h6 => not_lim fun q hq b n hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
  rw [g37] at hlim
  rw [g40] at hlim
  have hv' := run_set_two hV p1 p2 (by rw [hVl]; omega) fun a h1 h2 h3 h4 =>
    hso a (hlim a (by rw [hVl] at h2; omega) (by rw [hVk]; omega) (by rw [hVn]; omega))
  have hW' := ElemsAt.of_eq pairAt_local hW fun i hi => hso _ (hlim _ (by
    rw [toNat_add_ofNat _ _ (by rw [hR0]; omega), hR0]; omega) (by
    rw [toNat_add_ofNat _ _ (by rw [hR0]; omega), hR0, hVk]; omega) (by
    rw [toNat_add_ofNat _ _ (by rw [hR0]; omega), hR0, hVn]; omega))
  have hsp24 : (sp m0 - BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 832 := by
    rw [LayoutTables.rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  have hsp' : Spill m0 cur st'.data := UsizeAt.of_eq hsp fun i hi => hso _ (hlim _ (by
    rw [toNat_add_ofNat _ _ (by rw [hsp24]; omega), hsp24]; omega) (by
    rw [toNat_add_ofNat _ _ (by rw [hsp24]; omega), hsp24, hVk]; omega) (by
    rw [toNat_add_ofNat _ _ (by rw [hsp24]; omega), hsp24, hVn]; omega))
  have f42 : ∀ {B : Cut2} (hg : gsOk (σOf B Sy) gOdM = true), gOf (σOf B Sy) E 42 = sp m0 - BitVec.ofNat 64 24 :=
    fun hg => by rw [gOf_of hg (j := 42) (x := .ptr 0 (-800)) (by simp) E, ev_ptr r0, base_fr hA, spill_eq]
  have hg41 : (g 41).toNat = hl cur - kk := by rw [g41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rcases hx with ⟨hpc, hk, hok, hg⟩ | ⟨hpc, hk, hok, hg⟩
  · obtain ⟨f35, f36, f37, f38, f39⟩ := hgh _ (gsOk_append hg).1
    obtain ⟨f40, f41⟩ := step_ghosts2 (E := E) hg (show E.vars 40 = _ from g40) (show E.vars 41 = _ from g41) hk
      (by omega) (by omega)
    have f20 : gOf (σOf mg Sy) E 20 = vC m0 pre := (gOf_of hg (j := 20) (x := .var 20) (by simp) E).trans g20
    have f21 : gOf (σOf mg Sy) E 21 = BitVec.ofNat 64 cur.length :=
      (gOf_of hg (j := 21) (x := .var 21) (by simp) E).trans g21
    have hA' := into_mg hpre hS hA rfl rfl hpA hm hpc hok (σc := σc) (cur := cur) (f42 (gsOk_append hg).1)
      ⟨hb', ⟨f20, f21, h33⟩, h2, W, kk + 1, _, _, _, _, _, hHv _ hW', hk, hE' _ hv', f36, f35, f39, f38, f37, f40, f41⟩
      hsp'
    have h41' : (gOf (σOf mg Sy) E 41).toNat = hl cur - (kk + 1) := by
      rw [f41, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 12 hA' (μ_inner (n := 12) (n' := 12) rfl (by
      show min 1000 (gOf (σOf mg Sy) E 41).toNat < min 1000 (g 41).toNat
      rw [h41', hg41]; omega) _ _))
  · obtain ⟨f35, f36, f37, f38, f39⟩ := hgh _ hg
    have f20 : gOf (σOf od Sy) E 20 = vC m0 pre := (gOf_of hg (j := 20) (x := .var 20) (by simp) E).trans g20
    have f21 : gOf (σOf od Sy) E 21 = BitVec.ofNat 64 cur.length :=
      (gOf_of hg (j := 21) (x := .var 21) (by simp) E).trans g21
    rw [hk] at f37 hE'
    exact .done _ (Next.to 13 (into_od hpre hS hA rfl rfl hpA hm hpc hok (σc := σc) (cur := cur) (f42 hg)
      ⟨hb', ⟨f20, f21, h33⟩, h2, W, _, _, _, _, _, hHv _ hW', hE' _ hv', f36, f35, f39, f38, f37⟩ hsp')
      (μ_rank (by decide) _ _ _ _))


/-! ## The step -/

/-- **From the merge's loop**: one step from each end, then the loop again, or after `h` steps its end. -/
theorem mg_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 mg (fact rt S σ xs m0 12) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 12 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨hb, hG, h2, W, kk, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hkh,
    ⟨ha, hpp, hbb, hq, hD, hT, hVl, hVt, hVd, hV⟩, g36, g35, g39, g38, g37, g40, g41⟩, hsp, e42⟩, hpA⟩ := hA.p
  have h33 := hG.2.2
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  rw [← hWl] at hD hT hVd hbb hq hVl
  obtain ⟨ha1, hb1, hp1, hq1, ha', hb', hp', hq', hD', hT', hVl', hVt', hVd'⟩ :=
    ends_step keyR (L := W) (V := V) (by omega) hWls hWrs hkh (by omega) ha hbb hpp hq hD hT hVl hVt hVd
  rw [hWl] at hD' hT' hVl' hVt' hVd' hb' hq' hb1 hVl
  have hE' := fun d (hv : EAt d (vC m0 pre) _) =>
    (⟨ha', hp', hb', hq', hD', hT', hVl', hVt', hVd', hv⟩ : Ends keyR m0 pre cur W (kk + 1) _ _ _ _ _ d)
  have hHv' : ∀ d, EAt d (sp m0) W → Halves keyR m0 cur d W := fun d h => ⟨hWl, hWlp, hWls, hWrp, hWrs, h⟩
  set E := mg.envAt k g st.data with hE
  have r1 : E.regions[1]? = some (g 36, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 35, 16) := by rw [reg_at]; rfl
  have r3 : E.regions[3]? = some (g 39, 16) := by rw [reg_at]; rfl
  have r4 : E.regions[4]? = some (g 38, 16) := by rw [reg_at]; rfl
  have p39 := pred_el g39 (by omega)
  have p38 := pred_el g38 (by omega)
  have nA := el_sp_nat hpre hS (j := a) (by omega)
  have nB := el_sp_nat hpre hS (j := hl cur + b) (by omega)
  have nP := el_sp_nat hpre hS (j := p - 1) (by omega)
  have nQ := el_sp_nat hpre hS (j := hl cur + q - 1) (by omega)
  have nK := el_v_nat hpre hb.2.2.2.1 (i := kk) (by omega)
  have nN := el_v_nat hpre hb.2.2.2.1 (i := cur.length - 1 - kk) (by omega)
  -- the runs' ends
  have hWa := run_get hW (j := a) (by omega)
  have hWb := run_get hW (j := hl cur + b) (by omega)
  have hWp := run_get hW (j := p - 1) (by omega)
  have hWq := run_get hW (j := hl cur + q - 1) (by omega)
  have e1 : PairAt E.mem0 (E.base 1 + BitVec.ofNat 64 0) (W.getD a default) := by
    rw [Env.base_eq r1, g36, BitVec.add_zero]; exact hWa
  have e2 : PairAt E.mem0 (E.base 2 + BitVec.ofNat 64 0) (W.getD (hl cur + b) default) := by
    rw [Env.base_eq r2, g35, BitVec.add_zero]; exact hWb
  have e3 : PairAt E.mem0 (E.base 3 + BitVec.ofNat 64 0) (W.getD (p - 1) default) := by
    rw [Env.base_eq r3, p39, BitVec.add_zero]; exact hWp
  have e4 : PairAt E.mem0 (E.base 4 + BitVec.ofNat 64 0) (W.getD (hl cur + q - 1) default) := by
    rw [Env.base_eq r4, p38, BitVec.add_zero]; exact hWq
  obtain ⟨l10, l18⟩ := pair_load r1 (o := 0) (by rw [g36, BitVec.add_zero]; exact hWa)
  obtain ⟨l20, l28⟩ := pair_load r2 (o := 0) (by rw [g35, BitVec.add_zero]; exact hWb)
  obtain ⟨l30, l38⟩ := pair_load r3 (o := 0) (by rw [p39, BitVec.add_zero]; exact hWp)
  obtain ⟨l40, l48⟩ := pair_load r4 (o := 0) (by rw [p38, BitVec.add_zero]; exact hWq)
  have wa := pair_lt hWa
  have wb := pair_lt hWb
  have wp := pair_lt hWp
  have wq := pair_lt hWq
  set TF := tle keyR W a (hl cur + b) with hTF
  set TB := tle keyR W (p - 1) (hl cur + q - 1) with hTB
  -- the compares
  have eF : (ltL 2 1).eval E = !TF := by
    rw [cmpL (a := .load 2 0 8) (b := .load 1 0 8) wb.1 wa.1 l20 l10, hTF, tle, leB, ← decide_not]
    exact decide_eq_decide.mpr Nat.not_le.symm
  have eB : (ltL 4 3).eval E = !TB := by
    rw [cmpL (a := .load 4 0 8) (b := .load 3 0 8) wq.1 wp.1 l40 l30, hTB, tle, leB, ← decide_not]
    exact decide_eq_decide.mpr Nat.not_le.symm
  have e0 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 41) (.lit 1)) (.lit 0)).eval E = decide (kk + 1 = hl cur) := by
    have s41 : (Sym.bin .sub .W64 (.var 41) (.lit 1)).eval E = BitVec.ofNat 64 (hl cur - (kk + 1)) := by
      show BinOp.apply .sub .W64 (g 41) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [g41, ofNat_sub_le (by omega) (by omega), show hl cur - kk - 1 = hl cur - (kk + 1) by omega]
    rw [ev_eqN s41 (show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl) (by omega) (by decide)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hgh := fun σ' (hg : gsOk σ' gOdM = true) => step_ghosts (E := E) hg eF eB (show E.vars 35 = _ from g35)
    (show E.vars 36 = _ from g36) (show E.vars 37 = _ from g37) (show E.vars 38 + _ = _ from g38)
    (show E.vars 39 + _ = _ from g39) (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wMg
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have k0 : decide (kk + 1 = hl cur) = true := e0.symm.trans hc.1
    have tB : (!TB) = true := eB.symm.trans hc.2.1
    have tF : (!TF) = true := eF.symm.trans hc.2.2.1
    simp only [decide_eq_true_eq] at k0
    simp only [Bool.not_eq_true'] at tB
    simp only [Bool.not_eq_true'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgOd0) wMgW.1 cMg.1 cMg.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e2) (by rw [tB]; exact e3) hE' hHv' hgh (.inr ⟨hpc, k0, okMgOd0, gMg.2.2.2.2.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = false := e0.symm.trans hc.1
    have tB : (!TB) = true := eB.symm.trans hc.2.1
    have tF : (!TF) = true := eF.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at k0
    simp only [Bool.not_eq_true'] at tB
    simp only [Bool.not_eq_true'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgMg0) wMgW.1 cMg.1 cMg.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e2) (by rw [tB]; exact e3) hE' hHv' hgh (.inl ⟨hpc, by omega, okMgMg0, gMg.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = true := e0.symm.trans hc.1
    have tB : (!TB) = false := eB.symm.trans hc.2.1
    have tF : (!TF) = true := eF.symm.trans hc.2.2.1
    simp only [decide_eq_true_eq] at k0
    simp only [Bool.not_eq_false'] at tB
    simp only [Bool.not_eq_true'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgOd1) wMgW.2.1 cMg.2.2.1 cMg.2.2.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e2) (by rw [tB]; exact e4) hE' hHv' hgh (.inr ⟨hpc, k0, okMgOd1, gMg.2.2.2.2.2.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = false := e0.symm.trans hc.1
    have tB : (!TB) = false := eB.symm.trans hc.2.1
    have tF : (!TF) = true := eF.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at k0
    simp only [Bool.not_eq_false'] at tB
    simp only [Bool.not_eq_true'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgMg1) wMgW.2.1 cMg.2.2.1 cMg.2.2.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e2) (by rw [tB]; exact e4) hE' hHv' hgh (.inl ⟨hpc, by omega, okMgMg1, gMg.2.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = true := e0.symm.trans hc.1
    have tB : (!TB) = true := eB.symm.trans hc.2.1
    have tF : (!TF) = false := eF.symm.trans hc.2.2.1
    simp only [decide_eq_true_eq] at k0
    simp only [Bool.not_eq_true'] at tB
    simp only [Bool.not_eq_false'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgOd2) wMgW.2.2.1 cMg.2.2.2.2.1 cMg.2.2.2.2.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e1) (by rw [tB]; exact e3) hE' hHv' hgh (.inr ⟨hpc, k0, okMgOd2, gMg.2.2.2.2.2.2.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = false := e0.symm.trans hc.1
    have tB : (!TB) = true := eB.symm.trans hc.2.1
    have tF : (!TF) = false := eF.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at k0
    simp only [Bool.not_eq_true'] at tB
    simp only [Bool.not_eq_false'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgMg2) wMgW.2.2.1 cMg.2.2.2.2.1 cMg.2.2.2.2.2.1 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e1) (by rw [tB]; exact e3) hE' hHv' hgh (.inl ⟨hpc, by omega, okMgMg2, gMg.2.2.1⟩)
  · have k0 : decide (kk + 1 = hl cur) = true := e0.symm.trans hc.1
    have tB : (!TB) = false := eB.symm.trans hc.2.1
    have tF : (!TF) = false := eF.symm.trans hc.2.2.1
    simp only [decide_eq_true_eq] at k0
    simp only [Bool.not_eq_false'] at tB
    simp only [Bool.not_eq_false'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgOd3) wMgW.2.2.2 cMg.2.2.2.2.2.2.1 cMg.2.2.2.2.2.2.2 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e1) (by rw [tB]; exact e4) hE' hHv' hgh (.inr ⟨hpc, k0, okMgOd3, gMg.2.2.2.2.2.2.2⟩)
  · have k0 : decide (kk + 1 = hl cur) = false := e0.symm.trans hc.1
    have tB : (!TB) = false := eB.symm.trans hc.2.1
    have tF : (!TF) = false := eF.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at k0
    simp only [Bool.not_eq_false'] at tB
    simp only [Bool.not_eq_false'] at tF
    exact mg_leaf hpre hS hA hpA hm (ww_of_edgeOk2 okMgMg3) wMgW.2.2.2 cMg.2.2.2.2.2.2.1 cMg.2.2.2.2.2.2.2 hb hsp hV hVl hW hWl hG h2 hkh g37 g40
      g41 (by rw [tF]; exact e1) (by rw [tB]; exact e4) hE' hHv' hgh (.inl ⟨hpc, by omega, okMgMg3, gMg.2.2.2.1⟩)
end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
