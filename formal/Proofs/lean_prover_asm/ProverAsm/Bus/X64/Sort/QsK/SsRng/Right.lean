module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Left

/-!
# `quicksort<Range<usize>>`'s small sort: the right half's insertion

`rp_step`, `ra_step`, `rb_step`, `rz_step`: the left half's (`SsRng.Left`) for the right half, from offset `h`, the
sorted left half kept (`RightX`). The right half's cuts carry the spill (ghost 42, `24` bytes from `24` below the
scratch), which their leaves into the merge write. After the half's last element, the merge (`mg`).

The cuts' regions are parts of `cur` or the scratch's area by their bytes (`Ss.to_topL`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss ProverAsm.Bus.X64.Sort.QsK.SsF
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB regions_of ins_step ins_done ins_get srcL_get srcR_get
  holeAt_take_length holeAt_take_set holeAt_take_get)
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05

set_option Elab.async false

@[expose] public section

/-! ## The scratch's area by its bytes -/

/-- The scratch, `24` bytes into the scratch's area. -/
theorem sp848 (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 848 + BitVec.ofNat 64 24 = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The spill, the scratch's area's first `24` bytes. -/
theorem spill_addr (m0 : MachineData) : (Loc.stk 0).addr m0 D = sp m0 - BitVec.ofNat 64 24 := by
  show rspOf m0 - BitVec.ofNat 64 848 + BitVec.ofNat 64 0 = _
  rw [← sp848, BitVec.add_zero, BitVec.sub_eq_add_neg (_ + _), BitVec.add_assoc,
    show BitVec.ofNat 64 24 + -BitVec.ofNat 64 24 = 0#64 by decide, BitVec.add_zero]

/-- A run's back, `16` below the scratch's element `p`. -/
theorem stk_back (m0 : MachineData) (p : Nat) :
    (Loc.stk (8 + 16 * p)).addr m0 D + BitVec.ofNat 64 16 = el (sp m0) p := by
  show rspOf m0 - BitVec.ofNat 64 848 + BitVec.ofNat 64 (8 + 16 * p) + BitVec.ofNat 64 16 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 16 * p + 16 = 24 + 16 * p by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc, sp848]

/-- `x - 32 + 16 = x - 16`. -/
theorem add_m32 (x : BitVec 64) : x + BitVec.ofNat 64 m32 + BitVec.ofNat 64 16 = x + BitVec.ofNat 64 m16 := by
  rw [BitVec.add_assoc]
  congr 1

theorem eq_of_add16 {x y : BitVec 64} (h : x + BitVec.ofNat 64 16 = y + BitVec.ofNat 64 16) : x = y := by
  simpa using congrArg (· - BitVec.ofNat 64 16) h

/-- The spill's last word. -/
theorem spill_n (m0 : MachineData) :
    sp m0 - BitVec.ofNat 64 24 + BitVec.ofNat 64 16 = sp m0 - BitVec.ofNat 64 8 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- `n` spilled: the spill's last word, ghost 21's. -/
theorem put_spill [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {m0 : MachineData}
    {r : Nat} (hr : E.regions[r]? = some (sp m0 - BitVec.ofNat 64 24, 24))
    (hc : cpB Sy r 16 8 (fun _ => .var 21) = true) {n : Nat} (hn : n < 2 ^ 64) (h21 : E.vars 21 = BitVec.ofNat 64 n) :
    UsizeAt d.dmem (sp m0 - BitVec.ofNat 64 8) n := by
  have h := Coarsen.usize_leaf hm hr (off := 16) (v := .var 21) (by decide) fun t ht => by
    have := List.all_eq_true.mp hc t (List.mem_range.mpr ht)
    simpa [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht] using this
  rwa [ev_var, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, spill_n] at h

/-! ## Into the right half's cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **Into the right half's head.** -/
theorem into_ra (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σOf ra Sy) A ra 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (e42 : gOf (σOf ra Sy) (A.envAt k g st.data) 42 = sp m0 - BitVec.ofNat 64 24)
    (hP : PRa LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf ra Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 9) (fact rt S σ xs m0 9) (gOf (σOf ra Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf ra Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, ⟨i, Lh, hi1, hil, -, -, g22, -, g23, g24⟩, -, g33, g34⟩ := hP'
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < cur.length - hl cur := by simpa [srcR] using hil
  have hD : D = 848 := rfl
  set E' := (node 9).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r1 : E'.regions[1]? = some (g' 23, 16) := by rw [reg_at]; rfl
  have r2 : E'.regions[2]? = some (g' 24, 32) := by rw [reg_at]; rfl
  have r3 : E'.regions[3]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  have s22 : (sh4 (.var 22)).eval E' = BitVec.ofNat 64 (16 * i) := by
    rw [sh4]; exact ev_shl4 (show (Sym.var 22).eval E' = _ from g22) (by omega)
  refine At.of (to_topL (D := D) (P' := fun g d => PRa LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g)
    (locs := [(vL pre (hl cur + i), 16), (spL (16 * (hl cur + i - 1)), 32), (.stk 0, 24)])
    hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by simp [node, ra] at h2 ⊢; omega) ?_ ⟨?_, ?_⟩ ?_
    (fun q hq => by simp [node, ra, top, shrinkC, frOnly] at hq) ⟨hP, e42⟩)
  · show [(g' 23, 16), (g' 24, 32), (g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, spill_addr, g23, g24, e42]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj]
  · intro q hq
    simp only [node, ra, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · show (Sym.bin .add .W64 (.var 33) (sh4 (.var 22))).eval E' = E'.base 1 + BitVec.ofInt 64 0
      rw [ofInt0, Env.base_eq r1, ev_add, s22, g23]
      show g' 33 + _ = _
      rw [g33]; exact el_el _ _ _
    · show (Sym.bin .add .W64 (.var 34) (sh4 (.var 22))).eval E' = E'.base 2 + BitVec.ofInt 64 16
      rw [Env.base_eq r2, ev_add, s22, g24, ofInt16, el_succ, Nat.sub_add_cancel (by omega)]
      show g' 34 + _ = _
      rw [g34]; exact el_el _ _ _
    · exact al_spill m0 r0 r3 q hq

/-- **Into the right half's inner loop.** -/
theorem into_rb (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rb.i))
    (hok : edgeOk2 (σOf rb Sy) A rb 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (e42 : gOf (σOf rb Sy) (A.envAt k g st.data) 42 = sp m0 - BitVec.ofNat 64 24)
    (hP : PRb LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf rb Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 10) (fact rt S σ xs m0 10) (gOf (σOf rb Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf rb Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, ⟨p, hp1, ⟨i, Lh, hi1, hil, -, hpi, -⟩, g25, g24⟩, -, -, g34⟩ := hP'
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < cur.length - hl cur := by simpa [srcR] using hil
  have hD : D = 848 := rfl
  have e24 : g' 24 = el (sp m0) (hl cur + p - 2) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    apply eq_of_add16
    rw [g24, el_succ, show hl cur + p - 2 + 1 = hl cur + p - 1 by omega]
  set E' := (node 10).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r1 : E'.regions[1]? = some (g' 24, 48) := by rw [reg_at]; rfl
  have r2 : E'.regions[2]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  have v25 : (Sym.var 25).eval E' = BitVec.ofNat 64 (16 * p) := g25
  have v34 : (Sym.var 34).eval E' = el (sp m0) (hl cur) := g34
  have h24 : g' 24 = el (sp m0) (hl cur + p - 2) := by rw [e24, BitVec.add_zero]
  refine At.of (to_topL (D := D) (P' := fun g d => PRb LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g)
    (locs := [(spL (16 * (hl cur + p - 2)), 48), (.stk 0, 24)])
    hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by simp [node, rb] at h2 ⊢; omega) ?_ ⟨?_, ?_⟩ ?_
    (fun q hq => by simp [node, rb, top, shrinkC, frOnly] at hq) ⟨hP, e42⟩)
  · show [(g' 24, 48), (g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, spL_addr, spill_addr, h24, e42]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [Loc.Disj]
  · intro q hq
    simp only [node, rb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · show (Sym.bin .add .W64 (.var 34) (.var 25)).eval E' = E'.base 1 + BitVec.ofInt 64 32
      rw [Env.base_eq r1, ev_add, v34, v25, h24, show BitVec.ofInt 64 32 = BitVec.ofNat 64 (16 * 2) from rfl]
      refine (el_el _ _ _).trans ((congrArg (el (sp m0)) (show hl cur + p = hl cur + p - 2 + 2 by omega)).trans
        (el_el _ _ _).symm)
    · show (Sym.bin .add .W64 (.var 34) (.bin .add .W64 (.var 25) (.lit (2 ^ 64 - 16)))).eval E' =
        E'.base 1 + BitVec.ofInt 64 16
      rw [Env.base_eq r1, ev_add, ev_add, ev_lit, v34, v25, h24, BitVec.add_comm (BitVec.ofNat 64 (16 * p)),
        show BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 m16 from rfl, m16_sh hp1, ofInt16, el_succ]
      refine (el_el _ _ _).trans (congrArg (el (sp m0)) (by omega))
    · exact al_spill m0 r0 r2 q hq

/-- **Into the right half's hole at `0`.** -/
theorem into_rz (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rz.i))
    (hok : edgeOk2 (σOf rz Sy) A rz 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (e42 : gOf (σOf rz Sy) (A.envAt k g st.data) 42 = sp m0 - BitVec.ofNat 64 24)
    (hP : PRz LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf rz Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 11) (fact rt S σ xs m0 11) (gOf (σOf rz Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf rz Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, -, g24, -, -, g34⟩ := hP'
  have hh : hl cur = cur.length / 2 := rfl
  have hD : D = 848 := rfl
  set E' := (node 11).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r1 : E'.regions[1]? = some (g' 24, 16) := by rw [reg_at]; rfl
  have r2 : E'.regions[2]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  refine At.of (to_topL (D := D) (P' := fun g d => PRz LeR keyR rt S σ xs m0 σc pre cur g d ∧ SpAt m0 g)
    (locs := [(spL (16 * hl cur), 16), (.stk 0, 24)])
    hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by simp [node, rz] at h2 ⊢; omega) ?_ ⟨?_, ?_⟩ ?_
    (fun q hq => by simp [node, rz, top, shrinkC, frOnly] at hq) ⟨hP, e42⟩)
  · show [(g' 24, 16), (g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, spL_addr, spill_addr, g24, e42]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simp [Loc.Disj]
  · intro q hq
    simp only [node, rz, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | hq
    · show (Sym.var 34).eval E' = E'.base 1 + BitVec.ofInt 64 0
      rw [ofInt0, Env.base_eq r1, g24]
      exact g34
    · exact al_spill m0 r0 r2 q hq

/-- **Into the merge's loop**: its regions the fronts and the backs (read only), the output's ends, the spill. -/
theorem into_mg (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σOf mg Sy) A mg 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (e42 : gOf (σOf mg Sy) (A.envAt k g st.data) 42 = sp m0 - BitVec.ofNat 64 24)
    (hP : PMg LeR keyR rt S σ xs m0 σc pre cur (gOf (σOf mg Sy) (A.envAt k g st.data)) st'.data)
    (hsp : Spill m0 cur st'.data) :
    AtQ 16 F' k S σ xs m0 (node 12) (fact rt S σ xs m0 12) (gOf (σOf mg Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf mg Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := (e17_of hok).trans (base_fr hA)
  have hP' := hP
  obtain ⟨hb, ⟨-, -, h33⟩, h2, W, kk, a, b, p, q, V, -, hk, ⟨ha, hp, hb2, hq, -⟩, g36, g35, g39, g38, g37, g40, -⟩ :=
    hP'
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hD : D = 848 := rfl
  have e39 : g' 39 = (Loc.stk (8 + 16 * p)).addr m0 D := eq_of_add16 (g39.trans (stk_back m0 p).symm)
  have e38 : g' 38 = (Loc.stk (8 + 16 * (hl cur + q))).addr m0 D :=
    eq_of_add16 (g38.trans (stk_back m0 _).symm)
  set E' := (node 12).envAt k g' st'.data
  have r0 : E'.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [reg_at]; show some (g' 17, 56) = _; rw [e17]
  have r7 : E'.regions[7]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g' 42, 24) = _; rw [e42]
  refine At.of (to_topL (D := D) (P' := fun g d => PMg LeR keyR rt S σ xs m0 σc pre cur g d ∧ Spill m0 cur d ∧ SpAt m0 g)
    (locs := [(spL (16 * a), 16), (spL (16 * (hl cur + b)), 16), (.stk (8 + 16 * p), 16),
      (.stk (8 + 16 * (hl cur + q)), 16), (vL pre kk, 16), (vL pre (cur.length - 1 - kk), 16), (.stk 0, 24)])
    hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by simp [node, mg] at h2 ⊢; omega) ?_ ⟨?_, ?_⟩ ?_
    (fun q hq => by simp [node, mg, top, shrinkC, frOnly] at hq) ⟨hP, hsp, e42⟩)
  · show [(g' 36, 16), (g' 35, 16), (g' 39, 16), (g' 38, 16), (g' 37, 16), (g' 40, 16), (g' 42, 24)] = _
    simp only [List.map_cons, List.map_nil, vL_addr, spL_addr, spill_addr, g36, g35, e39, e38, g37, g40, e42]
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Loc.Ok] <;> omega
  · intro i j hi hj hij hro
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp [Loc.Disj, node, mg] at hro ⊢
    omega
  · intro q hq
    simp only [node, mg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl) | hq
    all_goals first
      | exact al_spill m0 r0 r7 q hq
      | exact (Env.base_eq (by rw [reg_at]; rfl)).symm.trans (ofInt0 _).symm

end


/-! ## Into the merge -/

/-- The scratch's element `j - 1`, `16` below its `j`. -/
theorem el_pred (a : BitVec 64) {j : Nat} (hj : 1 ≤ j) : el a j + BitVec.ofNat 64 m16 = el a (j - 1) := by
  show a + BitVec.ofNat 64 (16 * j) + _ = a + BitVec.ofNat 64 (16 * (j - 1))
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * j)), m16_sh hj]

/-- The scratch's element `j`, `32` past the frame's top's RSP plus `16 j`. -/
theorem rs32 (m0 : MachineData) (j : Nat) :
    BitVec.ofNat 64 32 + (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-808) + BitVec.ofNat 64 (16 * j)) =
      el (sp m0) j := by
  rw [BitVec.add_comm, BitVec.add_assoc _ (BitVec.ofNat 64 (16 * j)), ← BitVec.ofNat_add,
    show 16 * j + 32 = 16 * (j + 2) by omega]
  exact rs_el m0 j

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **The right half sorted: into the merge**, the leaf having spilled `n`; the merge's start (`Ss.pmg_start`). -/
theorem to_mg (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σOf mg Sy) A mg 1 Sy (limOf A) = true) {x : Sym} (hg : gsOk (σOf mg Sy) (gMgX x) = true)
    {σc : RtState} {cur : List T} (hx : x.eval (A.envAt k g st.data) = el (sp m0) (hl cur)) {r : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (sp m0 - BitVec.ofNat 64 24, 24))
    (hcp : cpB Sy r 16 8 (fun _ => .var 21) = true) (hb' : Base LeR rt S σ xs m0 σc pre cur st'.data)
    (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length) (g31 : g 31 = BitVec.ofNat 64 (hl cur))
    (h33 : cur.length < 33) (h2 : 2 ≤ cur.length) (hv' : EAt st'.data (vC m0 pre) cur) {SL RS : List T}
    (hp1 : SL.Perm (srcL cur)) (hs1 : SL.Pairwise fun x y => keyR x ≤ keyR y) (hv1 : EAt st'.data (sp m0) SL)
    (hp2 : RS.Perm (srcR cur)) (hs2 : RS.Pairwise fun x y => keyR x ≤ keyR y)
    (hv2 : EAt st'.data (el (sp m0) (hl cur)) RS) {n0 : Nat} (hn : 1 < rank n0) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n0 g st.data) st' := by
  set E := A.envAt k g st.data with hE
  have hh : hl cur = cur.length / 2 := rfl
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at, hA0]; rfl
  have gk : ∀ j y, (j, y) ∈ gMgX x → gOf (σOf mg Sy) E j = y.eval E := fun j y h => gOf_of hg h E
  have e21 : (Sym.var 21).eval E = BitVec.ofNat 64 cur.length := g21
  have s21 : (sh4 (.var 21)).eval E = BitVec.ofNat 64 (16 * cur.length) := by
    rw [sh4]; exact ev_shl4 e21 (by omega)
  have hsp := put_spill hm hr hcp (by omega) g21
  have f38 : gOf (σOf mg Sy) E 38 + BitVec.ofNat 64 16 = el (sp m0) cur.length := by
    rw [gk 38 (addL (spAdd (sh4 (.var 21))) 16) (by simp), ev_add, ev_lit, ev_spAdd r0, s21, base_fr hA]
    exact ((congrArg (· + BitVec.ofNat 64 16) (el_succ _ cur.length)).trans (el_succ _ _)).trans (rs_el m0 _)
  have f40 : gOf (σOf mg Sy) E 40 = el (vC m0 pre) (cur.length - 1) := by
    rw [gk 40 (addC m16 (.bin .add .W64 (.var 20) (sh4 (.var 21)))) (by simp), ev_add, ev_lit, ev_add, s21, ev_var]
    show _ + (g 20 + _) = _
    rw [g20, BitVec.add_comm (BitVec.ofNat 64 m16), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * _)),
      m16_sh (by omega)]
  refine .done _ (Next.to 12 (into_mg hpre hS hA hA0 hAd hAp hm hpc hok ?_ (pmg_start keyR hb'
    ⟨(gk 20 (.var 20) (by simp)).trans g20, (gk 21 (.var 21) (by simp)).trans g21, h33⟩ h2 hv' hp1 hs1 hv1 hp2 hs2 hv2 ?_
    ((gk 35 x (by simp)).trans hx) ?_ f38 ((gk 37 (.var 20) (by simp)).trans g20) f40 ((gk 41 (.var 31) (by simp)).trans g31)) hsp)
    (μ_rank (show rank 12 < rank n0 from hn) _ _ _ _))
  · rw [gk 42 (.ptr 0 (-800)) (by simp), ev_ptr r0, base_fr hA, spill_eq]
  · rw [gk 36 (.ptr 0 (-776)) (by simp), ev_ptr r0, base_fr hA, sp_eq]
  · rw [gk 39 (addL x m16) (by simp), ev_add, ev_lit, m16_add, hx]

/-! ## The right half's start -/

/-- **From the right half's insertion's start**, the halves presorted to `p0`: past the half's last, the merge; else
the head of step `p0`. -/
theorem rp_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 rp (fact rt S σ xs m0 8) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 8 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨hb, ⟨g20, g21, h33⟩, h2, hv, ⟨p0, R, h1p, hph, hI, hvR, g30, g31, g32⟩, SL, hpL, hsL, hvL⟩,
    e42⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have hRl : R.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hpL.length_eq]; simp only [srcL, List.length_take]; omega
  set E := rp.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g 42, 24) = _; rw [e42]
  have h17 := base48 hpre hS hA
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hRpl := R.length_take_le' p0
  have hsp24 : (sp m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 848 := by
    rw [LayoutTables.rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  -- the runs a leaf writing the frame's top and the spill keeps
  have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 848 ∨
      (rspOf m0).toNat - 824 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
      (rspOf m0).toNat + 8 ≤ a.toNat) → ∀ q ∈ [frW, (1, 0, 24)], ∀ b n, E.regions[q.1]? = some (b, n) →
        b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
    intro a M ha1 ha2 q hq b n hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
  have keeps : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [frW, (1, 0, 24)] = true →
      EAt st'.data (vC m0 pre) cur ∧ EAt st'.data (sp m0) SL ∧ EAt st'.data (el (sp m0) (hl cur)) (R.take p0) := by
    intro Sy st' hm hw
    have hso := hm.sameOutside_within hA.wf hw
    exact ⟨keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)),
      keep_run hso hvL (by rw [sp_toNat (by omega)]; omega) (hd _ _ (.inr (by rw [sp_toNat (by omega)]))
        (.inl (by rw [sp_toNat (by omega)]; omega))),
      keep_run hso hvR (by omega) (hd _ _ (.inr (by omega)) (.inl (by omega)))⟩
  have c1 : ((SBool.cmp .ult .W64 (.var 30) (.var 32)).not).eval E = decide (cur.length - hl cur ≤ p0) := by
    rw [ev_not, ev_ltN (show (Sym.var 30).eval E = _ from g30) (show (Sym.var 32).eval E = _ from g32) (by omega)
      (by omega)]
    by_cases h : p0 < cur.length - hl cur
    · simp [h]; omega
    · simp [h]; omega
  have s31 : (sh4 (.var 31)).eval E = BitVec.ofNat 64 (16 * hl cur) := by
    rw [sh4]; exact ev_shl4 (show (Sym.var 31).eval E = _ from g31) (by omega)
  have x34 : (addC 32 (spAdd (sh4 (.var 31)))).eval E = el (sp m0) (hl cur) := by
    rw [ev_add, ev_lit, ev_spAdd r0, s31, base_fr hA]; exact rs32 m0 _
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wRp ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the right half presorted whole: the merge
    have v1 : decide (cur.length - hl cur ≤ p0) = true := c1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okRpMg) hb
    obtain ⟨hv', hvL', hvR'⟩ := keeps hm wRpw.1
    have hp0 : p0 = (srcR cur).length := by omega
    rw [hp0] at hI hvR'
    obtain ⟨hperm, hsort⟩ := ins_done hI
    rw [List.take_of_length_le (by omega)] at hvR'
    exact to_mg hpre hS hA rfl rfl hpA hm hpc okRpMg gRpMg x34 r1 cSpill.1 hb' g20 g21 g31 h33 h2 hv' hpL hsL hvL'
      hperm hsort hvR' (by decide)
  · -- the head of step `p0`
    have v1 : decide (cur.length - hl cur ≤ p0) = false := c1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v1
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm (ww_of_edgeOk2 okRpRa) hb
    have hso := hm.sameOutside_within hA.wf wRpw.2
    have hd' : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) → ∀ q ∈ [frW], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha q hq b n hb
      rw [List.mem_singleton] at hq
      subst hq
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    have hv' := keep_run hso hv (by omega) (hd' _ _ (by omega))
    have hvL' := keep_run hso hvL (by rw [sp_toNat (by omega)]; omega)
      (hd' _ _ (.inl (by rw [sp_toNat (by omega)]; omega)))
    have hvR' := keep_run hso hvR (by omega) (hd' _ _ (.inl (by omega)))
    have hl3 := gRpRa
    have gk : ∀ j y, (j, y) ∈ idG [20, 21, 31, 32] ++ [(22, .var 30), (33, .bin .add .W64 (.var 20) (sh4 (.var 31))),
        (34, addC 32 (spAdd (sh4 (.var 31)))), (29, .bin .shl .W32 (.un .trunc .W32 (.var 30)) (.lit 4)),
        (23, .bin .add .W64 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (sh4 (.var 30))),
        (24, addL (.bin .add .W64 (addC 32 (spAdd (sh4 (.var 31)))) (sh4 (.var 30))) m16), (42, .ptr 0 (-800))] →
        gOf (σOf ra wRp.S1) E j = y.eval E := fun j y h => gOf_of hl3 h E
    have v30 : (Sym.var 30).eval E = BitVec.ofNat 64 p0 := g30
    have s30 : (sh4 (.var 30)).eval E = BitVec.ofNat 64 (16 * p0) := by rw [sh4]; exact ev_shl4 v30 (by omega)
    have x33 : (Sym.bin .add .W64 (.var 20) (sh4 (.var 31))).eval E = el (vC m0 pre) (hl cur) := by
      rw [ev_add, s31, ev_var]; show g 20 + _ = _; rw [g20]
    have hA' := into_ra hpre hS hA rfl rfl hpA hm hpc okRpRa (σc := σc) (cur := cur)
      (by rw [gk 42 (.ptr 0 (-800)) (by decide), ev_ptr r0, base_fr hA, spill_eq])
      ⟨⟨hb', ⟨(gk 20 (.var 20) (by decide)).trans g20, (gk 21 (.var 21) (by decide)).trans g21, h33⟩, h2,
        (gk 31 (.var 31) (by decide)).trans g31, (gk 32 (.var 32) (by decide)).trans g32, hv'⟩,
        ⟨p0, R, h1p, by rw [hsrc]; omega, hI, hvR', (gk 22 (.var 30) (by decide)).trans g30,
          (gk 29 (.bin .shl .W32 (.un .trunc .W32 (.var 30)) (.lit 4)) (by decide)).trans (ev_sh4w v30 (by omega)),
          by rw [gk 23 (.bin .add .W64 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (sh4 (.var 30))) (by decide), ev_add, x33, s30]; exact el_el _ _ _,
          by rw [gk 24 (addL (.bin .add .W64 (addC 32 (spAdd (sh4 (.var 31)))) (sh4 (.var 30))) m16) (by decide), ev_add, ev_lit, ev_add, x34, s30]
             exact (congrArg (· + _) (el_el _ _ _)).trans (el_pred _ (by omega))⟩,
        ⟨SL, hpL, hsL, hvL'⟩, (gk 33 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (by decide)).trans x33, (gk 34 (addC 32 (spAdd (sh4 (.var 31)))) (by decide)).trans x34⟩
    exact .done _ (Next.to 9 hA' (μ_rank (by decide) _ _ _ _))

end


/-! ## The right half's step done -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **The right half's step `i` done**, its first `i + 1` sorted in the scratch from `h`: the next element or, after
the half's last, the merge. -/
theorem right_next (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts D xs m0 pre A g)
    {n : Nat} (hn : rank n = 3) (hm : Match (A.envAt k g st.data) Sy st'.data) {σc : RtState} {cur : List T}
    {i : Nat} {L' SL : List T} {r : Nat}
    (hin : (64 - i) * 2048 ≤ inner n g) (h33 : cur.length < 33) (h2 : 2 ≤ cur.length)
    (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length)
    (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (16 * i)) (g31 : g 31 = BitVec.ofNat 64 (hl cur))
    (g32 : g 32 = BitVec.ofNat 64 (cur.length - hl cur)) (g33 : g 33 = el (vC m0 pre) (hl cur))
    (g34 : g 34 = el (sp m0) (hl cur))
    (hr : (A.envAt k g st.data).regions[r]? = some (sp m0 - BitVec.ofNat 64 24, 24))
    (hb' : Base LeR rt S σ xs m0 σc pre cur st'.data) (hv' : EAt st'.data (vC m0 pre) cur)
    (hpL : SL.Perm (srcL cur)) (hsL : SL.Pairwise fun x y => keyR x ≤ keyR y) (hvL : EAt st'.data (sp m0) SL)
    (hI' : Ins keyR (srcR cur) L' (i + 1)) (hsc' : EAt st'.data (el (sp m0) (hl cur)) (L'.take (i + 1)))
    (hx : (st'.pc = Host.addrOf (k + mg.i) ∧ i + 1 = cur.length - hl cur ∧
        edgeOk2 (σOf mg Sy) A mg 1 Sy (limOf A) = true ∧ gsOk (σOf mg Sy) (gMgX (.var 34)) = true ∧
        cpB Sy r 16 8 (fun _ => .var 21) = true) ∨
      (st'.pc = Host.addrOf (k + ra.i) ∧ i + 1 < cur.length - hl cur ∧
        edgeOk2 (σOf ra Sy) A ra 1 Sy (limOf A) = true ∧ gsOk (σOf ra Sy) gRaN = true)) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n g st.data) st' := by
  set E := A.envAt k g st.data
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at, hA0]; rfl
  rcases hx with ⟨hpc, v1, hok, hg, hcp⟩ | ⟨hpc, v1, hok, hg⟩
  · rw [v1, ← hsrc] at hI'
    obtain ⟨hperm, hsort⟩ := ins_done hI'
    rw [List.take_of_length_le (by rw [hI'.1]; omega)] at hsc'
    exact to_mg hpre hS hA hA0 hAd hAp hm hpc hok hg g34 hr hcp hb' g20 g21 g31 h33 h2 hv' hpL hsL hvL hperm hsort
      hsc' (by rw [hn]; decide)
  · have gk : ∀ j y, (j, y) ∈ gRaN → gOf (σOf ra Sy) E j = y.eval E := fun j y h => gOf_of hg h E
    have f22 : gOf (σOf ra Sy) E 22 = BitVec.ofNat 64 (i + 1) :=
      (gk 22 (addL (.var 22) 1) (by decide)).trans (ev_add1 (a := .var 22) g22)
    have f29 : gOf (σOf ra Sy) E 29 = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [show 16 * (i + 1) = 16 * i + 16 by omega, gk 29 (addC 16 (.var 29)) (by decide)]
      exact ev_add16 (a := .var 29) g29
    have s22 : (sh4 (addL (.var 22) 1)).eval E = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [sh4]; exact ev_shl4 (ev_add1 (a := .var 22) g22) (by omega)
    have f23 : gOf (σOf ra Sy) E 23 = el (vC m0 pre) (hl cur + (i + 1)) := by
      rw [gk 23 (.bin .add .W64 (.var 33) (sh4 (addL (.var 22) 1))) (by decide), ev_add, s22, ev_var]
      show g 33 + _ = _
      rw [g33]; exact el_el _ _ _
    have f24 : gOf (σOf ra Sy) E 24 = el (sp m0) (hl cur + (i + 1) - 1) := by
      rw [gk 24 (addL (.bin .add .W64 (.var 34) (sh4 (addL (.var 22) 1))) m16) (by decide), ev_add, ev_lit, ev_add,
        s22, ev_var]
      show g 34 + _ + _ = _
      rw [g34, show hl cur + (i + 1) - 1 = hl cur + i by omega]
      exact (el_pred (el (sp m0) (hl cur)) (j := i + 1) (by omega)).trans ((el_el _ _ _).trans
        (congrArg (el (sp m0)) (by omega)))
    have hA' := into_ra hpre hS hA hA0 hAd hAp hm hpc hok (σc := σc) (cur := cur)
      (by rw [gk 42 (.ptr 0 (-800)) (by decide), ev_ptr r0, base_fr hA, spill_eq])
      ⟨⟨hb', ⟨(gk 20 (.var 20) (by decide)).trans g20, (gk 21 (.var 21) (by decide)).trans g21, h33⟩, h2,
        (gk 31 (.var 31) (by decide)).trans g31, (gk 32 (.var 32) (by decide)).trans g32, hv'⟩,
        ⟨i + 1, L', by omega, by rw [hsrc]; omega, hI', hsc', f22, f29, f23, f24⟩,
        ⟨SL, hpL, hsL, hvL⟩, (gk 33 (.var 33) (by decide)).trans g33, (gk 34 (.var 34) (by decide)).trans g34⟩
    have h22' : (gOf (σOf ra Sy) E 22).toNat = i + 1 := by
      rw [f22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 9 hA' (μ_inner (n := n) (n' := 9) (by rw [hn]; rfl) (by
      show (64 - min 64 (gOf (σOf ra Sy) E 22).toNat) * 2048 + 1000 < inner n g
      rw [h22']; omega) _ _))

end

/-! ## The right half's head -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From the right half's head of step `i`**: `tmp = v[h + i]` to the scratch's `[h + i]`; not below
`[h + i - 1]`, the next element or the merge; else the inner loop, the hole at `i`. -/
theorem ra_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 ra (fact rt S σ xs m0 9) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 9 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32, hv⟩, ⟨i, Lh, hi1, hil, hI, hsc, g22, g29, g23, g24⟩,
    ⟨SL, hpL, hsL, hvL⟩, g33, g34⟩, e42⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  rw [hsrc] at hil
  have hLl : Lh.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hpL.length_eq]; simp only [srcL, List.length_take]; omega
  set E := ra.envAt k g st.data with hE
  have h17 := base48 hpre hS hA
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 23, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 24, 32) := by rw [reg_at]; rfl
  have r3 : E.regions[3]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g 42, 24) = _; rw [e42]
  -- the elements: `tmp = v[h + i]`, the scratch's `[h + i - 1]`
  have htmp : Lh.getD i default = cur.getD (hl cur + i) default := by
    rw [ins_get hI (by rw [hsrc]; omega), srcR_get]
  have hx : PairAt st.data.dmem (el (vC m0 pre) (hl cur + i)) (Lh.getD i default) := by
    rw [htmp]; exact run_get hv (by omega)
  have hy : PairAt st.data.dmem (el (sp m0) (hl cur + i - 1)) (Lh.getD (i - 1) default) := by
    have := run_get hsc (j := i - 1) (by simp only [List.length_take]; omega)
    rwa [el_el, SmallP.getD_take (by omega), show hl cur + (i - 1) = hl cur + i - 1 by omega] at this
  obtain ⟨l10, -⟩ := pair_load r1 (o := 0) (by rw [g23, BitVec.add_zero]; exact hx)
  obtain ⟨l20, -⟩ := pair_load r2 (o := 0) (by rw [g24, BitVec.add_zero]; exact hy)
  have hxw := pair_lt hx
  have hyw := pair_lt hy
  set tmp := Lh.getD i default with htmpd
  set Ly := Lh.getD (i - 1) default with hLyd
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 32)).eval E = decide (i + 1 = cur.length - hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 32 = _ from g32) (by omega) (by omega)
  have eC := cmpR (E := E) (a := .load 1 0 8) (b := .load 2 0 8) hxw.1 hyw.1 l10 l20
  -- numbers
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hRi1 := el_sp_nat hpre hS (j := hl cur + i - 1) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hsp24 : (sp m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 848 := by
    rw [LayoutTables.rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  -- the leaf's store: `tmp` to the scratch's `[h + i]`
  have store : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf ra) = true →
      writesWithin Sy [frW, (2, 16, 32), (3, 0, 24)] = true → cpB Sy 2 16 16 (ldw 1 0) = true →
      Base LeR rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) (hl cur)) (Lh.take (i + 1)) ∧ EAt st'.data (sp m0) SL := by
    intro Sy st' hm hw hw' hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hso := hm.sameOutside_within hA.wf hw'
    have hd : ∀ (a : BitVec 64) (M : List T),
        (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * (hl cur + i) ∨
          (rspOf m0).toNat - 824 + 16 * (hl cur + i) + 16 ≤ a.toNat) →
        (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 848 ∨ (rspOf m0).toNat - 824 ≤ a.toNat) →
        (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (2, 16, 32), (3, 0, 24)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 ha3 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, hRi1]
        dsimp only; omega
      · rw [r3, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
    have hpt := put_pair hm r2 hcp (by decide) r1 (o' := 0) (by rw [g23, BitVec.add_zero]; exact hx)
    rw [g24, el_succ, Nat.sub_add_cancel (by omega)] at hpt
    have hsc' := keep_run hso hsc (by simp only [List.length_take]; omega)
      (hd _ _ (.inl (by simp only [List.length_take]; omega)) (.inr (by omega))
        (.inl (by simp only [List.length_take]; omega)))
    have hsc2 := run_snoc hsc' (x := tmp) (by
      rw [el_el, List.length_take, Nat.min_eq_left (by omega)]; exact hpt)
    rw [htmpd, getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc2
    refine ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega) (by omega)), hsc2,
      keep_run hso hvL (by rw [sp_toNat (by omega)]; omega) (hd _ _ (.inl (by rw [sp_toNat (by omega)]; omega))
        (.inr (by rw [sp_toNat (by omega)])) (.inl (by rw [sp_toNat (by omega)]; omega)))⟩
  have hIn : keyR Ly ≤ keyR tmp → Ins keyR (srcR cur) Lh (i + 1) := fun hle => by
    have := ins_step (key := keyR) (h := i) (by rw [hsrc]; omega) hI le_rfl (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (64 - i) * 2048 ≤ inner 9 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wRa ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element, not below: the merge
    have v1 : decide (i + 1 = cur.length - hl cur) = true := e1.symm.trans hc.1
    have v2 : decide (keyR Ly ≤ keyR tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq] at v1 v2
    obtain ⟨hb', hv', hsc', hvL'⟩ := store hm (ww_of_edgeOk2 okRaMg) wHeadR.1 cHead.2.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r3 hb' hv'
      hpL hsL hvL' (hIn v2) hsc' (.inl ⟨hpc, v1, okRaMg, gRaMg, cSpill.2.1⟩)
  · -- not below: the next element
    have v1 : decide (i + 1 = cur.length - hl cur) = false := e1.symm.trans hc.1
    have v2 : decide (keyR Ly ≤ keyR tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at v1 v2
    obtain ⟨hb', hv', hsc', hvL'⟩ := store hm (ww_of_edgeOk2 okRaRa) wHeadR.2.1 cHead.2.2.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r3 hb' hv'
      hpL hsL hvL' (hIn v2) hsc' (.inr ⟨hpc, by omega, okRaRa, gRaRa⟩)
  · -- below: the inner loop, the hole at `i`
    have v2 : decide (keyR Ly ≤ keyR tmp) = false := eC.symm.trans hc.1
    simp only [decide_eq_false_iff_not, Nat.not_le] at v2
    obtain ⟨hb', hv', hsc', hvL'⟩ := store hm (ww_of_edgeOk2 okRaRb) wHeadR.2.2 cHead.2.2.2.2
    have hl3 := gRaRb
    have gk : ∀ j y, (j, y) ∈ idG [20, 21, 31, 22, 32, 33, 34, 29] ++ [(25, .var 29), (26, .load 1 0 8),
        (27, .load 1 8 8), (24, addL (.bin .add .W64 (.var 34) (.var 29)) m32), (42, .ptr 0 (-800))] →
        gOf (σOf rb wRa.S2) E j = y.eval E := fun j y h => gOf_of hl3 h E
    have f24 : gOf (σOf rb wRa.S2) E 24 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + i - 1) := by
      rw [gk 24 (addL (.bin .add .W64 (.var 34) (.var 29)) m32) (by decide), ev_add, ev_lit, ev_add, ev_var, ev_var,
        add_m32]
      show g 34 + g 29 + _ = _
      rw [g34, g29, show hl cur + i - 1 = hl cur + (i - 1) by omega]
      exact (el_pred _ (by omega)).trans (el_el _ _ _)
    have hA' := into_rb (Sy := wRa.S2) hpre hS hA rfl rfl hpA hm hpc okRaRb (σc := σc) (cur := cur)
      (by rw [gk 42 (.ptr 0 (-800)) (by decide), ev_ptr r0, base_fr hA, spill_eq])
      ⟨⟨hb', ⟨(gk 20 (.var 20) (by decide)).trans g20, (gk 21 (.var 21) (by decide)).trans g21, h33⟩, h2,
        (gk 31 (.var 31) (by decide)).trans g31, (gk 32 (.var 32) (by decide)).trans g32, hv'⟩,
        ⟨i, hi1, ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, le_rfl, by rw [holeAt_self (by omega)]; exact hsc',
          (gk 22 (.var 22) (by decide)).trans g22, (gk 29 (.var 29) (by decide)).trans g29,
          (gk 26 (.load 1 0 8) (by decide)).trans l10, (gk 27 (.load 1 8 8) (by decide)).trans
            (pair_load r1 (o := 0) (by rw [g23, BitVec.add_zero]; exact hx)).2, fun r h1 h2 => by
            obtain rfl : r = i - 1 := by omega
            exact v2⟩, (gk 25 (.var 29) (by decide)).trans g29, f24⟩,
        ⟨SL, hpL, hsL, hvL'⟩, (gk 33 (.var 33) (by decide)).trans g33, (gk 34 (.var 34) (by decide)).trans g34⟩
    have h22' : (gOf (σOf rb wRa.S2) E 22).toNat = i := by
      rw [gk 22 (.var 22) (by decide), ev_var, show E.vars 22 = g 22 from rfl, hg22]
    have h25' : (gOf (σOf rb wRa.S2) E 25).toNat = 16 * i := by
      rw [gk 25 (.var 29) (by decide), ev_var, show E.vars 29 = g 29 from rfl, g29, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 10 hA' (μ_inner (n := 9) (n' := 10) rfl (by
      show (64 - min 64 (gOf (σOf rb wRa.S2) E 22).toNat) * 2048 + min 999 (gOf (σOf rb wRa.S2) E 25).toNat <
        (64 - min 64 (g 22).toNat) * 2048 + 1000
      rw [h22', h25', hg22]; omega) _ _))

end

/-! ## The right half's hole at `0`, its inner loop -/

/-- An inner loop's step: the hole one place left. -/
theorem inner_hole {n : Nat} (hn : n = 6 ∨ n = 10) {g g' : Nat → BitVec 64} {i p : Nat}
    (h22 : (g' 22).toNat = i) (h25 : (g' 25).toNat = 16 * (p - 1)) (g22 : (g 22).toNat = i)
    (g25 : (g 25).toNat = 16 * p) (hp : 1 ≤ p) (hp' : p < 60) : inner n g' < inner n g := by
  rcases hn with rfl | rfl <;> simp only [inner, h22, h25, g22, g25] <;> omega

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From the right half's hole at `0`**: `tmp` into it, then the next element or the merge. -/
theorem rz_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rz (fact rt S σ xs m0 11) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 11 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32, hv⟩,
    ⟨i, Lh, hi1, hil, hI, -, hsc, g22, g29, g26, g27, hlt⟩, g24, ⟨SL, hpL, hsL, hvL⟩, g33, g34⟩, e42⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  rw [hsrc] at hil
  have hLl : Lh.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hpL.length_eq]; simp only [srcL, List.length_take]; omega
  set E := rz.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 24, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g 42, 24) = _; rw [e42]
  have h17 := base48 hpre hS hA
  set tmp := Lh.getD i default with htmpd
  have hxw : tmp.1 < 2 ^ 64 ∧ tmp.2 < 2 ^ 64 := by
    have := pair_lt (run_get hv (j := hl cur + i) (by omega))
    rwa [← srcR_get, ← ins_get hI (by rw [hsrc]; omega)] at this
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hsp24 : (sp m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 848 := by
    rw [LayoutTables.rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  have hSC : ((holeAt Lh 0 i (Lh.getD 0 default)).take (i + 1)).length = i + 1 :=
    holeAt_take_length (by omega) (by omega)
  have nl : ∀ p : BitVec 64, (el (sp m0) (hl cur)).toNat + 16 ≤ p.toNat →
      p.toNat < (el (sp m0) (hl cur)).toNat + 16 * (i + 1) → ∀ q ∈ [frW, (1, 0, 16), (2, 0, 24)],
      ∀ b n, E.regions[q.1]? = some (b, n) → p.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ p.toNat := by
    intro p hp hp' q hq b n hb
    rw [hRh] at hp hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [g24, hRh]
      dsimp only; omega
    · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
  have store : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf rz) = true →
      writesWithin Sy [frW, (1, 0, 16), (2, 0, 24)] = true → cpB Sy 1 0 16 tmpS = true →
      Base LeR rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh 0 i tmp).take (i + 1)) ∧ EAt st'.data (sp m0) SL := by
    intro Sy st' hm hw hw' hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hso := hm.sameOutside_within hA.wf hw'
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 848 ∨
        (rspOf m0).toNat - 824 + 16 * hl cur + 16 ≤ a.toNat ∨
        ((rspOf m0).toNat - 824 ≤ a.toNat ∧ a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * hl cur)) →
        (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (1, 0, 16), (2, 0, 24)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, hRh]
        dsimp only; omega
      · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
    have hpt := put_tmp hm r1 hcp (by decide) hxw g26 g27
    rw [g24, BitVec.add_zero] at hpt
    have hsc' := run_set (j := 0) hsc (by rw [el_zero]; exact hpt) (by rw [hSC, hRh]; omega)
      fun p h1 h2 h3 => hso p (not_lim fun q hq b n hb => by
        rw [hSC] at h2
        simp only [Nat.mul_zero, Nat.add_zero] at h3
        rcases h3 with h3 | h3
        · omega
        · exact nl p h3 h2 q hq b n hb)
    rw [holeAt_take_set (by omega) (by omega)] at hsc'
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), hsc',
      keep_run hso hvL (by rw [sp_toNat (by omega)]; omega) (hd _ _ (.inr (.inr ⟨by rw [sp_toNat (by omega)],
        by rw [sp_toNat (by omega)]; omega⟩)) (.inl (by rw [sp_toNat (by omega)]; omega)))⟩
  have hI' : Ins keyR (srcR cur) (holeAt Lh 0 i tmp) (i + 1) :=
    ins_step (h := 0) (by rw [hsrc]; omega) hI (by omega) (fun h => absurd h (by omega))
      (fun r _ h2 => hlt r (by omega) h2)
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 32)).eval E = decide (i + 1 = cur.length - hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 32 = _ from g32) (by omega) (by omega)
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (64 - i) * 2048 ≤ inner 11 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wRz ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have v1 : decide (i + 1 = cur.length - hl cur) = true := e1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    obtain ⟨hb', hv', hsc', hvL'⟩ := store hm (ww_of_edgeOk2 okRzMg) wZeroR.1 cZero.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r2 hb' hv' hpL hsL
      hvL' hI' hsc' (.inl ⟨hpc, v1, okRzMg, gRzMg, cSpill.2.2.2⟩)
  · have v1 : decide (i + 1 = cur.length - hl cur) = false := e1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v1
    obtain ⟨hb', hv', hsc', hvL'⟩ := store hm (ww_of_edgeOk2 okRzRa) wZeroR.2 cZero.2.2
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r2 hb' hv' hpL hsL
      hvL' hI' hsc' (.inr ⟨hpc, by omega, okRzRa, gRzRa⟩)


/-- From the right half's inner loop at `p = 1`, the moved hole at `0`: into `rz`. -/
theorem rb_zero (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rb (fact rt S σ xs m0 10) g st) {pre : List T} (hpA : Parts D xs m0 pre rb g)
    {st' : MachineState} (hm : Match (rb.envAt k g st.data) wRb.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + rz.i))
    {σc : RtState} {cur Lh SL : List T} {i : Nat} (hb' : Base LeR rt S σ xs m0 σc pre cur st'.data)
    (h33 : cur.length < 33) (h2 : 2 ≤ cur.length) (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length)
    (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (16 * i))
    (g26 : g 26 = BitVec.ofNat 64 (Lh.getD i default).1) (g27 : g 27 = BitVec.ofNat 64 (Lh.getD i default).2)
    (g31 : g 31 = BitVec.ofNat 64 (hl cur)) (g32 : g 32 = BitVec.ofNat 64 (cur.length - hl cur))
    (g33 : g 33 = el (vC m0 pre) (hl cur)) (g34 : g 34 = el (sp m0) (hl cur)) (hg22 : (g 22).toNat = i)
    (hg25 : (g 25).toNat = 16 * 1) (hil : i < cur.length - hl cur) (hI : Ins keyR (srcR cur) Lh i)
    (hlt : ∀ r, 1 - 1 ≤ r → r < i → keyR (Lh.getD i default) < keyR (Lh.getD r default))
    (hv' : EAt st'.data (vC m0 pre) cur) (hpL : SL.Perm (srcL cur)) (hsL : SL.Pairwise fun x y => keyR x ≤ keyR y)
    (hvL' : EAt st'.data (sp m0) SL)
    (hsc' : EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh (1 - 1) i (Lh.getD (1 - 1) default)).take (i + 1)))
    (hi1 : 1 ≤ i := by omega) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st' := by
  set E := rb.envAt k g st.data with hE
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have hl3 := gRbRz
  have gk : ∀ j y, (j, y) ∈ idG [20, 21, 31, 22, 32, 33, 34, 29, 26, 27] ++ [(24, .var 34), (42, .ptr 0 (-800))] →
      gOf (σOf rz wRb.S0) E j = y.eval E := fun j y h => gOf_of hl3 h E
  have hA' := into_rz (Sy := wRb.S0) hpre hS hA rfl rfl hpA hm hpc okRbRz (σc := σc) (cur := cur)
    (by rw [gk 42 (.ptr 0 (-800)) (by decide), ev_ptr r0, base_fr hA, spill_eq])
    ⟨⟨hb', ⟨(gk 20 (.var 20) (by decide)).trans g20, (gk 21 (.var 21) (by decide)).trans g21, h33⟩, h2,
      (gk 31 (.var 31) (by decide)).trans g31, (gk 32 (.var 32) (by decide)).trans g32, hv'⟩,
      ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, Nat.zero_le _, hsc', (gk 22 (.var 22) (by decide)).trans g22,
        (gk 29 (.var 29) (by decide)).trans g29, (gk 26 (.var 26) (by decide)).trans g26,
        (gk 27 (.var 27) (by decide)).trans g27, hlt⟩, (gk 24 (.var 34) (by decide)).trans g34,
      ⟨SL, hpL, hsL, hvL'⟩, (gk 33 (.var 33) (by decide)).trans g33, (gk 34 (.var 34) (by decide)).trans g34⟩
  have h22' : (gOf (σOf rz wRb.S0) E 22).toNat = i := by rw [gk 22 (.var 22) (by decide), ev_var]; exact hg22
  exact .done _ (Next.to 11 hA' (μ_inner (n := 10) (n' := 11) rfl (by
    show (64 - min 64 (gOf (σOf rz wRb.S0) E 22).toNat) * 2048 <
      (64 - min 64 (g 22).toNat) * 2048 + min 999 (g 25).toNat
    rw [h22', hg22, hg25]; omega) _ _))

/-- From the right half's inner loop, `tmp` below `[h + p - 2]`: the hole at `p - 1`. -/
theorem rb_left (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rb (fact rt S σ xs m0 10) g st) {pre : List T} (hpA : Parts D xs m0 pre rb g)
    {st' : MachineState} (hm : Match (rb.envAt k g st.data) wRb.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + rb.i))
    {σc : RtState} {cur Lh SL : List T} {i p : Nat} (hb' : Base LeR rt S σ xs m0 σc pre cur st'.data)
    (h33 : cur.length < 33) (h2 : 2 ≤ cur.length) (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length)
    (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (16 * i))
    (g26 : g 26 = BitVec.ofNat 64 (Lh.getD i default).1) (g27 : g 27 = BitVec.ofNat 64 (Lh.getD i default).2)
    (g25 : g 25 = BitVec.ofNat 64 (16 * p)) (g31 : g 31 = BitVec.ofNat 64 (hl cur))
    (g32 : g 32 = BitVec.ofNat 64 (cur.length - hl cur)) (g33 : g 33 = el (vC m0 pre) (hl cur))
    (g34 : g 34 = el (sp m0) (hl cur)) (hg22 : (g 22).toNat = i) (hg25 : (g 25).toNat = 16 * p) (hp2 : 2 ≤ p)
    (hpi : p ≤ i) (hil : i < cur.length - hl cur) (hI : Ins keyR (srcR cur) Lh i)
    (hlt : ∀ r, p - 1 - 1 ≤ r → r < i → keyR (Lh.getD i default) < keyR (Lh.getD r default))
    (hv' : EAt st'.data (vC m0 pre) cur) (hpL : SL.Perm (srcL cur)) (hsL : SL.Pairwise fun x y => keyR x ≤ keyR y)
    (hvL' : EAt st'.data (sp m0) SL)
    (hsc' : EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh (p - 1) i (Lh.getD (p - 1) default)).take (i + 1))) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st' := by
  set E := rb.envAt k g st.data with hE
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have hl3 := gRbRb
  have gk : ∀ j y, (j, y) ∈ idG [20, 21, 31, 22, 32, 33, 34, 29, 26, 27] ++ [(25, addL (.var 25) m16),
      (24, addL (.bin .add .W64 (.var 34) (addL (.var 25) m16)) m32), (42, .ptr 0 (-800))] →
      gOf (σOf rb wRb.S1) E j = y.eval E := fun j y h => gOf_of hl3 h E
  have s25 : (addL (.var 25) m16).eval E = BitVec.ofNat 64 (16 * (p - 1)) := by
    rw [ev_add, ev_lit, ev_var, BitVec.add_comm]; show _ + g 25 = _; rw [g25]; exact m16_sh (by omega)
  have f25 : gOf (σOf rb wRb.S1) E 25 = BitVec.ofNat 64 (16 * (p - 1)) :=
    (gk 25 (addL (.var 25) m16) (by decide)).trans s25
  have f24 : gOf (σOf rb wRb.S1) E 24 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + (p - 1) - 1) := by
    rw [gk 24 (addL (.bin .add .W64 (.var 34) (addL (.var 25) m16)) m32) (by decide), ev_add, ev_lit, ev_add, s25,
      ev_var, add_m32]
    show g 34 + _ + _ = _
    rw [g34, show hl cur + (p - 1) - 1 = hl cur + (p - 1 - 1) by omega]
    exact (el_pred _ (by omega)).trans (el_el _ _ _)
  have hA' := into_rb (Sy := wRb.S1) hpre hS hA rfl rfl hpA hm hpc okRbRb (σc := σc) (cur := cur)
    (by rw [gk 42 (.ptr 0 (-800)) (by decide), ev_ptr r0, base_fr hA, spill_eq])
    ⟨⟨hb', ⟨(gk 20 (.var 20) (by decide)).trans g20, (gk 21 (.var 21) (by decide)).trans g21, h33⟩, h2,
      (gk 31 (.var 31) (by decide)).trans g31, (gk 32 (.var 32) (by decide)).trans g32, hv'⟩,
      ⟨p - 1, by omega, ⟨i, Lh, by omega, by rw [hsrc]; omega, hI, by omega, hsc',
        (gk 22 (.var 22) (by decide)).trans g22, (gk 29 (.var 29) (by decide)).trans g29,
        (gk 26 (.var 26) (by decide)).trans g26, (gk 27 (.var 27) (by decide)).trans g27, hlt⟩, f25, f24⟩,
      ⟨SL, hpL, hsL, hvL'⟩, (gk 33 (.var 33) (by decide)).trans g33, (gk 34 (.var 34) (by decide)).trans g34⟩
  have h22' : (gOf (σOf rb wRb.S1) E 22).toNat = i := by rw [gk 22 (.var 22) (by decide), ev_var]; exact hg22
  have h25' : (gOf (σOf rb wRb.S1) E 25).toNat = 16 * (p - 1) := by
    rw [f25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact .done _ (Next.to 10 hA' (μ_inner (n := 10) (n' := 10) rfl
    (inner_hole (.inr rfl) h22' h25' hg22 hg25 (by omega) (by omega)) _ _))

/-- **From the right half's inner loop**, the hole at `p`: `[h + p - 1]` to `[h + p]`; at `p = 1` the hole at `0`;
while `tmp` is below `[h + p - 2]` the hole at `p - 1`; else `tmp` into it, then the next element or the merge. -/
theorem rb_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rb (fact rt S σ xs m0 10) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨⟨⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32, hv⟩,
    ⟨p, hp1, ⟨i, Lh, hi1, hil, hI, hpi, hsc, g22, g29, g26, g27, hlt⟩, g25, g24⟩, ⟨SL, hpL, hsL, hvL⟩, g33, g34⟩,
    e42⟩, hpA⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  rw [hsrc] at hil
  have hLl : Lh.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hpL.length_eq]; simp only [srcL, List.length_take]; omega
  set E := rb.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 24, 48) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (sp m0 - BitVec.ofNat 64 24, 24) := by
    rw [reg_at]; show some (g 42, 24) = _; rw [e42]
  have h17 := base48 hpre hS hA
  set tmp := Lh.getD i default with htmpd
  set Lp1 := Lh.getD (p - 1) default with hLp1
  set SC := (holeAt Lh p i (Lh.getD p default)).take (i + 1) with hSCd
  have hSC : SC.length = i + 1 := holeAt_take_length hpi (by omega)
  have hxw : tmp.1 < 2 ^ 64 ∧ tmp.2 < 2 ^ 64 := by
    have := pair_lt (run_get hv (j := hl cur + i) (by omega))
    rwa [← srcR_get, ← ins_get hI (by rw [hsrc]; omega)] at this
  have hRp := el_sp_nat hpre hS (j := hl cur + p - 1) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have hV0 := elv_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  have hsp24 : (sp m0 - BitVec.ofNat 64 24).toNat = (rspOf m0).toNat - 848 := by
    rw [LayoutTables.rsp_sub (by rw [sp_toNat (by omega)]; omega), sp_toNat (by omega)]; omega
  have t24 := pred16_nat g24 (by omega)
  -- `[h + p - 1]`, read at `16` of region 1
  have hy1 : PairAt st.data.dmem (el (sp m0) (hl cur + p - 1)) Lp1 := by
    have := run_get hsc (j := p - 1) (by omega)
    rwa [el_el, holeAt_take_get (by omega) hpi (by omega), show hl cur + (p - 1) = hl cur + p - 1 by omega] at this
  have e25 : (SBool.cmp .eq .W64 (.var 25) (.lit 16)).eval E = decide (p = 1) := by
    rw [ev_eqN (E := E) (a := .var 25) (b := .lit 16) (x := 16 * p) (y := 16) g25 rfl (by omega) (by decide)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hd : ∀ (a : BitVec 64) (M : List T) (lo : Nat), (a.toNat + 16 * M.length ≤
      (rspOf m0).toNat - 840 + 16 * (hl cur + p - 1) + lo ∨
        (rspOf m0).toNat - 840 + 16 * (hl cur + p - 1) + 48 ≤ a.toNat) →
      (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 848 ∨ (rspOf m0).toNat - 824 ≤ a.toNat) →
      (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨ (rspOf m0).toNat + 8 ≤ a.toNat) →
      ∀ q ∈ [frW, (1, lo, 48), (2, 0, 24)], ∀ b n, E.regions[q.1]? = some (b, n) →
        b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
    intro a M lo ha1 ha2 ha3 q hq b n hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [t24, hRp]
      dsimp only; omega
    · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
  -- a byte of the run past its first `16 lo'` is outside the leaf's writes but the hole's
  have nl : ∀ (lo : Nat) (t : BitVec 64), (el (sp m0) (hl cur)).toNat ≤ t.toNat →
      t.toNat < (el (sp m0) (hl cur)).toNat + 16 * (i + 1) →
      (t.toNat < (rspOf m0).toNat - 840 + 16 * (hl cur + p - 1) + lo ∨
        (rspOf m0).toNat - 840 + 16 * (hl cur + p - 1) + 48 ≤ t.toNat) →
      ∀ q ∈ [frW, (1, lo, 48), (2, 0, 24)], ∀ b n, E.regions[q.1]? = some (b, n) →
        t.toNat < b.toNat + q.2.1 ∨ b.toNat + q.2.2 ≤ t.toNat := by
    intro lo t ht1 ht2 ht3 q hq b n hb
    rw [hRh] at ht1 ht2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [t24, hRp]
      dsimp only; omega
    · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
  obtain ⟨l116, -⟩ := pair_load r1 (o := 16) (by rw [g24]; exact hy1)
  -- the move: `[h + p - 1]` to `[h + p]`
  have move : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf rb) = true →
      cpB Sy 1 32 16 (ldw 1 16) = true → PairAt st'.data.dmem (el (sp m0) (hl cur + p)) Lp1 ∧
        Base LeR rt S σ xs m0 σc pre cur st'.data := by
    intro Sy st' hm hw hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hpt := put_pair hm r1 hcp (by decide) r1 (o' := 16) (by rw [g24]; exact hy1)
    rw [show (32 : Nat) = 16 + 16 from rfl, ← addr_add, g24, el_succ, Nat.sub_add_cancel (by omega)] at hpt
    exact ⟨hpt, hb'⟩
  have keeps : ∀ {Sy : SState} {st' : MachineState} {lo : Nat}, Match E Sy st'.data →
      writesWithin Sy [frW, (1, lo, 48), (2, 0, 24)] = true → 16 ≤ lo →
      EAt st'.data (vC m0 pre) cur ∧ EAt st'.data (sp m0) SL := by
    intro Sy st' lo hm hw hlo
    have hso := hm.sameOutside_within hA.wf hw
    exact ⟨keep_run hso hv (by omega) (hd _ _ lo (by omega) (by omega) (by omega)),
      keep_run hso hvL (by rw [sp_toNat (by omega)]; omega) (hd _ _ lo (.inl (by rw [sp_toNat (by omega)]; omega))
        (.inr (by rw [sp_toNat (by omega)])) (.inl (by rw [sp_toNat (by omega)]; omega)))⟩
  -- after the move, the scratch's first `i + 1` from `h`: the hole at `p - 1`
  have moved : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [frW, (1, 32, 48), (2, 0, 24)] = true →
      PairAt st'.data.dmem (el (sp m0) (hl cur + p)) Lp1 →
      EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh (p - 1) i Lp1).take (i + 1)) := by
    intro Sy st' hm hw hpt
    have hso := hm.sameOutside_within hA.wf hw
    have hsc' := run_set (j := p) hsc (by rw [el_el]; exact hpt) (by rw [hSC, hRh]; omega)
      fun t h1 h2 h3 => hso t (not_lim (nl 32 t h1 (by rw [hSC] at h2; exact h2) (by
        rw [hRh] at h3 h1; rcases h3 with h3 | h3 <;> omega)))
    rwa [hSCd, holeAt_take_set hpi (by omega), hLp1, holeAt_shift (by omega) hpi (by omega)] at hsc'
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hg25 : (g 25).toNat = 16 * p := by rw [g25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  set Lp2 := Lh.getD (p - 2) default with hLp2
  -- `[h + p - 2]`, read at `0` of region 1
  have lp2 : 2 ≤ p → (SBool.cmp .ult .W64 (.var 26) (.load 1 0 8)).eval E = decide (keyR tmp < keyR Lp2) :=
      fun hp2 => by
    have hy2 : PairAt st.data.dmem (el (sp m0) (hl cur + p - 2)) Lp2 := by
      have := run_get hsc (j := p - 2) (by omega)
      rwa [el_el, holeAt_take_get (by omega) hpi (by omega), show hl cur + (p - 2) = hl cur + p - 2 by omega] at this
    have e24 : g 24 = el (sp m0) (hl cur + p - 2) := by
      apply eq_of_add16
      rw [g24, el_succ, show hl cur + p - 2 + 1 = hl cur + p - 1 by omega]
    obtain ⟨l100, -⟩ := pair_load r1 (o := 0) (by rw [e24, BitVec.add_zero]; exact hy2)
    exact cmpL (E := E) (a := .var 26) (b := .load 1 0 8) hxw.1 (pair_lt hy2).1 g26 l100
  -- `tmp` into the hole at `p - 1`: the step done
  have fin : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf rb) = true →
      writesWithin Sy [frW, (1, 16, 48), (2, 0, 24)] = true → cpB Sy 1 32 16 (ldw 1 16) = true →
      cpB Sy 1 16 16 tmpS = true → 2 ≤ p → ¬keyR tmp < keyR Lp2 →
      Base LeR rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧ EAt st'.data (sp m0) SL ∧
        Ins keyR (srcR cur) (holeAt Lh (p - 1) i tmp) (i + 1) ∧
        EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh (p - 1) i tmp).take (i + 1)) := by
    intro Sy st' hm hw hw' hc1 hc2 hp2 hge
    obtain ⟨hy, hb'⟩ := move hm hw hc1
    obtain ⟨hv', hvL'⟩ := keeps hm hw' (by decide)
    have hso := hm.sameOutside_within hA.wf hw'
    have hx := put_tmp hm r1 hc2 (by decide) hxw g26 g27
    rw [g24] at hx
    have hsc' := run_set2 (j := p - 1) hsc
      (by rw [el_el, show hl cur + (p - 1) = hl cur + p - 1 by omega]; exact hx)
      (by rw [el_el, Nat.sub_add_cancel hp1]; exact hy) (by rw [hSC, hRh]; omega)
      fun t h1 h2 h3 => hso t (not_lim (nl 16 t h1 (by rw [hSC] at h2; exact h2) (by
        rw [hRh] at h3 h1; rcases h3 with h3 | h3 <;> omega)))
    rw [Nat.sub_add_cancel hp1, hSCd, holeAt_take_set hpi (by omega), hLp1, holeAt_shift (by omega) hpi (by omega),
      holeAt_take_set (by omega) (by omega)] at hsc'
    refine ⟨hb', hv', hvL', ins_step (h := p - 1) (by rw [hsrc]; omega) hI (by omega) (fun _ => ?_)
      (fun r h1 h2 => hlt r h1 h2), hsc'⟩
    rw [show p - 1 - 1 = p - 2 by omega, ← hLp2, ← htmpd]
    omega
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 32)).eval E = decide (i + 1 = cur.length - hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 32 = _ from g32) (by omega) (by omega)
  have hin : (64 - i) * 2048 ≤ inner 10 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := rngJt) wRb ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `p = 1`: the hole at `0`
    have v1 : decide (p = 1) = true := e25.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    subst v1
    obtain ⟨hpt, hb'⟩ := move hm (ww_of_edgeOk2 okRbRz) cHole.2.2.2.2.1
    obtain ⟨hv', hvL'⟩ := keeps hm wHoleR.1 (by decide)
    exact rb_zero hpre hS hA hpA hm hpc hb' h33 h2 g20 g21 g22 g29 g26 g27 g31 g32 g33 g34 hg22 hg25 hil hI hlt hv'
      hpL hsL hvL' (moved hm wHoleR.1 hpt)
  · -- `tmp` below `[h + p - 2]`: the hole at `p - 1`
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyR tmp < keyR Lp2) = true := (lp2 (by omega)).symm.trans hc.1
    simp only [decide_eq_true_eq] at v2
    obtain ⟨hpt, hb'⟩ := move hm (ww_of_edgeOk2 okRbRb) cHole.2.2.2.2.2.1
    obtain ⟨hv', hvL'⟩ := keeps hm wHoleR.2.1 (by decide)
    exact rb_left hpre hS hA hpA hm hpc hb' h33 h2 g20 g21 g22 g29 g26 g27 g25 g31 g32 g33 g34 hg22 hg25 (by omega)
      hpi hil hI (fun r h1 h2 => by
        by_cases hr : r = p - 2
        · subst hr; exact v2
        · exact hlt r (by omega) h2) hv' hpL hsL hvL' (moved hm wHoleR.2.1 hpt)
  · -- not below, the half's last: the merge
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyR tmp < keyR Lp2) = false := (lp2 (by omega)).symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v2
    have v3 : decide (i + 1 = cur.length - hl cur) = true := e1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v3
    obtain ⟨hb', hv', hvL', hI', hsc'⟩ := fin hm (ww_of_edgeOk2 okRbMg) wHoleR.2.2.1 cHole.2.2.2.2.2.2.1
      cHole.2.2.2.2.2.2.2.1 (by omega) v2
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r2 hb' hv' hpL hsL
      hvL' hI' hsc' (.inl ⟨hpc, v3, okRbMg, gRbMg, cSpill.2.2.1⟩)
  · -- not below: the next element
    have v1 : decide (p = 1) = false := e25.symm.trans hc.2.2.1
    simp only [decide_eq_false_iff_not] at v1
    have v2 : decide (keyR tmp < keyR Lp2) = false := (lp2 (by omega)).symm.trans hc.2.1
    simp only [decide_eq_false_iff_not] at v2
    have v3 : decide (i + 1 = cur.length - hl cur) = false := e1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v3
    obtain ⟨hb', hv', hvL', hI', hsc'⟩ := fin hm (ww_of_edgeOk2 okRbRa) wHoleR.2.2.2 cHole.2.2.2.2.2.2.2.2.1
      cHole.2.2.2.2.2.2.2.2.2 (by omega) v2
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 r2 hb' hv' hpL hsL
      hvL' hI' hsc' (.inr ⟨hpc, by omega, okRbRa, gRbRa⟩)

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
