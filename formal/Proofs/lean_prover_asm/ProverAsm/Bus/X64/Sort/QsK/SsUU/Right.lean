module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Ins
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.MgCut

/-!
# `quicksort<(usize, usize)>`'s small sort: the right half's insertion

`rp_step`, `ra_step`, `rb_step`, `rz_step`: as the left half's (`SsUU.Ins`), on the right half from the scratch's `[h]`
(`RightX`: the left half sorted in the scratch, `v + 16 h` ghost 33, the scratch's `[h]` ghost 34). After the half's
last element, the merge (`mg`), its runs the sorted halves (`Ss.pmg_start`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB regions_of ins_step ins_done ins_get ins_over srcR_get
  holeAt_take_length holeAt_take_set holeAt_take_get)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- `16` past the frame's top's RSP plus `16 j`: the scratch's `[j]`. -/
theorem rs_el16 (m0 : MachineData) (j : Nat) :
    BitVec.ofNat 64 16 + (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 (16 * j)) =
      el (sp m0) j := by
  rw [BitVec.add_comm, ← rs_el m0 j, show 16 * (j + 1) = 16 * j + 16 by omega, BitVec.ofNat_add]
  exact BitVec.add_assoc _ _ _

/-- An element less `16`. -/
theorem el_m16 (a : BitVec 64) (j : Nat) : el a (j + 1) + BitVec.ofNat 64 m16 = el a j := by
  rw [← el_succ, BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofNat 64 m16 = 0#64 by decide, BitVec.add_zero]

/-- `-16` past `n` elements: the last. -/
theorem m16_el (a : BitVec 64) {n : Nat} (hn : 1 ≤ n) :
    BitVec.ofNat 64 m16 + (a + BitVec.ofNat 64 (16 * n)) = el a (n - 1) := by
  rw [BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (16 * n)), m16_sh hn]

/-! ## Into the merge -/

section
variable [Kraken.Labels] {E : Env} {m0 : MachineData} {pre cur : List T}

/-- The ghosts of an edge into the merge from the right half, its front `x` (`v + 16 h` in the scratch). -/
abbrev gMgX (x : Sym) : List (Nat × Sym) :=
  idG [20, 21] ++ [(41, .var 31), (35, x), (36, .ptr 0 (-776)), (37, .var 20), (38, spAdd (sh4 (.var 21))),
    (39, addL x m16), (40, addC m16 (.bin .add .W64 (.var 20) (sh4 (.var 21))))]

/-- **The merge's ghosts** from the edge's: the fronts at the halves' firsts, the backs `16` below their ends, the
output's ends `cur`'s, `h` steps left. -/
theorem mg_ghosts {σ' : List (Nat × Sym)} {x : Sym} (hg : gsOk σ' (gMgX x) = true) (r0 : E.regions[0]? = some (E.vars 17, 56))
    (e17 : E.vars 17 = rspOf m0 - BitVec.ofNat 64 48) (g20 : E.vars 20 = SsF.vC m0 pre)
    (g21 : E.vars 21 = BitVec.ofNat 64 cur.length) (g31 : E.vars 31 = BitVec.ofNat 64 (hl cur))
    (hx : x.eval E = el (sp m0) (hl cur)) (h2 : 2 ≤ cur.length) (h33 : cur.length < 33) :
    gOf σ' E 20 = SsF.vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧ gOf σ' E 36 = sp m0 ∧
      gOf σ' E 35 = el (sp m0) (hl cur) ∧ gOf σ' E 39 + BitVec.ofNat 64 16 = el (sp m0) (hl cur) ∧
      gOf σ' E 38 + BitVec.ofNat 64 16 = el (sp m0) cur.length ∧ gOf σ' E 37 = SsF.vC m0 pre ∧
      gOf σ' E 40 = el (SsF.vC m0 pre) (cur.length - 1) ∧ gOf σ' E 41 = BitVec.ofNat 64 (hl cur) := by
  have s21 : (sh4 (.var 21)).eval E = BitVec.ofNat 64 (16 * cur.length) := by
    rw [sh4]; exact ev_shl4 g21 (by omega)
  refine ⟨(gOf_of hg (j := 20) (x := .var 20) (by simp) E).trans g20,
    (gOf_of hg (j := 21) (x := .var 21) (by simp) E).trans g21, ?_,
    (gOf_of hg (j := 35) (x := x) (by simp) E).trans hx, ?_, ?_,
    (gOf_of hg (j := 37) (x := .var 20) (by simp) E).trans g20, ?_,
    (gOf_of hg (j := 41) (x := .var 31) (by simp) E).trans g31⟩
  · rw [gOf_of hg (j := 36) (x := .ptr 0 (-776)) (by simp) E, ev_ptr r0, e17]; exact sp_eq m0
  · rw [gOf_of hg (j := 39) (x := addL x m16) (by simp) E, ev_add, ev_lit, m16_add, hx]
  · rw [gOf_of hg (j := 38) (x := spAdd (sh4 (.var 21))) (by simp) E, ev_spAdd r0, s21, e17,
      show 16 * cur.length = 16 * (cur.length - 1 + 1) by omega, rs_el, el_succ, Nat.sub_add_cancel (by omega)]
  · rw [gOf_of hg (j := 40) (x := addC m16 (.bin .add .W64 (.var 20) (sh4 (.var 21)))) (by simp) E, ev_add, ev_lit,
      ev_add, s21, ev_var, g20, m16_el _ (by omega)]

end

/-! ## Into the cuts of the right half -/

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {pre : List T}

/-- **Into the right half's head.** -/
theorem into_ra (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σOf ra Sy) A ra 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : SsF.PRa LexLe keyUU rt S σ xs m0 σc pre cur (gOf (σOf ra Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 6) (fact rt S σ xs m0 6) (gOf (σOf ra Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf ra Sy) (A.envAt k g st.data) with hg'
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, ⟨i, Lh, hi1, hil, -, -, g22, -, g23, g24⟩, -, g33, g34⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < cur.length - hl cur := by simp only [srcR, List.length_drop] at hil; omega
  have hVi := el_v_nat hpre hb.2.2.2.1 (i := hl cur + i) (by omega)
  have hRi := el_sp_nat hpre hS (j := hl cur + i - 1) (by omega)
  have p1 : InCur xs m0 pre (g' 23) 16 := by unfold InCur; rw [g23, hVi]; omega
  have p2 : InScr 840 m0 (g' 24) 32 := by unfold InScr; rw [g24, hRi]; omega
  set E' := (node 6).envAt k g' st'.data
  have r1 : E'.regions[1]? = some (g' 23, 16) := by rw [reg_at]; rfl
  have r2 : E'.regions[2]? = some (g' 24, 32) := by rw [reg_at]; rfl
  have v22 : (Sym.var 22).eval E' = BitVec.ofNat 64 i := g22
  have s22 : (sh4 (.var 22)).eval E' = BitVec.ofNat 64 (16 * i) := by rw [sh4]; exact ev_shl4 v22 (by omega)
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 6).rs.length = 3 := rfl
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> simp [node, ra]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide, .inl p1⟩
      · exact ⟨by decide, .inr p2⟩) (hap_two hpre hS (q1 := (23, 16)) (q2 := (24, 32)) rfl p1 p2)
    (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, ra, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (Sym.bin .add .W64 (.var 33) (sh4 (.var 22))).eval E' = E'.base 1 + BitVec.ofInt 64 0
    rw [ofInt0, Env.base_eq r1, ev_add, s22, g23, ev_var]
    show g' 33 + _ = _
    rw [g33]; exact el_el _ _ _
  · show (Sym.bin .add .W64 (.var 34) (sh4 (.var 22))).eval E' = E'.base 2 + BitVec.ofInt 64 16
    rw [Env.base_eq r2, ofInt16, g24, el_succ, show hl cur + i - 1 + 1 = hl cur + i by omega, ev_add, s22, ev_var]
    show g' 34 + _ = _
    rw [g34]; exact el_el _ _ _

/-- **Into the right half's inner loop.** -/
theorem into_rb (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rb.i))
    (hok : edgeOk2 (σOf rb Sy) A rb 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : SsF.PRb LexLe keyUU rt S σ xs m0 σc pre cur (gOf (σOf rb Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 7) (fact rt S σ xs m0 7) (gOf (σOf rb Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf rb Sy) (A.envAt k g st.data) with hg'
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, ⟨p, hp1, ⟨i, Lh, hi1, hil, -, hpi, -⟩, g25, g24⟩, -, -, g34⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  replace hil : i < cur.length - hl cur := by simp only [srcR, List.length_drop] at hil; omega
  have hRp := el_sp_nat hpre hS (j := hl cur + p - 1) (by omega)
  have t24 := pred16_nat g24 (by omega)
  have p1 : InScr 840 m0 (g' 24) 48 := by unfold InScr; rw [t24, hRp]; omega
  set E' := (node 7).envAt k g' st'.data
  have r1 : E'.regions[1]? = some (g' 24, 48) := by rw [reg_at]; rfl
  have e25 : (Sym.var 25).eval E' = BitVec.ofNat 64 (16 * p) := g25
  have e34 : (Sym.var 34).eval E' = el (sp m0) (hl cur) := g34
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 7).rs.length = 2 := rfl
      rcases (show r = 1 by omega) with rfl; simp [node, rb]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, .inr p1⟩) (hap_one rfl _) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, rb, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (Sym.bin .add .W64 (.var 34) (.var 25)).eval E' = E'.base 1 + BitVec.ofInt 64 32
    rw [Env.base_eq r1, show BitVec.ofInt 64 32 = BitVec.ofNat 64 16 + BitVec.ofNat 64 16 by decide,
      ← BitVec.add_assoc, g24, el_succ, ev_add, e34, e25, show hl cur + p - 1 + 1 = hl cur + p by omega]
    exact el_el _ _ _
  · show (Sym.bin .add .W64 (.var 34) (.bin .add .W64 (.lit (2 ^ 64 - 16)) (.var 25))).eval E' =
      E'.base 1 + BitVec.ofInt 64 16
    rw [Env.base_eq r1, ofInt16, g24, ev_add, e34, ev_add, ev_lit, e25, m16_sh hp1,
      show hl cur + p - 1 = hl cur + (p - 1) by omega]
    exact el_el _ _ _

/-- **Into the right half's hole at `0`.** -/
theorem into_rz (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rz.i))
    (hok : edgeOk2 (σOf rz Sy) A rz 1 Sy (limOf A) = true) {σc : RtState} {cur : List T}
    (hP : SsF.PRz LexLe keyUU rt S σ xs m0 σc pre cur (gOf (σOf rz Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 8) (fact rt S σ xs m0 8) (gOf (σOf rz Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf rz Sy) (A.envAt k g st.data) with hg'
  have hP' := hP
  obtain ⟨⟨hb, ⟨-, -, h33⟩, -, -, -, -⟩, -, g24, -, -, g34⟩ := hP'
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hh : hl cur = cur.length / 2 := rfl
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have p1 : InScr 840 m0 (g' 24) 16 := by unfold InScr; rw [g24, hRh]; omega
  set E' := (node 8).envAt k g' st'.data
  have r1 : E'.regions[1]? = some (g' 24, 16) := by rw [reg_at]; rfl
  refine to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by
      have : (node 8).rs.length = 2 := rfl
      rcases (show r = 1 by omega) with rfl; simp [node, rz]) rfl
    (parts_of rfl fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact ⟨by decide, .inr p1⟩) (hap_one rfl _) (fun q hq => ?_) ⟨σc, pre, cur, hP⟩
  simp only [node, rz, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show (Sym.var 34).eval E' = E'.base 1 + BitVec.ofInt 64 0
  rw [ofInt0, Env.base_eq r1, ev_var]
  show g' 34 = _
  rw [g34, g24]

/-! ## The right half's step done -/

/-- **The right half's step `i` done**, its first `i + 1` sorted in the scratch from `[h]`: the next element or,
after the half's last, the merge. -/
theorem right_next (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) (hA : AtQ 16 F' k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')]) (hAp : Parts 840 xs m0 pre A g)
    {n : Nat} (hn : rank n = 3) (hm : Match (A.envAt k g st.data) Sy st'.data) {σc : RtState} {cur : List T}
    {i : Nat} {L' : List T} (hin : (64 - i) * 2048 ≤ inner n g) (h33 : cur.length < 33) (h2 : 2 ≤ cur.length)
    (g20 : g 20 = vC m0 pre) (g21 : g 21 = BitVec.ofNat 64 cur.length)
    (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (16 * i)) (g31 : g 31 = BitVec.ofNat 64 (hl cur))
    (g32 : g 32 = BitVec.ofNat 64 (cur.length - hl cur)) (g33 : g 33 = el (vC m0 pre) (hl cur))
    (g34 : g 34 = el (sp m0) (hl cur)) (hb' : SsF.Base LexLe rt S σ xs m0 σc pre cur st'.data)
    (hv' : EAt st'.data (vC m0 pre) cur) (hSL : SsF.LSorted keyUU m0 cur st'.data)
    (hI' : Ins keyUU (srcR cur) L' (i + 1)) (hsc' : EAt st'.data (el (sp m0) (hl cur)) (L'.take (i + 1)))
    (hx : (st'.pc = Host.addrOf (k + mg.i) ∧ i + 1 = cur.length - hl cur ∧
        edgeOk2 (σOf mg Sy) A mg 1 Sy (limOf A) = true ∧ gsOk (σOf mg Sy) gMgR = true) ∨
      (st'.pc = Host.addrOf (k + ra.i) ∧ i + 1 < cur.length - hl cur ∧
        edgeOk2 (σOf ra Sy) A ra 1 Sy (limOf A) = true ∧ gsOk (σOf ra Sy) gRaN = true)) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n g st.data) st' := by
  set E := A.envAt k g st.data
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at, hA0]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  rcases hx with ⟨hpc, v1, hok, hg⟩ | ⟨hpc, v1, hok, hg⟩
  · rw [v1, ← hsrc] at hI'
    obtain ⟨hperm, hsort⟩ := ins_done hI'
    rw [List.take_of_length_le (by rw [hI'.1]; omega)] at hsc'
    obtain ⟨SL, hp1, hs1, hv1⟩ := hSL
    obtain ⟨f20, f21, f36, f35, f39, f38, f37, f40, f41⟩ :=
      mg_ghosts (E := E) (x := .var 34) hg r0 e17 g20 g21 g31 g34 h2 h33
    exact .done _ (Next.to 9 (into_mg hpre hS hA hA0 hAd hAp hm hpc hok
      (pmg_start keyUU hb' ⟨f20, f21, h33⟩ h2 hv' hp1 hs1 hv1 hperm hsort hsc' f36 f35 f39 f38 f37 f40 f41))
      (μ_rank (by rw [hn]; decide) _ _ _ _))
  · have gk := fun j (hj : (j, Sym.var j) ∈ gRaN) => gOf_of hg hj E
    have f22 : gOf (σOf ra Sy) E 22 = BitVec.ofNat 64 (i + 1) :=
      (gOf_of hg (j := 22) (x := addL (.var 22) 1) (by decide) E).trans (ev_add1 (a := .var 22) g22)
    have f29 : gOf (σOf ra Sy) E 29 = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [show 16 * (i + 1) = 16 * i + 16 by omega, gOf_of hg (j := 29) (x := addC 16 (.var 29)) (by decide) E]
      exact ev_add16 (a := .var 29) g29
    have s22 : (sh4 (addL (.var 22) 1)).eval E = BitVec.ofNat 64 (16 * (i + 1)) := by
      rw [sh4]; exact ev_shl4 (ev_add1 (a := .var 22) g22) (by omega)
    have f23 : gOf (σOf ra Sy) E 23 = el (vC m0 pre) (hl cur + (i + 1)) := by
      rw [gOf_of hg (j := 23) (x := .bin .add .W64 (.var 33) (sh4 (addL (.var 22) 1))) (by decide) E, ev_add, s22,
        ev_var]
      show g 33 + _ = _
      rw [g33]; exact el_el _ _ _
    have f24 : gOf (σOf ra Sy) E 24 = el (sp m0) (hl cur + (i + 1) - 1) := by
      rw [gOf_of hg (j := 24) (x := addL (.bin .add .W64 (.var 34) (sh4 (addL (.var 22) 1))) m16) (by decide) E,
        ev_add, ev_lit, ev_add, s22, ev_var, ← el_m16 (sp m0) (hl cur + (i + 1) - 1),
        show hl cur + (i + 1) - 1 + 1 = hl cur + (i + 1) by omega]
      show g 34 + _ + _ = _
      rw [g34]; exact congrArg (· + _) (el_el _ _ _)
    have hA' := into_ra hpre hS hA hA0 hAd hAp hm hpc hok (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32, hv'⟩,
        ⟨i + 1, L', by omega, by rw [hsrc]; omega, hI', hsc', f22, f29, f23, f24⟩,
        hSL, (gk 33 (by decide)).trans g33, (gk 34 (by decide)).trans g34⟩
    have h22' : (gOf (σOf ra Sy) E 22).toNat = i + 1 := by
      rw [f22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 6 hA' (μ_inner (n := n) (n' := 6) (by rw [hn]; rfl) (by
      show (64 - min 64 (gOf (σOf ra Sy) E 22).toNat) * 2048 + 1000 < inner n g
      rw [h22']; omega) _ _))

/-! ## The right half's start -/

/-- **From the right half's insertion's start**, its first `p0` presorted: past the half's last, the merge; else the
head of step `p0`. -/
theorem rp_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rp (fact rt S σ xs m0 5) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 5 g st.data) st := by
  obtain ⟨σc, pre, cur, hb, ⟨g20, g21, h33⟩, h2, hv, p0, R, SL, ⟨h1p, hp0h, hI, hRr, g30, g31, g32⟩, hp1, hs1,
    hsL⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  have hSLl : SL.length = hl cur := by rw [hp1.length_eq]; simp only [srcL, List.length_take]; omega
  set E := rp.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base_fr hA
  have h17 := base48 hpre hS hA
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0 hR0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have hRpl := R.length_take_le' p0
  have hRl : R.length = cur.length - hl cur := hI.1.trans hsrc
  have hpA : Parts 840 xs m0 pre rp g := parts_zero rfl _
  -- the leaf writes the frame's top only
  have keep : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf rp) = true →
      SsF.Base LexLe rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧ EAt st'.data (sp m0) SL ∧
        EAt st'.data (el (sp m0) (hl cur)) (R.take p0) := by
    intro Sy st' hm hw
    obtain ⟨hb', hso⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) → ∀ q ∈ limOf rp, ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha q hq b n hb
      rw [show limOf rp = [frW] from rfl, List.mem_singleton] at hq
      subst hq
      rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only; omega
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega)),
      keep_run hso hsL (by rw [sp_toNat (by omega)]; omega) (hd _ _ (.inl (by rw [sp_toNat (by omega)]; omega))),
      keep_run hso hRr (by omega) (hd _ _ (.inl (by omega)))⟩
  have eC : (SBool.not (.cmp .ult .W64 (.var 30) (.var 32))).eval E = !decide (p0 < cur.length - hl cur) := by
    rw [ev_not, ev_ltN (show (Sym.var 30).eval E = _ from g30) (show (Sym.var 32).eval E = _ from g32) (by omega) (by omega)]
  have e34 : (addC 16 (spAdd (sh4 (.var 31)))).eval E = el (sp m0) (hl cur) := by
    rw [ev_add, ev_lit, ev_spAdd r0, sh4, ev_shl4 (show (Sym.var 31).eval E = _ from g31) (by omega), e17]
    exact rs_el16 m0 _
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wRp ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the half presorted whole: the merge
    have v1 : (!decide (p0 < cur.length - hl cur)) = true := eC.symm.trans hc.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at v1
    obtain ⟨hb', hv', hsL', hR'⟩ := keep hm (ww_of_edgeOk2 okRpMg)
    have hp0 : p0 = (srcR cur).length := by omega
    rw [hp0] at hI
    obtain ⟨hperm, hsort⟩ := ins_done hI
    rw [List.take_of_length_le (by omega)] at hR'
    obtain ⟨f20, f21, f36, f35, f39, f38, f37, f40, f41⟩ :=
      mg_ghosts (E := E) gRp.1 r0 e17 g20 g21 g31 e34 h2 h33
    exact .done _ (Next.to 9 (into_mg hpre hS hA rfl rfl hpA hm hpc okRpMg
      (pmg_start keyUU hb' ⟨f20, f21, h33⟩ h2 hv' hp1 hs1 hsL' hperm hsort hR' f36 f35 f39 f38 f37 f40 f41))
      (μ_rank (by decide) _ _ _ _))
  · -- the head of step `p0`
    have v1 : (!decide (p0 < cur.length - hl cur)) = false := eC.symm.trans hc.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at v1
    obtain ⟨hb', hv', hsL', hR'⟩ := keep hm (ww_of_edgeOk2 okRpRa)
    have hg := gRp.2
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 31, 32]) => gOf_of hg (List.mem_append_left _ hj) E
    have v30 : (Sym.var 30).eval E = BitVec.ofNat 64 p0 := g30
    have s30 : (sh4 (.var 30)).eval E = BitVec.ofNat 64 (16 * p0) := by rw [sh4]; exact ev_shl4 v30 (by omega)
    have s31 : (sh4 (.var 31)).eval E = BitVec.ofNat 64 (16 * hl cur) := by
      rw [sh4]; exact ev_shl4 (show (Sym.var 31).eval E = _ from g31) (by omega)
    have e33 : (Sym.bin .add .W64 (.var 20) (sh4 (.var 31))).eval E = el (vC m0 pre) (hl cur) := by
      rw [ev_add, s31, ev_var]; show g 20 + _ = _; rw [g20]
    have f22 : gOf (σOf ra wRp.S1) E 22 = BitVec.ofNat 64 p0 := (gOf_of hg (j := 22) (x := .var 30) (by decide) E).trans g30
    have f29 : gOf (σOf ra wRp.S1) E 29 = BitVec.ofNat 64 (16 * p0) :=
      (gOf_of hg (j := 29) (x := sh4w (.var 30)) (by decide) E).trans (ev_sh4w v30 (by omega))
    have f33 : gOf (σOf ra wRp.S1) E 33 = el (vC m0 pre) (hl cur) :=
      (gOf_of hg (j := 33) (x := .bin .add .W64 (.var 20) (sh4 (.var 31))) (by decide) E).trans e33
    have f34 : gOf (σOf ra wRp.S1) E 34 = el (sp m0) (hl cur) :=
      (gOf_of hg (j := 34) (x := addC 16 (spAdd (sh4 (.var 31)))) (by decide) E).trans e34
    have f23 : gOf (σOf ra wRp.S1) E 23 = el (vC m0 pre) (hl cur + p0) := by
      rw [gOf_of hg (j := 23) (x := .bin .add .W64 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (sh4 (.var 30)))
        (by decide) E, ev_add, e33, s30]
      exact el_el _ _ _
    have f24 : gOf (σOf ra wRp.S1) E 24 = el (sp m0) (hl cur + p0 - 1) := by
      rw [gOf_of hg (j := 24) (x := addL (.bin .add .W64 (addC 16 (spAdd (sh4 (.var 31)))) (sh4 (.var 30))) m16)
        (by decide) E, ev_add, ev_lit, ev_add, e34, s30, ← el_m16 (sp m0) (hl cur + p0 - 1),
        show hl cur + p0 - 1 + 1 = hl cur + p0 by omega]
      exact congrArg (· + _) (el_el _ _ _)
    have hA' := into_ra hpre hS hA rfl rfl hpA hm hpc okRpRa (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32, hv'⟩,
        ⟨p0, R, h1p, by rw [hsrc]; omega, hI, hR', f22, f29, f23, f24⟩, ⟨SL, hp1, hs1, hsL'⟩, f33, f34⟩
    exact .done _ (Next.to 6 hA' (μ_rank (by decide) _ _ _ _))


/-! ## The right half's head -/

/-- **From the right half's head of step `i`**: `tmp = v[h + i]` to the scratch's `[h + i]`; not below `[h + i - 1]`,
the next element or the merge; else the inner loop, the hole at `i`. -/
theorem ra_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 ra (fact rt S σ xs m0 6) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 6 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32, hv⟩, ⟨i, Lh, hi1, hil, hI, hsc, g22, g29, g23, g24⟩,
    ⟨SL, hp1, hs1, hsL⟩, g33, g34⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  rw [hsrc] at hil
  have hLl : Lh.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hp1.length_eq]; simp only [srcL, List.length_take]; omega
  set E := ra.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 23, 16) := by rw [reg_at]; rfl
  have r2 : E.regions[2]? = some (g 24, 32) := by rw [reg_at]; rfl
  -- the elements: `tmp = v[h + i]`, the scratch's `[h + i - 1]`
  have htmp : Lh.getD i default = cur.getD (hl cur + i) default := by
    rw [ins_get hI (by rw [hsrc]; omega), srcR_get]
  have hx : PairAt st.data.dmem (el (vC m0 pre) (hl cur + i)) (Lh.getD i default) := by
    rw [htmp]; exact run_get hv (by omega)
  have hy : PairAt st.data.dmem (el (sp m0) (hl cur + i - 1)) (Lh.getD (i - 1) default) := by
    have := run_get hsc (j := i - 1) (by simp only [List.length_take]; omega)
    rwa [el_el, SmallP.getD_take (by omega), show hl cur + (i - 1) = hl cur + i - 1 by omega] at this
  obtain ⟨l10, l18⟩ := pair_load r1 (o := 0) (by rw [g23, BitVec.add_zero]; exact hx)
  obtain ⟨l20, l28⟩ := pair_load r2 (o := 0) (by rw [g24, BitVec.add_zero]; exact hy)
  have hxw := pair_lt hx
  have hyw := pair_lt hy
  set tmp := Lh.getD i default with htmpd
  set Ly := Lh.getD (i - 1) default with hLyd
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 32)).eval E = decide (i + 1 = cur.length - hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 32 = _ from g32) (by omega) (by omega)
  have eC := cmpH (E := E) (a0 := .load 1 0 8) (a1 := .load 1 8 8) (b0 := .load 2 0 8) (b1 := .load 2 8 8)
    hxw hyw l10 l18 l20 l28
  -- numbers
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  have hRi := el_sp_nat hpre hS (j := hl cur + i) (by omega)
  have hRi1 := el_sp_nat hpre hS (j := hl cur + i - 1) (by omega)
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  have hVi := el_v_nat hpre hb.2.2.2.1 (i := hl cur + i) (by omega)
  rw [el_zero] at hR0 hV0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have h17 := base48 hpre hS hA
  have hpA : Parts 840 xs m0 pre ra g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨by decide, .inl ?_⟩
      show InCur xs m0 pre (g 23) 16
      unfold InCur; rw [g23, hVi]; omega
    · refine ⟨by decide, .inr ?_⟩
      show InScr 840 m0 (g 24) 32
      unfold InScr; rw [g24, hRi1]; omega
  -- the leaf's store: `tmp` to the scratch's `[h + i]`
  have store : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf ra) = true →
      writesWithin Sy [frW, (2, 16, 32)] = true → cpB Sy 2 16 16 (ldw 1 0) = true →
      SsF.Base LexLe rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) (hl cur)) (Lh.take (i + 1)) ∧ EAt st'.data (sp m0) SL := by
    intro Sy st' hm hw hw' hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hso := hm.sameOutside_within hA.wf hw'
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * (hl cur + i) ∨
        (rspOf m0).toNat - 824 + 16 * (hl cur + i) + 16 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (2, 16, 32)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r2, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, hRi1]
        dsimp only; omega
    have hpt := put_pair hm r2 hcp (by decide) r1 (o' := 0) (by rw [g23, BitVec.add_zero]; exact hx)
    rw [g24, el_succ, show hl cur + i - 1 + 1 = hl cur + i by omega] at hpt
    have hsc' := keep_run hso hsc (by simp only [List.length_take]; omega)
      (hd _ _ (.inl (by simp only [List.length_take]; omega)) (.inl (by simp only [List.length_take]; omega)))
    have hsc2 := run_snoc hsc' (x := tmp) (by
      rw [el_el, List.length_take, Nat.min_eq_left (by omega)]; exact hpt)
    rw [htmpd, getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc2
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), hsc2,
      keep_run hso hsL (by rw [hSLl]; omega) (hd _ _ (.inl (by rw [hSLl]; omega)) (.inl (by rw [hSLl]; omega)))⟩
  have hIn : keyUU Ly ≤ keyUU tmp → Ins keyUU (srcR cur) Lh (i + 1) := fun hle => by
    have := ins_step (key := keyUU) (h := i) (by rw [hsrc]; omega) hI le_rfl (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (64 - i) * 2048 ≤ inner 6 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wRa ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element, not below: the merge
    have v1 : decide (i + 1 = cur.length - hl cur) = true := e1.symm.trans hc.1
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq] at v1 v2
    obtain ⟨hb', hv', hsc', hSL'⟩ := store hm (ww_of_edgeOk2 okRaMg) wHead.2.2.1 cHead.2.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 hb' hv'
      ⟨SL, hp1, hs1, hSL'⟩ (hIn v2) hsc' (.inl ⟨hpc, v1, okRaMg, gRa.1⟩)
  · -- not below: the next element
    have v1 : decide (i + 1 = cur.length - hl cur) = false := e1.symm.trans hc.1
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = true := eC.symm.trans hc.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at v1 v2
    obtain ⟨hb', hv', hsc', hSL'⟩ := store hm (ww_of_edgeOk2 okRaRa) wHead.2.2.2.1 cHead.2.2.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 hb' hv'
      ⟨SL, hp1, hs1, hSL'⟩ (hIn v2) hsc' (.inr ⟨hpc, by omega, okRaRa, gRa.2.1⟩)
  · -- below: the inner loop, the hole at `i`
    have v2 : decide (keyUU Ly ≤ keyUU tmp) = false := eC.symm.trans hc.1
    simp only [decide_eq_false_iff_not, Nat.not_le] at v2
    obtain ⟨hb', hv', hsc', hSL'⟩ := store hm (ww_of_edgeOk2 okRaRb) wHead.2.2.2.2 cHead.2.2.2.2
    have hl3 := gRa.2.2
    have gk := fun j (hj : (j, Sym.var j) ∈ idG [20, 21, 22, 29, 31, 32, 33, 34]) =>
      gOf_of hl3 (List.mem_append_left _ hj) E
    have f25 : gOf (σOf rb wRa.S2) E 25 = BitVec.ofNat 64 (16 * i) :=
      (gOf_of hl3 (j := 25) (x := .var 29) (by decide) E).trans g29
    have f26 : gOf (σOf rb wRa.S2) E 26 = BitVec.ofNat 64 tmp.1 :=
      (gOf_of hl3 (j := 26) (x := .load 1 0 8) (by decide) E).trans l10
    have f27 : gOf (σOf rb wRa.S2) E 27 = BitVec.ofNat 64 tmp.2 :=
      (gOf_of hl3 (j := 27) (x := .load 1 8 8) (by decide) E).trans l18
    have f24 : gOf (σOf rb wRa.S2) E 24 + BitVec.ofNat 64 16 = el (sp m0) (hl cur + i - 1) := by
      rw [gOf_of hl3 (j := 24) (x := addL (.bin .add .W64 (.var 34) (.var 29)) m32) (by decide) E, ev_add, ev_lit,
        ev_add, ev_var, ev_var, BitVec.add_assoc,
        show BitVec.ofNat 64 m32 + BitVec.ofNat 64 16 = BitVec.ofNat 64 m16 by decide,
        ← el_m16 (sp m0) (hl cur + i - 1), show hl cur + i - 1 + 1 = hl cur + i by omega]
      show g 34 + g 29 + _ = _
      rw [g34, g29]; exact congrArg (· + _) (el_el _ _ _)
    have hA' := into_rb hpre hS hA rfl rfl hpA hm hpc okRaRb (σc := σc) (cur := cur)
      ⟨⟨hb', ⟨(gk 20 (by decide)).trans g20, (gk 21 (by decide)).trans g21, h33⟩, h2,
        (gk 31 (by decide)).trans g31, (gk 32 (by decide)).trans g32, hv'⟩,
        ⟨i, hi1, ⟨i, Lh, hi1, by rw [hsrc]; omega, hI, le_rfl, by rw [holeAt_self (by omega)]; exact hsc',
          (gk 22 (by decide)).trans g22, (gk 29 (by decide)).trans g29, f26, f27, fun r h1 h2 => by
            obtain rfl : r = i - 1 := by omega
            exact v2⟩, f25, f24⟩,
        ⟨SL, hp1, hs1, hSL'⟩, (gk 33 (by decide)).trans g33, (gk 34 (by decide)).trans g34⟩
    have h22' : (gOf (σOf rb wRa.S2) E 22).toNat = i := by
      rw [gk 22 (by decide), ev_var, show E.vars 22 = g 22 from rfl, g22, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have h25' : (gOf (σOf rb wRa.S2) E 25).toNat = 16 * i := by
      rw [f25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact .done _ (Next.to 7 hA' (μ_inner (n := 6) (n' := 7) rfl (by
      show (64 - min 64 (gOf (σOf rb wRa.S2) E 22).toNat) * 2048 + min 999 (gOf (σOf rb wRa.S2) E 25).toNat <
        (64 - min 64 (g 22).toNat) * 2048 + 1000
      rw [h22', h25', hg22]; omega) _ _))



/-! ## The right half's hole at `0` -/

/-- **From the right half's hole at `0`**: `tmp` into it, then the next element or the merge. -/
theorem rz_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 rz (fact rt S σ xs m0 8) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 8 g st.data) st := by
  obtain ⟨σc, pre, cur, ⟨hb, ⟨g20, g21, h33⟩, h2, g31, g32, hv⟩,
    ⟨i, Lh, hi1, hil, hI, -, hsc, g22, g29, g26, g27, hlt⟩, g24, ⟨SL, hp1, hs1, hsL⟩, g33, g34⟩ := hA.p
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hpl : pre.length + cur.length = xs.length := by simpa using hb.2.2.2.1.length_eq
  have hh : hl cur = cur.length / 2 := rfl
  have hsrc : (srcR cur).length = cur.length - hl cur := by simp only [srcR, List.length_drop]
  rw [hsrc] at hil
  have hLl : Lh.length = cur.length - hl cur := hI.1.trans hsrc
  have hSLl : SL.length = hl cur := by rw [hp1.length_eq]; simp only [srcL, List.length_take]; omega
  set E := rz.envAt k g st.data with hE
  have r0 : E.regions[0]? = some (g 17, 56) := by rw [reg_at]; rfl
  have r1 : E.regions[1]? = some (g 24, 16) := by rw [reg_at]; rfl
  have h17 := base48 hpre hS hA
  set tmp := Lh.getD i default with htmpd
  have hxw : tmp.1 < 2 ^ 64 ∧ tmp.2 < 2 ^ 64 := by
    have := pair_lt (run_get hv (j := hl cur + i) (by omega))
    rwa [← srcR_get, ← ins_get hI (by rw [hsrc]; omega)] at this
  have hR0 := el_sp_nat hpre hS (j := 0) (by omega)
  rw [el_zero] at hR0
  have hRh := el_sp_nat hpre hS (j := hl cur) (by omega)
  have hV0 := el_v_nat hpre hb.2.2.2.1 (i := 0) (by omega)
  rw [el_zero] at hV0
  replace hV0 : (vC m0 pre).toNat = _ := hV0
  have hpA : Parts 840 xs m0 pre rz g := parts_of rfl fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine ⟨by decide, .inr ?_⟩
    show InScr 840 m0 (g 24) 16
    unfold InScr; rw [g24, hRh]; omega
  have hSC : ((holeAt Lh 0 i (Lh.getD 0 default)).take (i + 1)).length = i + 1 :=
    holeAt_take_length (by omega) (by omega)
  have store : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limOf rz) = true →
      writesWithin Sy [frW, (1, 0, 16)] = true → cpB Sy 1 0 16 tmpS = true →
      SsF.Base LexLe rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (el (sp m0) (hl cur)) ((holeAt Lh 0 i tmp).take (i + 1)) ∧ EAt st'.data (sp m0) SL := by
    intro Sy st' hm hw hw' hcp
    obtain ⟨hb', -⟩ := base_leaf hpre hS hA rfl rfl hpA hm hw hb
    have hso := hm.sameOutside_within hA.wf hw'
    have hd : ∀ (a : BitVec 64) (M : List T), (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 824 + 16 * hl cur ∨
        (rspOf m0).toNat - 824 + 16 * hl cur + 16 ≤ a.toNat) → (a.toNat + 16 * M.length ≤ (rspOf m0).toNat - 48 ∨
        (rspOf m0).toNat + 8 ≤ a.toNat) →
        ∀ q ∈ [frW, (1, 0, 16)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M ha1 ha2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only; omega
      · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [g24, hRh]
        dsimp only; omega
    have hpt := put_tmp hm r1 hcp (by decide) hxw g26 g27
    rw [g24, BitVec.add_zero] at hpt
    have hsc' := run_set (j := 0) hsc (by rw [el_zero]; exact hpt) (by rw [hSC, hRh]; omega)
      fun p h1 h2 h3 => hso p (not_lim fun q hq b n hb => by
        rw [hSC] at h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [r0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [hRh] at h1 h2 h3
          dsimp only; omega
        · rw [r1, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [g24]
          dsimp only; omega)
    rw [holeAt_take_set (by omega) (by omega)] at hsc'
    exact ⟨hb', keep_run hso hv (by omega) (hd _ _ (by omega) (by omega)), hsc',
      keep_run hso hsL (by rw [hSLl]; omega) (hd _ _ (.inl (by rw [hSLl]; omega)) (.inl (by rw [hSLl]; omega)))⟩
  have hI' : Ins keyUU (srcR cur) (holeAt Lh 0 i tmp) (i + 1) :=
    ins_step (h := 0) (by rw [hsrc]; omega) hI (by omega) (fun h => absurd h (by omega))
      (fun r _ h2 => hlt r (by omega) h2)
  have e1 : (SBool.cmp .eq .W64 (addL (.var 22) 1) (.var 32)).eval E = decide (i + 1 = cur.length - hl cur) :=
    ev_eqN (ev_add1 (show E.vars 22 = _ from g22)) (show E.vars 32 = _ from g32) (by omega) (by omega)
  have hg22 : (g 22).toNat = i := by rw [g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hin : (64 - i) * 2048 ≤ inner 8 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wRz ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have v1 : decide (i + 1 = cur.length - hl cur) = true := e1.symm.trans hc.1
    simp only [decide_eq_true_eq] at v1
    obtain ⟨hb', hv', hsc', hSL'⟩ := store hm (ww_of_edgeOk2 okRzMg) wZero.2.1 cZero.2.1
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 hb' hv'
      ⟨SL, hp1, hs1, hSL'⟩ hI' hsc' (.inl ⟨hpc, v1, okRzMg, gRz.1⟩)
  · have v1 : decide (i + 1 = cur.length - hl cur) = false := e1.symm.trans hc.1
    simp only [decide_eq_false_iff_not] at v1
    obtain ⟨hb', hv', hsc', hSL'⟩ := store hm (ww_of_edgeOk2 okRzRa) wZero.2.2 cZero.2.2
    exact right_next hpre hS hA rfl rfl hpA rfl hm hin h33 h2 g20 g21 g22 g29 g31 g32 g33 g34 hb' hv'
      ⟨SL, hp1, hs1, hSL'⟩ hI' hsc' (.inr ⟨hpc, by omega, okRzRa, gRz.2⟩)
end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
